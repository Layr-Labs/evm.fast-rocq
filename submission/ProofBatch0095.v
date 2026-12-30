From Candidate Require Import ProofBatch0057 ProofBatch0086 ProofBatch0094 ProofBatch0062 ProofBatch0054 ProofBatch0055 ProofBatch0006 ProofBatch0000 ProofBatch0034 ProofBatch0080 ProofBatch0058 ProofBatch0045 ProofBatch0001 ProofBatch0063 ProofBatch0035 ProofBatch0084 ProofBatch0066 ProofBatch0024 ProofBatch0039 ProofBatch0007 ProofBatch0002 ProofBatch0040 ProofBatch0013 ProofBatch0003 ProofBatch0023 ProofBatch0083 ProofBatch0078 ProofBatch0056 ProofBatch0011 ProofBatch0093 ProofBatch0047 ProofBatch0077 ProofBatch0025 ProofBatch0043 ProofBatch0091 ProofBatch0089 ProofBatch0085 ProofBatch0014 ProofBatch0004 ProofBatch0090 ProofBatch0082 ProofBatch0081 ProofBatch0021 ProofBatch0044 ProofBatch0092 ProofBatch0071 ProofBatch0022 ProofBatch0012 ProofBatch0065 ProofBatch0051 ProofBatch0075 ProofBatch0067 ProofBatch0053 ProofBatch0028 ProofBatch0036 ProofBatch0019 ProofBatch0010 ProofBatch0009 ProofBatch0026 ProofBatch0073 ProofBatch0064 ProofBatch0046 ProofBatch0018 ProofBatch0032 ProofBatch0037 ProofBatch0049 ProofBatch0038 ProofBatch0029 ProofBatch0042 ProofBatch0050 ProofBatch0052 ProofBatch0020 ProofBatch0061 ProofBatch0041 ProofBatch0005 ProofBatch0070 ProofBatch0074 ProofBatch0060 ProofBatch0059 ProofBatch0088 ProofBatch0072 ProofBatch0008 ProofBatch0068 ProofBatch0030 ProofBatch0069 ProofBatch0031 ProofBatch0033 ProofBatch0076 ProofBatch0017 ProofBatch0087.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QbVi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbHS QZI QbHT Qwd QKY QOZ QDN QbVJ QbHN Qpi Qar Qe0 QY QU Qav Qr8 Qe7 QcA QbK Qaj QnW QaD QaU Qbn Qqv QdV QQ QbS QbO QeF Qab Qai QJ Qac Qah Qbm Qaa QN QG Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YgMn input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybw h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(Ydw h ev ->YhI h t ev rec) \/YzX(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(Ydw h ev ->YhI h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydw h ev ->YhI h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Yfgn h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(Yyr h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|intro Al;exact(YpR h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(Yyr h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(G3:Ydw h ev ->YhI h u3 ev rec)by(intro Al;exact(YpR h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeh(effect_function Ytd 2)Yfe=true)by(vm_compute;reflexivity).
assert(Ch:Yeh(effect_function YcH 2)Yfe=true/\
keeps_local(strlit "addr")Yfe=true/\keeps_local(strlit "acc")Yfe=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(YcN l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3(YfgJ Yfe u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3)). }
intro Al;apply(YmR h l3 t ev rec(f_equal(@Yy _)F3)).
exact(YGs h u3 l3 ev rec(G3 Al)(YDy Yfe u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygc h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPp h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfe 2 _ Cc M3 B3 E Lf). }
pose proof(YfgJ Yfe u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first Yfe 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr Yfe u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfe,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YfhA u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGV u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgM2 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")floor kbuf address lo items
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysz Yfe u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc5 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGV,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YpR h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YGs h u3 u4 ev rec(G3 Al)(YDy Yfe u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QbVi.
Module QbVj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QDN Qag Qh7 QM1 Qr8 QbK Qye QaD QQ QbO Qi2 QJ Qb53 QN Qdv QG Qae Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Example expand_counter_frame:List.Forall YdH4 rollback_counter_keys.
Proof. repeat(apply Forall_cons;[unfold YdH4;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YgMo {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv floor kbuf address lo items:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yh ->reached QG.entry_call start site x ->mapped x ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args Yda ls rt ->evaluate(Yda,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Before After Rows.
pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YwG x t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Rows _ _ Before After).
- constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros addr End;apply Low;exact(N.le_trans _ _ _ End Max).
- intros key I;destruct(proj1(Forall_forall _ _)expand_counter_frame key I)as(Closed&Ok).
exact(Yar key YdGy Closed(Yda,u) (proj1 M)Ok _ t Body).
Qed.
End QbVj.
Module QbVk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjt QZI QbVi QbHY QbVj QbSJ QbVH QbHR Qwd QKY QDN Qar QT QU Qnm Qh7 Qan Qr8 Qe7 QZ QbK Qaj Qye QaD QaU QQ Qa6 QbO Qab Qai QJ QaV Qac Qah Qbm Qaa QN QbGR QG Qd3 Qaz Qam Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Theorem YgMp input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let fb:=Yi guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yak bs tx ->Yad h ev ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ybw h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(Ydw h ev ->YhI h t ev rec) \/YzX fb h ev(strlit "warm_after_charge") /\YzX fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h Yz2 u/\mapped u/\Yad u ev/\Y8 u/\
Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\(Ydw h ev ->YhI h u ev rec) /\
evaluate(Yz2,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Rows Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgMn input ctxt s0 k YxI h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Root Buf Bh U P Before After Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold YxI in S,Rx.
destruct(YkV _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y9A x last o M E Good). }
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBL x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc5 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgMo start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(Y5c start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygc h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaK in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh1 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhT(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaO _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgLz input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After(YcN y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(Yfgj input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfer input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yi guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:Ydw h ev ->YhI h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Yda dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Yr0 start dx C Inside)as(amount&Arg&Small).
pose proof(YZU start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al)
(proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(YmR h y u5 ev rec(f_equal(@Yy _)Frame)Gy)as G5.
refine(YpR h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygc h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YcN z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QbVk.
Module QbVl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QbHS QZI Q8z QOZ QDN Qo3 QbCr Qe0 QT Qnj QbHZ Qr8 QbK QaD QaU Qbn Qk9 QQ QbO QeF Qab Qce Qao QJ Qbu Qah Qby QN QkC Qd3 Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Definition copy_span {F}(x:state 64 F)ev args:=forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->w2n(Yaa(memory x)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Yaa(memory x)ev 24)+w2n(Yaa(memory x)ev 32).
Lemma YgMq {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r floor kbuf address lo items:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->panSem.code x=Yh ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\Ybw z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Before After Rows Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yh(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yi guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ykm _(YjV 6)(Yi guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPa x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfPt x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(YeX x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(Yyr x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(YfhD x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YSu x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgMr {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r floor kbuf address lo items:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->mapped x ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(Yz2,x)=(r,z) ->Yaf r ->Ya5 z ev rec/\Ybw z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros Before After Rows M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y4W h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yem s t ev E Fp)(Yyr s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcF copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgMq u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o floor kbuf address lo items Before After K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yux copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkV _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I&_&K).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeh(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YPp h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YfgJ copy_pc y z ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items CheckPC My Fr St R Lf Before After K).
Qed.
End QbVl.
Module QbVm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjt QbVk QbSO QbSP Q8z QbVl QbMY QDN QT Qkd Qan Qr8 QaJ QaF QbK Qaj QnW QaD QaU Qqv QdE QdV QQ Qa6 QbO Qbk Qfq Qab Qai Qce Qao QJ QaV Qac Qah Qaa QN QG Qd3 Qaz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Local Opaque dispatcher.
Theorem YgMs input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
Yd9 h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_extcodecopy)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ybw h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(Yi guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->Ya5 y ev rec/\Ybw y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaO _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgMp input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Sys Site Time Order Bh Live Floor U V Before KeyGap After Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y66 h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(Y8E h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgMr u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r floor kbuf address lo items Before After Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(Yh7 last y ev rec(f_equal(@Yy _)Frame)St)(YcN last y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame Cl)).
Qed.
Theorem YgMt input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
Yd9 s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,s)=(None,t) ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YfxB main sys s t root stack ev rec tail 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 8)At Fetch Ms N Lo Before After _ Call).
intros h y r Site Eq Run Good.
pose proof(YjZ s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yik s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Ch0.
change(reached main sys(Yi guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yi guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yjq s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yem s h ev(f_equal(@Yy _)Eq)Buf)as Bh.
assert(Rh:Yd9 h).
{ intros child A;change(Yyk(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
destruct(YgMs input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Ch0 Run Good)as(Stack&Ry);exact(conj Ry Stack).
Qed.
End QbVm.
Module QbVn.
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
Import QbVL QbVT QoU QbT3 QgR Qyq Qar QT Qan QaJ QaF Qwo QaD QoT QQ QaK Qbk Qai QJ Qaa QN QG Qaz QbVh QbVm.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Theorem YgMu input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,s)=(None,t) ->w2n log+YJ<=w2n tx ->w2n bs+80<=w2n log ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n(YE bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time Funding Floor Fetch Call After Before Joint KeyGap(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
destruct(YWJ start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgMm input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb
D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
exists ws,item,L0;refine(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 _)))))).
exact(YgMt input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo L0
D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After Live).
Qed.
End QbVn.
Module QbVo.
Import QlU Qcz QdD QbT3 QfP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 Qij QcI QbST QoU Qlw Qq8 Qsf Qar QT QoR QdY Qag QIq QU QUe QaJ FrameIterationWork Qba Qap QbZ Qpy Qbx Qd6 Qa1 QQ Qwj QaK Qcg Qab QaC Qcr Qce Qaf QJ Qb8 Qac Qr2 Qb5T Qaa Q8D QN Qaq QG Qae QcF.
Import QbT6 QbT5 Qsx.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import SourceSemantics.
Import BBCopy QoU QbT7 QgR Qwc QB0 QbNY Qar QT Qan Qxq QaJ QaF QaD QoT QQ QaK Qai Qcr QJ Qaa QN QG Qaz QdX.
Import QbTD Qyq Qt6 QgB Qyh Q8D QUe Qjh QbUm QbUn QbUo Qxl QGo QDN Qj2.
Import HostMemory.
Lemma Yjj {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yl y=Yl x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Eq(ws&item&L&Work&PW&Placed&Loc&C&Sep&Rows).
exists ws,item,L;refine(conj Work(conj PW(conj(Yoi x y ws bs Eq Placed)(conj Loc(conj _(conj Sep _)))))).
- exact(YcK x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq C).
- exact(YcN x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After Eq Rows).
Qed.
Import QbUu Qea QbUy QbV4 QbT2 QiE QiM Qb4M QfL QhQ Qb5S QbV5 QbVE QbVU QbVn QsP.
Definition storage_pending {F}(a:state 64 F)(op:word 8):Prop:=
~YeK a op/\List.In(w2n op)YgGI.
Import ListNotations.
Lemma YgMv v:
~(v=49 \/v=63 \/v=59) ->v<>60 ->(v=93 \/List.In v YgIb) ->List.In v YgGI.
Proof.
intros Other Copy Cases.
assert(Check:forallb(fun n=>existsb(N.eqb n)(49::63::59::60::YgGI))(93::YgIb)=true)by(vm_compute;reflexivity).
assert(I:List.In v(93::YgIb))by(destruct Cases as[->|I];[now left|now right]).
pose proof(proj1(forallb_forall _ _)Check v I)as H.
apply existsb_exists in H as(n&In&E);apply N.eqb_eq in E;subst n.
destruct In as[Eq|[Eq|[Eq|[Eq|In]]]];[exfalso;apply Other;left;auto|exfalso;apply Other;right;left;auto|exfalso;apply Other;right;right;auto|congruence|exact In].
Qed.
 
 
Inductive layout_trace {F}(head:state 64 F)(C:state 64 F->Prop):state 64 F ->Prop:=
|layout_initial:layout_trace head C(Yc0 head)
|layout_next x y:layout_trace head C x ->Qbx.driver_prefix head x ->Yam Yap x=true ->C x ->evaluate(YU,dec_clock x)=(None,y) ->layout_trace head C y.
Definition YgMw {F}(head:state 64 F)(C:state 64 F->Prop)(a b:state 64 F):=exists pre,layout_trace head C pre/\Yam Yap pre=true/\
Yl a=Yl(dec_clock pre) /\clock b<clock pre.
Import QbT2 QbNb.
End QbVo.
Module QbVp.
Import asm.
Import Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 Qij QcI QbST QoU Qlw Qq8 Qsf Qar QT QoR QdY Qag QIq QU QUe QaJ FrameIterationWork Qba Qap QbZ Qpy Qbx Qd6 Qa1 QQ Qwj QaK Qcg Qab QaC Qcr Qce Qaf QJ Qb8 Qac Qr2 Qb5T Qaa Q8D QN Qaq QG Qae QcF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import SourceSemantics.
Import QbRE QzT Qxl Qyq Qjp QDN Qb4M QaD Qj2 QCx.
Import QN QU Qap QQ QJ QZ QaF QaP QbX Qrq Qb5 QoT QnW QbK Qa2 Qv3 QQ3 QbU Qbt QbNm Qwc Qxb QoF QbP Qar.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qbo Qdv QNY QkZ Qad.
Section StorageSuffix.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Definition storage_keys:=strlit "ws"::(Yl2++rollback_counter_keys).
Lemma YgMx(a b:state 64 F):memaddrs b=memaddrs a ->be b=be a ->
(forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->
(forall q,w2n q+8<=scratchStart ->memory b q=memory a q) ->Layout a ->Layout b.
Proof.
intros D B Keep Words(ws&item&Ls&Work&PW&Placed&Loc&C&SepL&Rows).
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)by(intros k I;apply Keep;right;apply in_or_app;now right).
assert(Keys:forall k,List.In k Yl2 ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)by(intros k I;apply Keep;right;apply in_or_app;now left).
pose proof C as((h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yo in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall q,w2n q+8<=w2n hp ->memory b q=memory a q)by(intros;apply Words;change(w2n Yz)with scratchStart in Max;lia).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhe a b ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(YwG a b hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|exact W]. }
split.
+exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(Yiz a b hp hp ws item R(N.le_refl _)_ D B _).
*apply Keep;now left.
*intros c len q Seg Fit;apply W.
pose proof(Yk3 a hp ws item L R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YqZ a b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Lay Hb Al(conj(N.le_refl _)Max)_ _ D B _).
*apply Keys;cbn;tauto.
*apply Keys;cbn;tauto.
*intros q Cell;apply W;exact(Ytc a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Lay q Cell).
Qed.
Lemma YgMy(a b:state 64 F)parent previous:Yl b=Yl(Yfn a parent previous) ->Layout a ->Layout b.
Proof.
intros Eq;apply YgMx.
- exact(f_equal(@memaddrs _ _)Eq).
- exact(f_equal(@be _ _)Eq).
- intros k InK;rewrite(f_equal(@globals _ _)Eq:globals b=globals(Yfn a parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,Yl2,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity.
- intros q _;exact(f_equal(fun z:state 64 F=>memory z q)Eq).
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yso)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi6)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgMz(s t:state 64 F)hi:mapped s ->hi+32<dimword 64 ->Yw0 s scratchStart hi ->evaluate(Yso,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Ydfz s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply YgMx;[exact Dom|exact Be|exact Keys|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:Ypt Yi6=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgN0(s t:state 64 F) (ev:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yi6,s)=(r,t) ->Layout s ->Layout t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Ye0 Yi6 s a).
{ destruct Yax8 as(Calls&Glob&Body).
apply(YBO _ _ _ _ _ _(proj1 M)Ev(Yy0 _ _ Glob)(Ywq _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yg3 Yi6 s a(proj1 M)Safe(Yi6,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbI _ _(Ybx _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
eapply YgMx;[exact Dom|exact Be|exact Keys|intros;apply HK;lia|exact Gi].
Qed.
End StorageSuffix.
Import Qpz QJv QmG QcJ QyS QxF Qy7 Qbn Qag Qcc Qpj QaF QbNl QBr QvL Q8W QY.
Section Dispatch.
Context {F:Type}(initial:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let Good:=fun s=>storage_layout initial s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Lemma YgN1 root(start s t:state 64 F)kind r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd5 s ->hi+32<dimword 64 ->
(forall p u o,(p=YjF \/p=Yld) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yw0 u scratchStart hi)) ->evaluate(Yi7,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yi7 in Run;apply(Yawz _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\
(o=None ->Yw0 u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms YjF u o(or_introl eq_refl)Arm Pick OK)|apply(Arms Yld u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(YgMz initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t hi(YQ _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Ymv Yso ltac:(unfold Ymi;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem YgN2 root(start s t:state 64 F)kind ev r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yd5 s ->YH ev ->YF s ev ->hi+32<dimword 64 ->
(forall p u o,(p=YjF \/p=Yld) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->Yw0 u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yd5,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YgN1 root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq Yi7 Yi6,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi7,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u ev).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgN0 initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t ev _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
Import QbQz QcZ Qcv QbVo.
Theorem YgN3(s t:state 64 F)child rec parent previous kind message result:mapped s ->Good s ->Ya5 s child rec ->YiM s rec parent previous kind message ->kind<>n2w 2 ->YH parent ->
((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yi guestFn_finish_child,s)=(Some result,t) ->
(forall u,Yl u=Yl(Yfn s parent previous) ->reached finish_body s Yd5 u ->YF u parent ->Ya u(strlit "kind")kind ->Ya u(strlit "child")child ->Ya u(strlit "msg")message ->Ya u(strlit "out_start")(Yaa(memory s)rec 72) ->Ya u(strlit "out_size")(Yaa(memory s)rec 80) ->mapped u ->Good u ->forall p v o,(p=YjF \/p=Yld) ->reached finish_body s p u ->evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good v/\(o=None ->Yw0 v scratchStart(w2n parent))) ->Good t.
Proof.
intros M Gs Stack Link Kind Fr Flow Run Arms.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(YgAL s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Gu:Good u)by exact(YgMy initial bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Gs).
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
apply(Yjj initial last t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(eq_sym End)).
exact(YgN2 finish_body s u last kind parent result(w2n parent)Mu Ki Kind At Fr Ev
ltac:(change(dimword 64)with 18446744073709551616;lia) (Arms u Frame At Ev Ki Ch Ms Off Size Mu Gu)Flow Dispatch).
Qed.
End Dispatch.
End QbVp.
Module QbVq.
Import QY.
Import asm.
Import Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 Qij QcI QbST QoU Qlw Qq8 Qsf Qar QT QoR QdY Qag QIq QU QUe QaJ FrameIterationWork Qba Qap QbZ Qpy Qbx Qd6 Qa1 QQ Qwj QaK Qcg Qab QaC Qcr Qce Qaf QJ Qb8 Qac Qr2 Qb5T Qaa Q8D QN Qaq QG Qae QcF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import SourceSemantics.
Import QbRE QzT Qxl Qyq Qjp QDN Qb4M QaD Qj2 QCx.
Import QN QU Qap QQ QJ QZ QaF QaP QbX Qrq Qb5 QoT QnW QbK Qa2 Qv3 QQ3 QbU Qbt QbNm Qwc Qxb QoF QbP Qar.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Qbo Qdv QNY QkZ Qad QbQG Qr8 Qkk QbVp Qas QaI Qb9 Qfh QcI QcF Qn9 QbNb QHf QeN.
Lemma YgN4 {F}(ep en u:state 64 F)parent previous ws item w q:Yl en=Yl ep ->Yl u=Yl(Yfn en parent previous) ->YaC ep ws item ->YaC u w q ->q=item.
Proof.
intros Same Frame(h&_&_&_&_&C) (stop&_&_&_&_&Key& (_&Slot) &_&_&B&W&S&T).
assert(Mem:memory u=memory ep)by exact(eq_trans(f_equal(@memory _ _)Frame) (f_equal(@memory _ _)Same)).
assert(G:FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals ep)(strlit "ws")).
{ rewrite(f_equal(@globals _ _)Frame:globals u=globals(Yfn en parent previous)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
rewrite<-(f_equal(@globals _ _)Same:globals en=globals ep);reflexivity. }
destruct(Yiz ep u h h ws item C(N.le_refl _)G(eq_trans(f_equal(@memaddrs _ _)Frame) (f_equal(@memaddrs _ _)Same))
(eq_trans(f_equal(@be _ _)Frame) (f_equal(@be _ _)Same))ltac:(intros;now rewrite Mem))as(K& (_&P) &_&_&B' &W' &S' &T').
rewrite K in Key;injection Key as<-.
refine(Ya8 u stop h q item(conj B(conj W(conj S(YJz _ _ _ _ _ _ T))))
(conj B'(conj W'(conj S'(YJz _ _ _ _ _ _ T'))))_).
congruence.
Qed.
Definition YgN5 {F}(s:state 64 F)parent(msg:word 64):Prop:=exists ws item b len c k,YaC s ws item/\YcJ s parent b len/\
YZ item c k/\w2n msg+176<=w2n b/\w2n msg+176<=w2n c/\~YV b len c k.
Lemma YgN6 {F}(x ep en u:state 64 F)parent previous bs tx msg fence first pl ws item:Yl en=Yl ep ->Yl u=Yl(Yfn en parent previous) ->YaC x ws item ->YaC ep ws item ->Yks pl bs msg item ->w2n bs<=w2n msg ->YjO en bs tx msg fence first parent ->Ycr u bs tx msg fence first[(parent,previous)] ->
(forall b len,YcJ en parent b len ->YcJ x parent b len) ->forall w q,YaC u w q ->~Yaw(YcJ u parent)q ->YgN5 x parent msg.
Proof.
intros Same Frame Old New Loc Low Log(owns&_&Del)Back w q C Fail.
pose proof(YgN4 ep en u parent previous ws item w q Same Frame New C)as E;subst q.
apply NNPP;intro No;apply Fail.
intros b len c k Alloc Seg;apply NNPP;intro Bad;apply No.
assert(Mem:memory u=memory en)by exact(f_equal(@memory _ _)Frame).
assert(A:YcJ en parent b len).
{ unfold YcJ,Yev,Yj in Alloc|-*;now rewrite Mem in Alloc. }
assert(High:w2n msg+176<=w2n b).
{ destruct Alloc as[D|V];[exact(proj2(Del parent previous(or_introl eq_refl)b len D))|].
destruct V as(l&cap&Slot&Data&Size&Small&Heap&_).
unfold Yj in Slot,Data,Size;rewrite Mem in Slot,Data,Size.
exact(proj1(Log l b cap Slot Data Size Small Heap)). }
exists ws,item,b,len,c,k;refine(conj Old(conj(Back b len A)(conj Seg(conj High(conj _ Bad))))).
destruct(Loc c k Seg)as[(_&End)|OK];[exfalso;apply Bad;right;lia|exact OK].
Qed.
End QbVq.
Module QfM.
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
Import QN QbNk QbEm Qxq Qr8 Qt6 Qas Qb9 QBg.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QbVq QbSG QbT5 Qyq QcI Qjp Qsx QHf QY QaF Qb9 Qfh Qaq.
Lemma live_cache_unique {F}(s:state 64 F)ws item w q:YaC s ws item ->YaC s w q ->w=ws/\q=item.
Proof.
intros(top&_&_&_&_&K& (_&P) &_&_&B' &W' &S' &T')
(stop&_&_&_&_&Key& (_&Slot) &_&_&B&W&S&T).
rewrite K in Key;injection Key as<-;split;[reflexivity|].
refine(Ya8 s stop top q item(conj B(conj W(conj S(YJz _ _ _ _ _ _ T))))
(conj B'(conj W'(conj S'(YJz _ _ _ _ _ _ T'))))_).
congruence.
Qed.
Definition YgN7 {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=YgF4 s bs pl rows n bo arr tx log buf address msg fence first lo \/exists ev,YF s ev/\YgN5 s ev msg.
Lemma YgN8 {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~YgEl s ->
~YgIh s bs pl rows n bo arr tx log buf address msg fence first lo ->YgN7 s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(ws&item&L&_&_&Placed&Loc&Prefix&_)Heap Bad.
destruct(classic(YgF3 s bs pl rows n bo arr tx log buf address msg fence first lo))as[Ready|Missing].
2:{ left;exact(YgF5 s bs pl rows n bo arr tx log buf address msg fence first lo Missing). }
right;apply NNPP;intro No;apply Bad;split;[|exact Ready].
destruct Ready as[Scratch|(Res&_)];[contradiction|].
split;[exact Res|].
intros ev Act l data cap Slot Data Size Small D w q C b len Seg.
destruct(live_cache_unique s ws item w q(proj1 Prefix)C)as(-> & ->).
destruct(Res ev Act l data cap Slot Data Size Small D)as(High&_).
pose proof Prefix as((h&_&_&_&_&_& (_&WordAt) &_&Earlier&_) &_&_&hp&os&fs&wm& (_&_&_&BT&TF&FM&_) &_).
destruct Seg as[(-> & ->)|Seg].
- destruct Placed as(lo0&hi&_&tab&_&_&_&_&Id&End&_).
unfold Yj in WordAt;rewrite Id in WordAt;injection WordAt as Eq;subst tab;left;lia.
- destruct(Loc b len Seg)as[(_&Early)|Late];[left;lia|].
apply NNPP;intro Conflict;apply No;exists ev;split;[exact Act|].
exists ws,item,data,(8*cap),b,len;split;[exact(proj1 Prefix)|split].
+right;exists l,cap;auto 8.
+refine(conj Seg(conj High(conj Late _)));unfold YV in*;tauto.
Qed.
End QfM.
Module QbVr.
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
Import QN QbNk QbEm Qxq Qr8 Qt6 Qas Qb9 QBg.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import QbNs QbSG QsY Qr3 Qtv QbSE QbRD QfM QbVq QaF Qar QbV QbQG.
Section Logs.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Safe:=(fun ev=>packet_live s s ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YgN9 ev parent:Safe ev ->Safe parent ->YgEx s ev parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Active Parent.
destruct(YK9 s s ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Active)as(L&A&Left).
destruct(YK9 s s parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Parent)as(R&B&Right).
destruct(Yg1J s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L R A B)as(keep&Rows&Sub).
exists keep;split;[exact Rows|split].
- intros q I;exact(Left q(proj1(Sub q I))).
- intros q I;exact(Right q(proj2(Sub q I))).
Qed.
Definition active_log_packet:Prop:=log_ready s bs tx msg fence first/\forall ev,YF s ev ->Safe ev.
Lemma YgNA:active_log_packet ->YgF3 s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Res&Active);right;split;[exact Res|right].
intros ev E;exact(YK9 s s ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev E)).
Qed.
Lemma YgNB:active_log_packet ->
(forall ev rec tail,YaM s ev rec tail ->YTR s ev tail/\Y0J s tail bs pl rows n bo arr tx log buf address msg fence first lo) ->YgF0 s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Res&Active)Tail;split;[exact Res|].
intros ev rec tail Chain;destruct(Tail ev rec tail Chain)as(Away&Parents).
split;[exact Away|intros parent prev I].
exact(YgN9 ev parent(Active ev(proj1 Chain))(Parents parent prev I)).
Qed.
Lemma YgNC:active_log_packet ->
(forall ev,YF s ev ->~YgN5 s ev msg) ->
~YgN7 s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Active Clear[(Bad&_)|(ev&E&Hit)].
- exact(Bad(YgNA Active)).
- exact(Clear ev E Hit).
Qed.
End Logs.
End QbVr.
Module Q6P.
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
Import QN QbNk QbEm Qxq Qr8 Qt6 Qas Qb9 QBg QbNr.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q8N QbVr Qsx QbVq QaF Qar QeN Qcr QbQG Qn9 QY QHf.
Lemma YgND {F}(s:state 64 F):Ycl s ->YIA s ->YgEl s.
Proof.
intros(_&rec&_&_&_&_&Cur&_)Fields ev A l data Slot Data.
destruct(Fields ev rec A Cur)as(q&_&_&Name&_&_&High).
rewrite Slot in Name;injection Name as<-;exact(High data Data).
Qed.
Lemma YgNE {F}(s:state 64 F):Ycl s ->YIA s ->forall ev,YF s ev ->forall b len,~YcJ s ev b len.
Proof.
intros Placed Fields ev A b len[Del|(l&cap&Slot&Data&_&_&Heap&_)].
- destruct Placed as(_&rec&_&_&_&_&Cur&_).
destruct(Fields ev rec A Cur)as(q&_&_&Name&Scr&_).
exact(YfIe s ev b len Scr Del).
- pose proof(YgND s Placed Fields ev A l b Slot Data);lia.
Qed.
Definition YfB {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=active_log_packet s bs pl rows n bo arr tx log buf address msg fence first lo/\
(forall ev,YF s ev ->~YgN5 s ev msg) /\Yg0w s.
Lemma YgNF {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo:Ycl s ->YIA s ->YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->YfB s bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Placed Fields(prior&R&Low).
pose proof(YgNE s Placed Fields)as Empty.
split;[split|split].
3: { intros ev A(ws&item&b&len&c&k&_&Alloc&_);exact(Empty ev A b len Alloc). }
3: { intros ev A l data Slot Data Tiny.
destruct Placed as(_&rec&_&_&_&_&Cur&_).
destruct(Fields ev rec A Cur)as(q&_&_&Name&_&Four&_).
rewrite Slot in Name;injection Name as<-. rewrite Four in Tiny;discriminate. }
- intros ev A l data cap Slot Data Size Small Heap.
pose proof(YgND s Placed Fields ev A l data Slot Data);lia.
- intros ev A;exists prior;split;[exact R|split;[exact Low|]].
intros hp q P Ready Reg b len c k Alloc;exfalso;exact(Empty ev A b len Alloc).
Qed.
End Q6P.
Module QbVs.
Import Qac QU QbZ.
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
Import QN QbNk QbEm Qxq Qr8 Qt6 Qas Qb9 QBg QbNr.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import Q8N QbVr Qsx QbVq QaF Qar QeN Qcr QbQG Qn9 QY QHf.
Import Q6P Qtv QbRD QcI QfM Qkk Qah Qbx Qcg Qba FrameIterationWork QaK Qlw Qa1.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yv4(s t:state 64 F):Yl t=Yl s ->Good s ->Good t.
Proof.
intros Frame((Logs&Packets) &Clear&Capacity).
assert(Mem:memory t=memory s)by exact(f_equal(@memory _ _)Frame).
assert(G:globals t=globals s)by exact(f_equal(@globals _ _)Frame).
assert(Active:forall ev,YF t ev ->YF s ev)by(unfold YF;now rewrite G).
split;[split|split].
4:{ change(Yg0w(Yl t));rewrite Frame;exact Capacity. }
- intros ev E;exact(YsI s t bs tx msg fence first ev Frame(Logs ev(Active ev E))).
- intros ev E.
assert(Sep:Y0J s[(ev,ev)]bs pl rows n bo arr tx log buf address msg fence first lo).
{ intros p r[Eq|[]];injection Eq as<- <-;exact(Packets ev(Active ev E)). }
exact(YgAw s t _ bs pl rows n bo arr tx log buf address msg fence first lo Frame Sep ev ev(or_introl eq_refl)).
- intros ev E(ws&item&b&len&c&k&Cache&Alloc&Rest).
apply(Clear ev(Active ev E));exists ws,item,b,len,c,k.
split;[|split;[|exact Rest]].
+refine(Yqc t s ws item Cache _(eq_sym(f_equal(@memaddrs _ _)Frame)) (eq_sym(f_equal(@be _ _)Frame))).
unfold Yy;now rewrite Mem,G.
+unfold YcJ,Yev,Yj in Alloc|-*;now rewrite Mem in Alloc.
Qed.
Definition YgNG(head:state 64 F)cut(C:state 64 F->Prop):Prop:=exists x y,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
cut<=clock y/\C x/\Good(dec_clock x) /\~Good y.
Import QbVo.
End Head.
End QbVs.
Module QbVt.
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
Import QbVs QbVr QfM Q6P QbVo FrameIterationWork Qba Qbx Qa1 Qcg QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Inductive layout_path(C:S->Prop):S->S->Prop:=
|layout_here x:layout_path C x x|layout_cons x y z:C x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->layout_path C y z ->layout_path C x z.
Lemma YgNH(head:S)C pre(T:layout_trace head C pre):layout_path C(Yc0 head)pre.
Proof.
assert(Back:forall z,layout_path C pre z ->layout_path C(Yc0 head)z).
{ induction T as[|x y P IH _ On H Step];intros z Tail;[exact Tail|].
exact(IH z(layout_cons C x y z H On Step Tail)). }
exact(Back pre(layout_here C pre)).
Qed.
End Trace.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
End Head.
End QbVt.
Module QbVu.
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
Import QbVs QbVr QfM Q6P QbVt QbRc Qyq QbVo Qar QY Qn9 FrameIterationWork QaF Qbx Qcg Qac QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YgNI head(C:S->Prop)pre x:layout_trace head C pre ->Qbx.driver_prefix head x ->C pre ->clock pre<=clock x ->C x.
Proof.
intros T P End.
assert(Tail:clock pre<=clock x ->layout_path C x pre).
{ pose proof(YgNH _ _ _ T)as Path.
induction P as[|u v Pr IH On Step];intro Bound;[exact Path|].
destruct(YeL u On)as(w&G&Pos&Eq).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock v<=clock u-1)in Le.
specialize(IH ltac:(lia)).
inversion IH;subst;[lia|].
match goal with H:evaluate(YU,dec_clock u)=(None,?y) |- _=>first[exact H|congruence]end. }
intro Lt;specialize(Tail ltac:(lia));inversion Tail;subst;assumption.
Qed.
End Trace.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
 
Definition YHF(y:state 64 F):Prop:=exists ev,YF y ev/\
((exists b len,YcJ y ev b len) \/exists l data,Yj y ev 88=panSem.Word l/\Yj y l 0=panSem.Word data/\
Yj y l 16=panSem.Word(n2w 1)).
Lemma YgNJ start y kb:storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb ->
~Good y ->YHF y.
Proof.
intros(ws&item&L&_&_&_&_&_&_&Rows)Bad.
apply NNPP;intro None0.
assert(Empty:forall ev,YF y ev ->forall b len,~YcJ y ev b len).
{ intros ev A b len Hit;apply None0;exists ev;split;[exact A|left;now exists b,len]. }
apply Bad;split;[split|split].
- intros ev A q data cap Slot Data Size Small Heap.
exfalso;apply(Empty ev A data(8*cap));right;exists q,cap;auto 8.
- intros ev A.
refine(Y3O y ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Rows _).
intros r I b len c k Alloc;exfalso;exact(Empty ev A b len Alloc).
- intros ev A(w&row&b&len&c&k&_&Alloc&_);exact(Empty ev A b len Alloc).
- intros ev A q data Slot Data Tiny;apply None0;exists ev;split;[exact A|right;exists q,data;auto].
Qed.
End Head.
End QbVu.
Module QbVv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbVu Qnq QY QT Qag QbAw QbAv Qcc QjA QZ Qap QaF QQ Qs5 Qab Qaf QJ QeN QN QG QsU.
Open Scope N_scope.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Opaque evaluate Yh.
Local Example ev_check:keeps_key(strlit "ev")Ymw emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP Yh(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yi guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Import lemmas.
Definition YgNK {F}(x:state 64 F)ev:Prop:=exists l data,scratchStart<=w2n data/\w2n data+32<=w2n l/\w2n l+24<=w2n ev/\
Yj x ev 88=panSem.Word l/\Yj x l 0=panSem.Word data/\Yj x l 16=panSem.Word(n2w 4).
Lemma YgNL {F}(x:state 64 F)ev:YF x ev ->YgNK x ev ->
(forall a,Yed x ev a ->scratchStart<=w2n a) ->~YHF x.
Proof.
intros E(l&data&Low&_&_&Slot&Data&Size)Scr(e&Act&Case).
unfold YF in E,Act;rewrite E in Act;injection Act as<-.
destruct Case as[(b&len& [Del|(q&cap&Name&Read&_&_&Heap&_)])|(q&b&Name&_&Tiny)].
- exact(YfIe x ev b len Scr Del).
- rewrite Slot in Name;injection Name as<-;rewrite Data in Read;injection Read as<-;lia.
- rewrite Slot in Name;injection Name as<-;rewrite Size in Tiny;discriminate.
Qed.
Lemma YgNM input ctxt s0 k en t ev rv(cut l data:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->w2n cut<w2n data ->w2n data+32<=w2n l ->w2n l+24<=w2n ev ->Yj en ev 88=panSem.Word l ->Yj en l 0=panSem.Word data ->Yj en l 8=panSem.Word(n2w 0) ->Yj en l 16=panSem.Word(n2w 4) ->scratchStart<=w2n cut ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->Yj t ev 88=panSem.Word l/\Yj t l 0=panSem.Word data/\Yj t l 16=panSem.Word(n2w 4).
Proof.
intros D start M Enter Fr Ev Low Buf Header Slot Data Count Size High Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YfFn en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- unfold Yj;rewrite(f_equal fst Same:memory t=memory en);auto.
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ev_check At))Ev)as Owner.
destruct(Ydl x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry&_&_&Log).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall u i,w2n u<=w2n ev ->i<=88 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(K:forall a,scratchStart<=w2n a ->memory x a=memory en a).
{ intros a A;exact(YfFm input ctxt s0 k en x log_site log_args a D(proj1 M)Enter A At(conj eq_refl eq_refl)). }
assert(W:forall a,w2n l<=w2n a ->w2n a<>w2n l+8 ->memory t a=memory en a).
{ intros a L N;rewrite(f_equal fst Same:memory t=memory z),<-(K a ltac:(lia)).
refine(YcMp(set_locals ls(dec_clock x))z ev entry l data(n2w 0)(n2w 4)v
Cx Name Log _ _ _ _ ltac:(change(0<4);lia)Ex a _ _).
1-4:unfold Yj;change(memory(set_locals ls(dec_clock x)))with(memory x);rewrite K by(rewrite Off by lia;lia);assumption.
- intro Eq;subst a;rewrite Off in N by lia;lia.
- change((n2w 0*n2w 8:word 64)%w)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0);intro Eq;subst a;lia. }
unfold Yj;rewrite !W by(rewrite Off by lia;lia);auto.
Qed.
End QbVv.
Module QbVw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG1 QbVu QbVv QY QT Qag Qa2 Qe5 Qd2 Qf5 Qcc QjA QbD Qap QfQ Qak QaF QbBM QbG QaU Qbn QQ QnA Qs5 Qab QgI QbBF Q8X QdG Q5J QW1 Q5S Qj4 Qaf QJ Qbu Qac Qah QdN Qaa QN QG QbAF QlO QxC Qgx Qae Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgNN input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Ykq mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfI5 ev a ->evaluate(Ykq,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yd0 Ykq mid P Ykq).
{ refine(Yyp _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf7 _ YbSd p Q s t rr(YP _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YP _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbSd _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yh(strlit "run_precompile")=Some([(strlit "idx",One)],(Yhh,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yhh ls rt)by(exists vs;auto).
split.
*pose proof(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ymw(strlit "run_precompile")=true))as B.
rewrite(Yar _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(YfIL input ctxt initial k p s args ls rt ev a rr t D(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y1O a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
Theorem YgNO input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfI5 ev a ->Yj en ev 112=panSem.Word msg ->YiC en msg ->evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YdA2 en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yays en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YW1 en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuR Ykq)(YC2 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Ykq mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YgNN input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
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
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgNP input ctxt s0 k s t ev rec ret cut msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycu s ev rec ->
(forall a,Yed s ev a ->scratchStart<=w2n a) ->
(forall a,Yed s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yj s ev 112=panSem.Word msg ->YiC s msg ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YgX s ev cut ->scratchStart<=w2n cut ->~YHF t.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YTE _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yy en=Yy s)by(unfold Yy;rewrite Mem,Glo;reflexivity).
destruct(YfIZ s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,YeF ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnS st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YJV _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,YeF ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YQ _ _ _ _ B Men)as Mz.
pose proof(YQ _ _ _ _ Run Ms)as Mt.
assert(ActEn:YF en ev)by(unfold YF;rewrite Glo;exact Ev).
assert(Q:YiC en msg).
{ destruct Quiet as(flag&Read&Q);exists flag;split;[unfold Yj;rewrite Mem;exact Read|].
rewrite Mem,(f_equal memaddrs Entry:memaddrs en=memaddrs s),(f_equal structs Entry:structs en=structs s);exact Q. }
assert(PtrEn:Yj en ev 112=panSem.Word msg)by(unfold Yj;rewrite Mem;exact Ptr).
assert(Hpz:exists hp,Yo s hp)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap s _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
assert(Keep:forall a,Yed s ev a ->memory t a=memory s a).
{ intros a A;rewrite(Kt a(YfAp s ev rec hp a(YeM s ev rec Pk)Fr Hpz Rlow A)).
assert(Observed:YfI5 ev a).
{ destruct(Out a A)as[->|[->|Side]];[right;exists 88;auto|right;exists 136;auto|left;left;exact Side]. }
rewrite(YgNO input ctxt s0 k en ev msg a rr z D Ren ActEn Fr(Scr a A)Observed PtrEn Q B Flow),Mem;reflexivity. }
assert(ActT:YF t ev).
{ unfold YF;rewrite<-Ev;exact(Yar _ _(proj1 active_writer_table)(Yi guestFn_frame_start,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run). }
apply(YgNL t ev ActT).
- destruct Fresh as(l&data&Lo&Buf&Header&Slot&Data&_&Cap).
exists l,data;split;[lia|split;[exact Buf|split;[exact Header|]]].
assert(Name:Yed s ev(ev+n2w 88)%w)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
assert(Fields:forall i,List.In i[0;16] ->Yed s ev(l+n2w i)%w)by(intros i I;right;exists l;split;[exact Slot|exists i;cbn in I|-*;tauto]).
unfold Yj;rewrite(Keep _ Name),(Keep _(Fields 0 ltac:(cbn;auto))),(Keep _(Fields 16 ltac:(cbn;auto)));auto.
- intros a A;exact(Scr a(Y53 s t ev rec a Pk Keep A)).
Qed.
End QbVw.
Module QbVx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbVv QY QT Qag Qci QjA QZ Qap QfQ QaF QR7 QbBM QaU QQ QnA Qfb Qs5 QgI Qj8 QbAz QdG Q5J Qaf Qao QJ QYG Qaa QG QkT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example writer_bodies:bodyof(strlit "run_precompile")=Yhh/\
bodyof(strlit "emit_transfer_log")=Yi guestFn_emit_transfer_log/\YeH(strlit "emit_transfer_log")=true.
Proof. split;[|split];vm_compute;reflexivity. Qed.
Theorem YgNQ input ctxt s0 k p z rr ev rec cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->Ycu p ev rec ->
(forall a,Yed p ev a ->YwM p a) ->YgX p ev cut ->scratchStart<=w2n cut ->evaluate(prologue,p)=(rr,z) ->Yaf rr ->YgNK z ev.
Proof.
intros D start M Root Act Fr Pk Move(l&data&Low&Buf&Header&Slot&Data&Count&Size)High Run Flow.
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_).
assert(O88:Yed p ev(ev+n2w 88)%w)by(left;exists tab;split;[exact P136|left;reflexivity]).
assert(Ol:forall i,List.In i[0;8;16] ->Yed p ev(l+n2w i)%w)by(intros i I;right;exists l;split;[exact Slot|exists i;split;[exact I|reflexivity]]).
exists l,data;split;[lia|split;[exact Buf|split;[exact Header|]]].
set(P:=fun x:state 64 HostMemory.HostMemory=>Yj x ev 88=panSem.Word l/\
Yj x l 0=panSem.Word data/\Yj x l 16=panSem.Word(n2w 4)).
apply(YfGB p z P 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t Eq;unfold P,Yj;now rewrite(f_equal fst Eq:memory t=memory u).
- exact(conj Slot(conj Data Size)).
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _(Us&Ud&Uc).
pose proof(Yn _ _ _ _ _ _ Root At)as Ru.
pose proof(YP _ _ Cp _ _ At)as Cu.
pose proof(eq_trans(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
destruct(Y3D f Wr)as[->|[->| ->]].
+assert(K:forall a,Yed p ev a ->memory t a=memory u a)by(intros a A;exact(Move a A site u args body ls rt At Here Enter r t Ex Fl)).
unfold P,Yj;rewrite(K _ O88),(K _(Ol 0 ltac:(cbn;auto))),(K _(Ol 16 ltac:(cbn;auto)));auto.
+pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 writer_bodies)in Eb;subst body.
assert(K:forall i,i<=16 ->Yj t l i=Yj u l i).
{ intros i I.
assert(O:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:scratchStart<=w2n(l+n2w i)%w)by lia.
assert(Outside:w2n(l+n2w i)%w<w2n ev)by lia.
exact(YfHy input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr A(or_introl(or_introl Outside)) (@QnA.Y1O HostMemory.HostMemory _ A)Ex Fl). }
unfold P;rewrite !K by lia;split;[|auto].
unfold Yj;rewrite(YfIM input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl);exact Us.
+pose proof(Yr4 u _ args body ls rt Cu Enter(proj2(proj2 writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 writer_bodies))in Eb;subst body.
set(en:=set_locals ls(dec_clock u))in*.
assert(Child:child_run site u(Yi guestFn_emit_transfer_log)en).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(YjE(_,en)(YP _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
refine(YgNM input ctxt s0 k en t ev _ cut l data D M Ren Fr EvU Low Buf Header Us Ud _ Uc High Ex).
change(Yj u l 8=panSem.Word(n2w 0));unfold Yj.
refine(eq_trans(YW7 input ctxt s0 k p u site(l+n2w 8)%w 0 D Root(N.le_0_l _)_ At(ex_intro _ args Here))Count).
intros q w args' b' ls' rt' r' z' At' Here' Enter' E' F' _.
exact(Move _(Ol 8 ltac:(cbn;auto))q w args' b' ls' rt' At' Here' Enter' r' z' E' F').
Qed.
End QbVx.
Module QbVy.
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
Import QG1 QbVv QbVx QY QT Qag Qa2 Qe5 Qd2 Qf5 Qcc QjA QZ QbD Qap QfQ QaF QbG QaU QQ Qs5 Qab Qj8 QdG Q5J Q5S QJ Qac Qah Qaa QN QG QbAF QlO QxC Qgx Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YmF)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgNR input ctxt s0 k s t ev rec ret cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycu s ev rec ->
(forall a,Yed s ev a ->scratchStart<=w2n a) ->
(forall a,Yed s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->forall a,Yed s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YwM en a) ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YgX s ev cut ->scratchStart<=w2n cut ->YgNK t ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YTE _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yy en=Yy s)by(unfold Yy;rewrite Mem,Glo;reflexivity).
destruct(YfIZ s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,YeF ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnS st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YJV _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,YeF ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YQ _ _ _ _ B Men)as Mz.
pose proof(YQ _ _ _ _ Run Ms)as Mt.
destruct(YfIa input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move en Site Entry a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yo z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->YeF ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,Yed z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(YfAp z ev rec hp a(YeM z ev rec Pz)Fr Hpz Rlow A))).
assert(Fen:YgX en ev cut).
{ unfold YgX,Yj;rewrite Mem;exact Fresh. }
destruct(YgNQ input ctxt s0 k en z rr ev rec cut D M Ren
ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Move en Site Entry a(or_introl(Oen a A)))Fen High B Flow)as(l&data&Lo&Buf&Header&Slot&Data&Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i[0;16] ->Yj t l i=Yj z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold Yj;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QbVy.
Module Q2m.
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
Import Qzz QNs QY QT QU QjU QaL Qak MessageFields Qe3 Qaw QiO QN QaY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Lemma YgNS {F} (s t:state 64 F)m parent gas bank sender recipient ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->Yaon s gas bank ->Ya s(strlit "caller")sender ->Ya s(strlit "current_target")recipient ->evaluate(Yadj,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\ Yj t m 16=panSem.Word sender/\ Yj t m 32=panSem.Word recipient.
Proof.
intros M P(Sc&G&B& (a&b&c&d&Quad) &tr&st&dis&Tr&St&Dis)Caller Current.
rewrite checked_message_program;intro E.
destruct(Sc(strlit "target")ltac:(cbn;auto))as(target&Target).
unfold Yaoe in E;cbn[write_fields]in E.
destruct(YcO _ _ _ _ _ _ E)as(s0&S0&E0).
destruct(Ybl _ _ _ _ S0)as(L0&_).
destruct(YcO _ _ _ _ _ _ E0)as(s1&S1&E1).
destruct(Ybl _ _ _ _ S1)as(L1&_).
destruct(YcO _ _ _ _ _ _ E1)as(s2&S2&E2).
destruct(local_store_frame s1 s2 m(strlit "caller")sender 16)as(L2&Send&_);try solve[unfold Ya;rewrite L1,L0;assumption];try exact S2.
destruct(YcO _ _ _ _ _ _ E2)as(s3&S3&E3).
destruct(local_store_frame s2 s3 m(strlit "target")target 24)as(L3&_&Keep3);try solve[unfold Ya;rewrite L2,L1,L0;assumption];try exact S3.
destruct(YcO _ _ _ _ _ _ E3)as(v&S4&T).
destruct(local_store_frame s3 v m(strlit "current_target")recipient 32)as(L4&Recv&Keep4);try solve[unfold Ya;rewrite L3,L2,L1,L0;assumption];try exact S4.
assert(Lv:locals v=locals s)by congruence.
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(YcO _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(YcO _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(YcO _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(Yaom x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybl _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(Yaoi Yaof _ _ _ _ _ My Sy Yaok T3)as(z&Lz&Fz&T4).
assert(L:locals z=locals s)by congruence.
destruct(Yadp z t m parent tr st dis ret)as(actual&Read& -> &Depth&Ft);try solve[unfold Ya;rewrite L;assumption];try exact T4.
split;[reflexivity|split];unfold Yj;rewrite Ft,Fz,Fy,Fx,Fw;try frame_offsets.
1:rewrite Keep4,Keep3;[exact Send|frame_offsets|frame_offsets].
all:try exact Recv.
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.
Lemma YgNT {F}(s t:state 64 F)fp sp gas bank sender recipient ret:code s=Yh ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Yaon s gas bank ->Ya s(strlit "caller")sender ->Ya s(strlit "current_target")recipient ->evaluate(Yi guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\ Yj t m 16=panSem.Word sender/\ Yj t m 32=panSem.Word recipient.
Proof.
intros C Sp Fp Ordered Args Caller Current E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(QiO.YRn _ _ _ Read)as([parent] & ->).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yh(strlit "msg_new_scratch")=Some([],(Yi guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yaoo alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
exists m;apply(YgNS entry z m parent gas bank sender recipient ret M P(Yaop s u parent m gas bank Args));try exact Fields.
all:unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption.
Qed.
End Q2m.
Module QPy.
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
Import Q2m QuB QkU Qqi QY QT Qk5 QPc QU QZ Q2L Qth QNj QaN QcH MessageFields Qaw Qrl Qbl Qpa Qj4 QJ Qac Qa4 QN Qks Qbf QeD QnT Qa5.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Definition transfer_arguments {F}(s t:state 64 F)m:Prop:=forall sender recipient,Ya s(strlit "caller")sender ->Ya s(strlit "to")recipient ->Yj t m 16=panSem.Word sender/\Yj t m 32=panSem.Word recipient.
Theorem YgNU {F}(s t:state 64 F)vs ls rt fp sp gas bank m:code s=Yh ->extra.OPT_MMAP(eval s)Yaov=Some vs ->lookup_code Yh(strlit "child_message")vs=Some(Yi guestFn_child_message,(ls,rt)) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->Yaon(set_locals ls(dec_clock s))gas bank ->evaluate(Yi guestFn_child_message,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord m)),t) ->transfer_arguments s t m.
Proof.
intros C Args Look Sp Fp Ord Inputs Body sender recipient Caller To.
assert(Keys:Ya(set_locals ls(dec_clock s))(strlit "caller")sender/\
Ya(set_locals ls(dec_clock s))(strlit "current_target")recipient).
{ cbn[Yaov List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
repeat split;reflexivity. }
destruct(YgNT(set_locals ls(dec_clock s))t fp sp gas bank sender recipient(ValWord m)C Sp Fp Ord Inputs(proj1 Keys) (proj2 Keys)Body)as(msg& [= <-] &Fields);exact Fields.
Qed.
Definition YgNV:=strlit "caller"::strlit "to"::YdEy.
Theorem YgNW {F}(s t:state 64 F)ev empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybo s Qth.child_msg_site v/\
evaluate(Qth.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Yl t=Yl last/\YA3 YgNV s v/\globals v=globals s/\
(forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YdEx;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem YgNX {F}(s t:state 64 F)ev rec tail empty:code s=Yh ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Yjo ev rec tail ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybo s launch_tail site/\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168/\Yj site m 160=Yj s ev 176/\
Yl t=Yl last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymd s ->YiC site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YgNW s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qth.child_msg_site,Ybo in Bind,Here;rewrite Yaow in Bind,Here.
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YSS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yh)by(rewrite(Ylt _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YJt(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd5D(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YQy(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yj v ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Frame;intros i In Eq;apply Qa5.Yds in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YWj(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbD _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgNU v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold YgNV;cbn;auto);assumption. }
intro Q;change(YiC endc m);eapply YdF7;[exact Cv|exact(YdF6 s v Q(fun k I=>Slots k(or_intror(or_intror I))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End QPy.
Module QbVz.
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
Import alignment.
Import SourceSemantics Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import QbVu QbVw QbVy QbVv QY QT Qk5 Qag Qcc QjA Qn9 Qcx QcZ QZ QbD Qap QbDV QjW QfQ QPy QaF Qaj QV7 QtM QbG QBt QQ QbDT Qgp Qo1 Qs5 Qab Qbl Qj8 QdG Q5J Qpa Qj4 QJ Qac Qah QaS Qkk Qmv QiW Qkl Qaa QN QG Qxv Qks QQ1 Qau Qrl QU Qae Qa2 Qbo QiZ Qbg Qx9 Qc7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YgNY {F}(x y:state 64 F):Yy x=Yy y ->YHF x ->YHF y.
Proof.
intros Same;unfold YHF,YF,YcJ,Yev,Yj.
now rewrite(f_equal fst Same:memory x=memory y),(f_equal snd Same:globals x=globals y).
Qed.
Definition YgNZ(s en:state 64 HostMemory.HostMemory) (msg:word 64):Prop:=exists entry child cr a final out,reached Ybo s(Yi guestFn_frame_start)entry/\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
reached(Yi guestFn_frame_start)entry prologue en/\Yl en=Yl entry/\
YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\
Ycu entry child cr/\Yj entry child 112=panSem.Word msg/\~YiC entry msg/\
(Yed entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w) /\
scratchStart<=w2n a/\Yd8(w2n a)(globals en) /\~YwM en a/\
(exists hp,table_heap_frame s en hp hp) /\
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") /\
(exists site,reached Ybo s Qrl.launch_tail site/\Ya site(strlit "cm")msg/\
transfer_arguments s site msg/\ forall off,off<=168 ->Yj en msg off=Yj site msg off).
Definition YgNa(s:state 64 HostMemory.HostMemory):Prop:=exists en msg,YgNZ s en msg.
Theorem YgNb input ctxt s0 k s t ev rec tail:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybo s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->
(Ymd s \/ ~YgNa s) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->~YHF t.
Proof.
intros D start Site Ev Ga Ar Geo MoveC Run.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Mtop:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Mtop Site)as Ms.
destruct(Yez input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YgNX s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Older&Qt&Args).
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
destruct(YdFD Ybo s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(Yn _ _ _ _ _ _ Site LocalOpen)as Reach.
pose proof(Yn _ _ _ _ _ _ Site R)as Rsite.
pose proof(path_mapped _ _ _ _ Mtop Rsite)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaK en hp fp msg)by(unfold YaK;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:Ybz hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YL2;rewrite(proj2 Ms)in Valid;exact Valid).
unfold Ybz;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Mtop Reach)as Me.
pose proof(YGE en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(exact(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yqo en)by(exact(Yez input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
assert(SpRec:w2n sp<=w2n rec)by(destruct Ar as(f&top&_&T&Cl);rewrite Sp in T;injection T as<-;lia).
destruct(Y5z en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&_).
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YG7 en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YT0 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YdBf Ybo s ready endcall cr rv
After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&_&_&Keep&Body&Fin).
pose proof(Yn _ _ _ _ _ _ Site LocalStart)as Re.
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
assert(EmO:Ybh opened)by(pose proof(Ytt _ _ _ _(strlit "evm_empty")Em Open)as(e&Ew);exists e;exact Ew).
destruct(YfAR input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c1&r1&R1&Cur1&_&Full1).
injection R1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(Full1 ltac:(destruct Fr as(_&Rf&_);lia))as Po.
destruct(YfTC input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c2&r2&R2&Cur2&Wo).
injection R2 as<-;rewrite Cur in Cur2;injection Cur2 as<-.
destruct(YfTO en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(Ko:forall a,Yed opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo&_)]];[rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|exact Lo]. }
assert(Emp:Ybh entry)by(unfold Ybh;rewrite Gentry;exact EmO).
assert(Ev':FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child))by(rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Final:Yy t=Yy final).
{ transitivity(Yy last);[unfold Yy;rewrite(f_equal memory Outer:memory t=memory last),(f_equal globals Outer:globals t=globals last);reflexivity|rewrite Last;exact Fin].
}
assert(Pkc:Ycu entry child cr).
{ apply(Yns opened entry child cr Po(Yz6 opened entry Mo Men));[intros low Lw;unfold YaJ in*;rewrite Gentry;exact Lw|exact Ko].
}
assert(Wc:forall a,Yed entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n cr+104<=w2n a/\w2n a<w2n child)).
{ intros a A;exact(Wo a(Y53 opened entry child cr a Po Ko A)).
}
assert(Frc:YgX entry child(cr+n2w 103)%w).
{ apply(YtJ opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
}
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(ScrE:forall a,Yed entry child a ->scratchStart<=w2n a)by(intros a A;destruct(Wc a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,Yed entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)by(intros a A;destruct(Wc a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(YTD en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Off by lia;lia]. }
assert(QuietSound:YiC entry msg ->~YHF t).
{ intros Q.
intro Bad;refine(YgNP input ctxt s0 k entry final child cr out(cr+n2w 103)%w msg
D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE Ptr Q Body Frc _(YgNY t final Final Bad)).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct MoveC as[Quiet|No].
{ apply QuietSound.
apply(YdEv site entry msg(w2n msg)Room(N.le_refl _)(Yz6 site entry Msite Men));[|exact(Qt Quiet)].
intros a Hi;rewrite(Above a ltac:(lia)),(Preserve Em a Hi),(f_equal fst Data:memory en=memory site);reflexivity. }
intro Loss.
assert(Busy:~YiC entry msg)by(intro Q;exact(QuietSound Q Loss)).
destruct(YbV3 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
assert(MoveC:forall p,reached(Yi guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->forall a,Yed entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YwM p a).
{ intros p R0 SF a Own;apply NNPP;intro Miss;apply No.
assert(High2:w2n cr+104<=w2n a).
{ destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
assert(Order0:Yd8(w2n a)(globals p)).
{ rewrite(f_equal globals SF:globals p=globals entry),Gentry;exists fp0,sp0;repeat split;try assumption;lia. }
exists p,msg,entry,child,cr,a,final,out.
assert(Scr:scratchStart<=w2n a)by lia.
assert(Gp:globals p=globals opened)by(rewrite(f_equal globals SF:globals p=globals entry);exact Gentry).
assert(Mp:mapped p)by exact(path_mapped _ _ _ _ Men R0).
assert(Saved:forall x,~YI1 cr x ->memory p x=memory opened x).
{ intros x Hx;rewrite(f_equal memory SF:memory p=memory entry),(Keep x Hx);exact(f_equal(fun m=>m x)(f_equal memory AF:memory ready=memory opened)). }
assert(Keys:forall key,List.In key(map strlit["bs";"ts";"journal"]) ->FLOOKUP(globals p)key=FLOOKUP(globals s)key).
{ intros key In.
assert(Check:call_global_check key(preserves_key key 10)(Yi guestFn_frame_open)=true)by(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity).
rewrite Gp,(YbI key _(Ybx key 10)_ Check en opened _(proj1 Me)Open),Gen.
destruct In as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Jr:FLOOKUP(globals p)(strlit "journal")=FLOOKUP(globals s)(strlit "journal"))by(apply Keys;cbn;auto).
repeat first[assumption|split].
- destruct(YVm en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Ko0&_).
exists hp;constructor.
+exact Hp.
+unfold Yo;rewrite Gp;exact Ho.
+exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
+exact(conj(N.le_refl _)Limit).
+apply Keys;cbn;auto.
+apply Keys;cbn;auto.
+now rewrite(proj2 Mp),(proj2 Ms).
+exact(reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ LocalStart R0)).
+intros x X;rewrite Saved.
*rewrite Ko0 by lia;rewrite(f_equal fst Data:memory en=memory site);apply Older;left;lia.
*intros(i&L& ->);rewrite Yq in X by lia;lia.
- exists site;split;[exact R|split;[exact Cm|split;[exact Args|]]].
intros i I;unfold Yj;rewrite(f_equal memory SF:memory p=memory entry).
rewrite Above by(rewrite Yq by lia;lia).
rewrite(Preserve Em)by(rewrite Yq by lia;lia).
now rewrite(f_equal fst Data:memory en=memory site). }
assert(Starter:YgNK final child).
{ refine(YgNR input ctxt s0 k entry final child cr out(cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body Frc _).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfTP input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE
MoveC Body)as(_&Ocf&_).
assert(ActF:YF final child).
{ unfold YF;rewrite<-Ev';exact(Yar _ _(proj1 active_writer_table)(Yi guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body). }
exact(YgNL final child ActF Starter(fun a A=>ScrE a(Ocf a A)) (YgNY t final Final Loss)).
Qed.
Theorem YgNc input ctxt s0 k s t ev rec tail:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybo s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjo ev rec tail ->
(Ymd s \/ (forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yi guestFn_frame_start)entry ->reached(Yi guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->Yed entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YwM en a)) ->evaluate(Ybo,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->~YHF t.
Proof.
intros D start Site Ev Ga Ar Geo Move Run.
refine(YgNb input ctxt s0 k s t ev rec tail D Site Ev Ga Ar Geo _ Run).
destruct Move as[Q|Move];[now left|right].
intros(en&msg&entry&child&cr&a&final&out&Path&_&R&SF&Act&_&_&_&_&_&_&_&Own&_&_&Miss&_).
exact(Miss(Move entry en child a(Yn _ _ _ _ _ _ Site Path)R SF Act Own)).
Qed.
End QbVz.
Module QbW0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPB QbVz QY QT Qc7 QaJ Qap QfQ QaF QbS Qbk Qs5 Qai Qj8 QdG Qer Qj4 QJ Qac Qaa QN QG Qks QPy Qrl QU Qm5 QdC Qbo Qvc.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YgNd(s:S):Prop:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,Ybv s bs pl rows n bo arr tx log builder anchor fence first/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Ya s(strlit "caller")sender/\Ya s(strlit "to")recipient/\
YcL bs sender/\YcL bs recipient.
Definition YgNe(s:S):Prop:=exists en msg,YgNZ s en msg/\
~Yg0W en msg/\~Yfvu en/\
~YgNd s.
Lemma YgNf(s en site:S)msg hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->Yj en msg off=Yj site msg off) ->transfer_arguments s site msg -> ~Yg0W en msg ->~YgNd s.
Proof.
intros Frame J Cells Args Miss(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&
(R&Ix&Fld&Links) &Log&From&To&A&B).
apply Miss;exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(Yse s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
destruct(Args sender recipient From To)as(Send&Recv).
rewrite J,Cells,Cells by lia;auto.
Qed.
Theorem YgNg input ctxt s0 k lower d u s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YA d ->evaluate(YA,d)=(None,u) ->lower<=clock u ->reached YA d Ybo s ->YgNa s ->YgNe s.
Proof.
intros D start U P Site Run Time R(en&msg&Context0).
pose proof Context0 as(entry&child&cr&a&final&out&Path&Ret&Local&Frame&Act&Cur&Fr&Lo&Gap&Full&At&Busy&Own&High&Order&Miss& (hp&Heap) &Jr&site&Here&Cm&Args&Cells).
pose proof(Yn _ _ _ _ _ _ R(Yn _ _ _ _ _ _ Path Local))as Nested.
pose proof(Yn _ _ _ _ _ _ Site Nested)as Pro.
destruct(evaluate(prologue,en))as[res fin]eqn:Whole.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Nested Run Whole))as Cut.
exists en,msg;split;[exact Context0|].
assert(N:~Yg0W en msg).
{ intro Rows;apply Miss.
assert(Ev:YF en child)by(unfold YF;rewrite(f_equal globals Frame:globals en=globals entry);exact Act).
assert(Ptr:Yj en child 112=Word msg)by(unfold Yj;rewrite(f_equal memory Frame:memory en=memory entry);exact At).
exact(Yg0X input ctxt s0 k lower en res fin child msg D U P Pro Whole Cut Ev Fr Ptr
Rows a High Order). }
split;[exact N|split].
- intro Tables;apply Miss;apply(YfCk input ctxt s0 k en a D Pro High).
exact(Yfvv input ctxt s0 k en res fin a lower D U P Pro Whole Cut High Order Tables).
- exact(YgNf s en site msg hp Heap Jr Cells Args N).
Qed.
End QbW0.
Module QbW1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbW0 Q7E QsL QY QU Qm5 Qbk QJ Qah QN QdC Qks Qbf.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
 
Definition YgNh(pre u:S):Prop:=exists bs pl rows n bo arr tx log builder anchor fence first,Ybv pre bs pl rows n bo arr tx log builder anchor fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\
(forall to,Ya u(strlit "to")to ->YcL bs to) /\
(exists pm,Ya u(strlit "msg")pm/\
forall sender,Yj pre pm 32=panSem.Word sender ->YcL bs sender).
Lemma YgNi body target(h pre u en:S):evaluate(body,h)=(None,pre) ->reached target h Ybo en ->Yy pre=Yy u ->Yy en=Yy pre ->YEx u en ->YgNh pre u ->YgNd en.
Proof.
intros Prefix Reach Data Same(sender&recipient&From&To&LocalTo&Case)
(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&Tables&Log&ToOk&pm&Pm&FromOk).
pose proof(evaluate_invariants _ _ _ _ Prefix)as(D&_&B&_).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
- refine(Yel pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
+rewrite D;exact(YbD _ _ _ _ Reach).
+rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- rewrite(f_equal snd Same:globals en=globals pre).
refine(conj Log(conj From(conj To(conj _(ToOk recipient LocalTo))))).
destruct Case as[->|Field];[exact(ToOk recipient LocalTo)|apply FromOk].
unfold Yj;rewrite(f_equal fst Data:memory pre=memory u);exact(Field pm Pm).
Qed.
End QbW1.
Module QbW2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbNi QbW1 QbNh Qx7 QY QT QU QZ Qap QaF Qm5 QaN QQ Qbk QN QdC Qad.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition current_key(h pre:S)ev bs:Prop:=exists pm addr,Yj h ev 112=panSem.Word pm/\
Yg0K ev(pm+n2w 32)%w/\
Yj h pm 32=panSem.Word addr/\Yj pre pm 32=panSem.Word addr/\
YcL bs addr.
Definition YgNj(h pre:S)ev:Prop:=exists bs pl rows n bo arr tx log builder anchor fence first,Ybv pre bs pl rows n bo arr tx log builder anchor fence first/\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\current_key h pre ev bs.
Lemma YgNk ev bs:YH ev ->YcL bs(ev+n2w 240)%w.
Proof.
intros(L&H&_);right;change(w2n Yz)with scratchStart.
change(w2n ev+280<=2965299200)in H.
rewrite Yq;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YgNl(h pre u:S)ev f tgt:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->YH ev ->YF h ev ->caller_path Yb0 tgt u(Yi f)h ->YgNj h pre ev ->YgNh pre u.
Proof.
intros Kind M Fr Ev Path(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&Tables&J&pm&addr&Ptr&Safe&Old&New&Key).
assert(A:Yg0U h u ev).
{ destruct Kind as[->| ->].
- exact(Yg0V h u ev 241 tgt(or_introl eq_refl)M Fr Ev Path).
- exact(Yg0V h u ev 242 tgt(or_intror eq_refl)M Fr Ev Path). }
destruct A as(p&to&P&Msg&To&Cases).
rewrite Ptr in P;injection P as<-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first.
refine(conj Tables(conj J(conj _(ex_intro _ pm(conj Msg _))))).
- intros w W;unfold Ya in W,To;rewrite To in W;injection W as<-.
destruct Cases as[->|Field];[exact(YgNk ev bs Fr)|].
specialize(Field Safe);rewrite Old in Field;now injection Field as<-.
- intros w W;rewrite New in W;now injection W as<-.
Qed.
End QbW2.
Module QRi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA Qty Qo3 Qar Qt2 Qh7 Qap QbK Qye QaU Qk9 QQ Qfq Qi2 QQ2 Qao QJ QN Qdv QG Qae Qea Qam QaW Qau QmH QY QZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Section PaidTables.
Context(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Definition Yj4 {F}(x:state 64 F):Prop:=Yet x bs pl rows n bo arr tx log builder msg fence first/\
Yb1 x tx/\Yf9 x tx.
Lemma Yxs {F}(x t:state 64 F):Yj4 x ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->memaddrs t=memaddrs x ->be t=be x ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory x q) ->Yj4 t.
Proof.
intros(Ix&Order&St&Cr)Keys Dom Byte Keep.
split;[exact(YSu x t _ _ _ _ _ _ _ _ _ _ _ _ Ix Keys Dom Byte Keep)|].
pose proof(proj1(proj1 Ix))as R.
pose proof R as(hp&_&_&_&H&_&Hi&BT&_).
assert(P:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact H).
assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
change(w2n hp<=scratchStart)in Hi.
destruct(YTZ x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a ltac:(lia)))as(Cells&Transfer).
split.
- apply(YhK x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)].
all:cbn[tx_rows List.In];auto 10.
Qed.
Lemma Y3P(start x t:state 64 HostMemory.HostMemory)ev rec site args p ls rt r:panSem.code start=Yh ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Y1o x ev rec ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->Yj4 x ->Yj t msg 32=Yj x msg 32/\Ypo x t ev/\Yj4 t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl Tables.
assert(Fn:FLOOKUP Yh(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yda,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ykm _(YjV 4)Yda ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
{ pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&_&_&Hi&_&_&_&Msg&Fit&_).
unfold Yj;apply Low;refine(N.le_trans _ _ _ _ Hi);rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
{ intros a A;apply Hz;[lia|apply YdFG|apply YdFG];lia. }
apply(Yxs x t Tables K Dom Be).
intros q End;exact(Low q End).
Qed.
End PaidTables.
End QRi.
Module QkL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qjh QaA Qar Q2P QU Qb0 Qan QQ Qs4 Qn5 Qai QJ Qaa QaI QaR QN QkC QG QxJ QT.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YeT {F}(s t:state 64 F)bs tx msg fence first:Prop:=forall owns,Y7 s bs tx msg fence first owns ->exists more,Y7 t bs tx msg fence first more/\
forall b len,owns b len ->more b len.
Lemma Yqf {F}(s u t:state 64 F)bs tx msg fence first:YeT s u bs tx msg fence first ->YeT u t bs tx msg fence first ->YeT s t bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(mid&M&L);destruct(B mid M)as(more&T&H).
exists more;split;[exact T|intros b len I;exact(H b len(L b len I))].
Qed.
Theorem Y6T input ctxt initial k en z ret lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yaz en ev rec ->Yao en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->YeW en bs key ->Ya en(strlit "addr")key ->YeT en z bs tx msg fence first/\
forall a,w2n rec<=w2n a ->memory z a=memory en a.
Proof.
intros D start At U P Run Low Stack RM Sponge key Kp Kb Ka.
split.
2:{ destruct(YeX en ev rec Stack)as(sp&Sp&Lo&Hi).
intros a A;exact(Y3i input ctxt initial k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low). }
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YqH en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yi guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
exists O;split;[exact ROz|intros b len I;now left].
Qed.
End QkL.
Module QbW3.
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
Import Qmf QaA QaB Qjt QkL QbHN QbN7 Qar QY QT Q2P QU QC1 Qcx QZ Qap QaF QQ QbO QSw Qbl Qac Qby Qbm Ql9 QaR QN Qas QcY QhO Qae Qcp Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
Import extra.
Import alignment.
Lemma YgNm {F}(s t:state 64 F)ev r hp addr ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit BsR TxR MsgR Init.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycg s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc5 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygp 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yh(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yi guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
apply(Yhg fin t bs tx msg fence first owns(eq_trans EndFrame Inner)).
exact(proj1(YfyR en fin bs tx msg fence first r hp addr(n2w 1)rv owns BsR TxR MsgR Men(Yhg s en bs tx msg fence first owns eq_refl Init) (or_introl S152)
(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall)).
Qed.
Lemma YgNn {F}(s t:state 64 F)ev r hp addr c ret bs tx msg fence first(owns:word 64->N->Prop):YH ev ->mapped s ->YF s ev ->Yj s ev 168=Word(Yx r) ->YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yi guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yx r) ->w2n Yz<=w2n addr ->w2n addr+Yau r<=dimword 64 ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit BsR TxR MsgR Init.
change(evaluate(Seq(If YJj YY5 panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(If YJj YY5 panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
apply(Yhg u t bs tx msg fence first owns EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJj eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc5 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
apply(Yhg fin u bs tx msg fence first owns Inner).
exact(YgNm en fin ev r hp addr rv bs tx msg fence first owns Fr M Ev S168(YhF s en hp r eq_refl eq_refl eq_refl Row)Hp Lim eq_refl WCall S152 High Fit BsR TxR MsgR(Yhg s en bs tx msg fence first owns eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact Init.
Qed.
Lemma YgNo {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:mapped s ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YEe ck,s)=(None,t) ->YeT s t bs tx msg fence first.
Proof.
intros M(N&Ix&LF&LH)Addr C E owns Rt.
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxR s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc5 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yi guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
exists O;split;[|intros q len I;now left].
apply(Yhg z t bs tx msg fence first O Ft).
exact(YgNn en z ev a hp(ev+n2w 240)%w c rv bs tx msg fence first O Fr M Act S168(YhF s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)BsR TxR MsgR(Yhg s en bs tx msg fence first O eq_refl RO)).
Qed.
End QbW3.
Module QbW4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qei Qjt QkL QW6 QbHS QOZ QbHN QbW3 Qar Qe0 QT QU Qkd Qnm Qav Qan QZ Qap QcA Qaj QnW QgB QaU Qbn Qqv QdV QQ QbS Qa6 QbO QeF Qxn QSw Qab Qai Qce QJ QeI Qac Qaa QN QkC QG QEL Qae Qau Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Lemma YuG {F}(h x y:state 64 F)bs tx msg fence first:Yl y=Yl x ->YeT h x bs tx msg fence first ->YeT h y bs tx msg fence first.
Proof.
intros Eq H;refine(Yqf h x y _ _ _ _ _ H _).
intros owns G;exists owns;split;[exact(Yhg x y _ _ _ _ _ _ Eq G)|auto].
Qed.
Lemma YVx {F}(h x y:state 64 F)bs tx msg fence first:Yln x y ->YeT h x bs tx msg fence first ->YeT h y bs tx msg fence first.
Proof.
intros(G&D&B&W)H;refine(Yqf h x y _ _ _ _ _ H _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp&_&_&_&P&A&Max&_).
refine(Ytw x y bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold Yo;rewrite G;exact P|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
Lemma YgNp {F} stmt(h s t:state 64 F)ev rec fuel r bs tx msg fence first:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->Ya5 s ev rec ->evaluate(stmt,s)=(r,t) ->YaX r ->YeT h s bs tx msg fence first ->YeT h t bs tx msg fence first.
Proof.
intros Static M Fr St Run Flow H0;refine(Yqf h s t _ _ _ _ _ H0 _).
intros owns R;exists owns;split;[|auto].
pose proof R as(hp&_&_&_&H&A&Max&_).
destruct(Ytj stmt s t ev rec fuel r Static M Fr St Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Ytw s t bs tx msg fence first owns hp hp R _).
constructor;[exact H|unfold Yo;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|].
intros a End;apply W;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem YgNq input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxE(panLang.DecCall(if ext then strlit "code" else strlit "a")(YQp ext)(YwP ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcH 3)T=true ->
(Yeh(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yak bs tx ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->let Rows:=fun x=>YeT h x bs tx msg fence first in(ext=true ->forall en z v aa ak,reached main sys(YA7 ext)en ->Y8 en ->Ycd h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YA7 ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya5 z ev rec/\Rows z) ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Rows Code.
assert(Init:Rows h)by(intros owns R;exists owns;auto).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaN _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgN _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(YVx h h t bs tx msg fence first Done Init)|apply(YuG h l1 t bs tx msg fence first F1)].
pose proof(YVx h h u1 bs tx msg fence first Keep1 Init)as Rows1.
destruct(YfgQ _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(YuG h l2 l1 bs tx msg fence first F2).
pose proof(YVx h u1 u2 bs tx msg fence first Keep2 Rows1)as Rows2.
destruct(YfgO _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(YVx h u2 l2 bs tx msg fence first Done Rows2)|apply(YuG h l3 l2 bs tx msg fence first F3)].
pose proof(YVx h u2 u3 bs tx msg fence first Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkV _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YgNp chg h u3 l3 ev rec 2 _ bs tx msg fence first Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(YgNp chg h u3 u4 ev rec 2 _ bs tx msg fence first Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Ytp u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqR chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysr chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkV _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YUK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxE u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKG start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(YgNo u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(Yqf h u4 u5 _ _ _ _ _ Rows4 Warm)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh1 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yh(YwP ext)=Some([(strlit "addr",One)],(YA7 ext,YQp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoO(YwP ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhT(YwP ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YuG h last l3 bs tx msg fence first Ft).
pose proof(Yjq u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeX en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygc h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YA7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YuG h u5 en bs tx msg fence first eq_refl Rows5).
assert(HZ:Ya5 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yd6 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Yf5 en bs tx _(YdO u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNN input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
refine(Yqf h en z _ _ _ _ _ RowsE _).
exact(proj1(Y6T input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj1 Ien))
(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YgNp T h u6 last ev rec 3 r bs tx msg fence first Ct(path_mapped _ _ _ _ Ms Next)Fr(Yh7 z u6 ev rec eq_refl(proj1 HZ))Tail Lf(YuG h z u6 bs tx msg fence first eq_refl(proj2 HZ))).
Qed.
End QbW4.
Module QCV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qei Qjt QkL QbW4 QLP Qe0 QY Qh7 QZ Qap QbK Qye Qgv Qbn QQ QbO QeF Qi2 Qxn QJ Qac Qah QN Qdv QG QkJ Qae Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Definition YkD {F}(h x:state 64 F)bs tx msg fence first ev rec addr:=YeT h x bs tx msg fence first/\cellP x ev rec addr(memory h addr).
Definition Yex(ev rec addr:word 64):=YlY ev rec addr/\YL1 ev addr/\w2n rec<=w2n addr/\
addr<>(ev+n2w 32)%w/\addr<>(ev+n2w 40)%w.
Lemma watch_frame {F}(h x y:state 64 F)bs tx msg fence first ev rec addr:Yl y=Yl x ->YkD h x bs tx msg fence first ev rec addr ->YkD h y bs tx msg fence first ev rec addr.
Proof.
intros E(R&C);exact(conj(YuG h x y _ _ _ _ _ E R)
(cellP_data x y ev rec addr _(f_equal(@Yy _)E)C)).
Qed.
Lemma watch_stack {F} stmt(h s t:state 64 F)ev rec fuel r bs tx msg fence first addr:Yeh(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec addr ->evaluate(stmt,s)=(r,t) ->YaX r ->YkD h s bs tx msg fence first ev rec addr ->YkD h t bs tx msg fence first ev rec addr.
Proof.
intros Static M Fr Gap(Cls&_)Run Flow(R&Cell).
exact(conj(YgNp stmt h s t ev rec fuel r _ _ _ _ _ Static M Fr(proj1(proj1 Cell))Run Flow R)
(Y1Y stmt s t ev rec fuel r addr _ Static M Fr Gap Cls Cell Run Flow)).
Qed.
Lemma YgNr {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yh ->reached QG.entry_call start site x ->mapped x ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y8 x ->QJ.entry_call x(strlit "extend_memory")args Yda ls rt ->evaluate(Yda,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Yex ev rec addr ->YkD o x bs tx msg fence first ev rec addr ->YkD o t bs tx msg fence first ev rec addr.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yda u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yr0 start u Cs Hit)as(amount&Arg&Small).
destruct(Ypu u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros(_&_&Rx&N32&N40) (R&_&Bank&Cell).
split.
- refine(Yqf o x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(Ytw x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yo;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|exact(eq_trans(Hz addr Rx N32 N40)Cell)]].
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 ->Yj t ev i=Yj x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
intros p c P C;rewrite B in P,C by auto;exact(Bank p c P C).
Qed.
End QCV.
Module QNO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbMY Qei Q0x Qjp QOZ QDN Qe0 Qr8 Qap QaD Qbn QQ QeF Qce Qac QN.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yh guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Inductive refund_path:S->S->Prop:=
|refund_memory:forall x y,Yln x y ->refund_path x y|refund_stack:forall stmt x y ev rec fuel r,Yeh(effect_function YcH fuel)stmt=true ->mapped x ->YH ev ->Ya5 x ev rec ->evaluate(stmt,x)=(r,y) ->YaX r ->refund_path x y|refund_scratch:forall stmt x y r,evaluate(stmt,x)=(r,y) ->
(forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->refund_path x y|refund_trans:forall x y z,refund_path x y ->refund_path y z ->refund_path x z.
Lemma YBX(s t:S):Yl t=Yl s ->refund_path s t.
Proof.
intros E;apply refund_memory;split;[exact(f_equal globals E)|split;[exact(f_equal memaddrs E)|split;[exact(f_equal be E)|]]].
intros;rewrite(f_equal memory E:memory t=memory s);reflexivity.
Qed.
Lemma YHc(s t:S)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->refund_path s t ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Before After Path;induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(Yyr x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Op).
- exact(YfgJ stmt x y ev rec fuel r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check M Fr St Run Flow Before After).
- intro R;refine(Yfx9 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After x y stmt r R Run _ _ Low);intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
- intro R;exact(J(IH R)).
Qed.
Lemma YHb(s t:S)ws item kb bs pl rows n bo arr tx log builder msg fence first:refund_path s t ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbG t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intro Path;induction Path as[x y(G&D&B&W)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- apply(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first x y);try assumption;intros;now rewrite G.
- exact(Yfx7 ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel r Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YxV ws item kb bs pl rows n bo arr tx log builder msg fence first x y _(Keys(strlit "ws")ltac:(discriminate))D B Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
- intro R;exact(J(IH R)).
Qed.
End Transport.
End QNO.
Module QSP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QhN QbW4 QCV QOZ QNO QY QT Qd2 QZ Qap QaL QaG QbU Qbn QpP QQ QN QmH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition Ypa {F}(x z:state 64 F)ev:=Yln x z/\ (forall i,i=168 \/i=176 ->Yj z ev i=Yj x ev i) /\ Ypo x z ev.
Section Setup.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Lemma YgNs(s t:state 64 F):globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall x,(w2n x<w2n ev \/w2n ev+280<=w2n x \/exists j,List.In j[8;16;24;32;40;88;136;168;176;232] /\x=(ev+n2w j)%w) ->memory t x=memory s x) ->memory t a=memory s a ->Watch s ->Watch t/\Ypa s t ev.
Proof.
intros G D B K Word(Reg&Stack&Bank&Old).
assert(L:Yln s t).
{ refine(conj G(conj D(conj B _)));intros x Low;apply K;left;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia. }
split.
2:{ split;[exact L|split].
- intros i I;apply K;right;right;exists i;split;[cbn;intuition congruence|reflexivity].
- intros addr Hi;apply K;right;now left. }
split;[exact(YVx o s t _ _ _ _ _ L Reg)|split].
- exact(proj1(Yfyy s t s ev rec Fr Gap G ltac:(intros q[A|[A|(j&In& ->)]];apply K;[now left|right;now left|right;right;exists j;split;[cbn in In|-*;tauto|reflexivity]]) (conj Stack(fun _ _=>eq_refl)))).
- split;[|exact(eq_trans Word Old)].
intros b c L8 L232;unfold Yj in L8,L232.
rewrite K in L8 by(right;right;exists 8;cbn;auto).
rewrite K in L232 by(right;right;exists 232;split;[cbn;tauto|reflexivity]).
exact(Bank b c L8 L232).
Qed.
Lemma setup_store(x z:state 64 F)dst val r:Yvv[72;184]dst val=true ->Watch x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->Watch z/\Ypa x z ev.
Proof.
intros Sq Ix Run Flow.
pose proof(proj1(proj1(proj1(proj2 Ix))))as Ev.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgNs x z(proj2(Ybl _ _ _ _ Run))D B _ _ Ix).
2:{ apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));apply(proj1 Hand);cbn in In|-*;tauto. }
intros addr Aw;apply(proj2(proj2(YbK _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.
Lemma YgNt(x z:state 64 F)v:mapped x ->Watch x ->evaluate(Yi guestFn_to_address_masked,x)=(Some(panSem.Return v),z) ->Watch z/\Ypa x z ev.
Proof.
intros M Ix Run.
pose proof(proj1(proj1(proj1(proj2 Ix))))as Ev.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YwL x z ev v(proj1 M)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(G&Mem).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgNs x z G D B _ _ Ix).
- intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- apply Mem;left;exact(proj2(proj1(proj2 Clear))).
Qed.
End Setup.
End QSP.
Module QbW5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmH QbW2 QRi QSP QY QZ Qap Qm5 Qbk Qac QN.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition Ylw(s t:S)ev msg:Prop:=Yj t msg 32=Yj s msg 32/\Ypo s t ev.
Lemma Yql(s x t:S)ev msg:Ylw s x ev msg ->Ylw x t ev msg ->Ylw s t ev msg.
Proof.
intros(A&B)(C&D);split;[exact(eq_trans C A)|].
intros a High;exact(eq_trans(D a High)(B a High)).
Qed.
Lemma YQj(x t:S)ev bs pl rows n bo arr tx log buf msg fence first:Yj4 bs pl rows n bo arr tx log buf msg fence first x ->Ypa x t ev ->Ylw x t ev msg.
Proof.
intros Tables((_&_&_&Low) &_&Upper);split;[|exact Upper].
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&_&_&Hi&_&_&_&Msg&Fit&_).
unfold Yj;apply Low;refine(N.le_trans _ _ _ _ Hi).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Definition Yyi(s:S)ev msg bs:Prop:=exists pm addr,Yj s ev 112=panSem.Word pm/\Yj s pm 32=panSem.Word addr/\
YcL bs addr/\
(pm=msg \/w2n ev+280<=w2n(pm+n2w 32)%w).
Lemma YgNu(s h pre:S)ev bs pl rows n bo arr tx log buf msg fence first:YH ev ->Yl h=Yl s ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->Yyi s ev msg bs ->Ylw s pre ev msg ->current_key h pre ev bs.
Proof.
intros(Lo&Hi&_)E Tables(pm&addr&Ptr&Field&Key&Loc)(Low&High).
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:Yj pre pm 32=Yj s pm 32).
{ destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold Yj in*;rewrite(f_equal memory E:memory h=memory s),Cell.
refine(conj Ptr(conj _(conj Field(conj Field Key)))).
destruct Loc as[->|Top].
- pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&_&_&Hp&_&_&_&Msg&Fit&_).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Slot,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply YdFG;lia|right;lia].
Qed.
End QbW5.
Module QbW6.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qap QY Qa6 Qan Qce Qfq Qa8.
Open Scope N_scope.
Definition YgNv {F}(s:state 64 F)(bs:word 64):=exists ev rec current target pl rows n bo arr tx log builder fence tab,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\
w2n current+40<=scratchStart/\Yj s ev 112=Word current/\Yj s current 32=Word target/\
88<=w2n target/\w2n target+20<=w2n bs/\Yak bs tx/\w2n YG<=w2n bs/\
(Ya5 s ev rec/\ Yet s bs pl rows n bo arr tx log builder current fence tab) /\Ybj s ev 16=0.
End QbW6.
Module QbW7.
Import QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qaq Qacq Qbo Qbh QeQ.
Lemma YgNw {F}(s t:state 64 F)hp stop msg other:YdCN s hp msg other ->w2n msg+176<=w2n hp ->table_heap_frame s t hp stop ->YdCN t stop msg other.
Proof.
intros(a&b&Rows&A&B&owns&G&Unique)Room[H E Al Span BG TG Dom Byte Keep].
assert(Same:forall r base len addr,List.In r(other++[a;b]) ->YZ r base len ->YB base len addr ->memory t addr=memory s addr).
{ intros r base len addr I Seg[Lo End].
destruct(proj1(proj1 G r I))as(Base&Width&Wide&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Limit);apply Keep;lia. }
assert(L:forall r,List.In r(other++[a;b]) ->YCU s r ->YCU t r).
{ intros r I Link;apply(proj2(Yeq s t hp r(conj(proj1(proj1 G r I))Link)Dom Byte(fun base len addr=>Same r base len addr I))). }
exists a,b;split.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[Lo End];apply Keep;lia]|exact Rows].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- split;[apply L;[apply in_or_app;right;cbn;auto|exact A]|split;[apply L;[apply in_or_app;right;cbn;auto|exact B]|]].
exists owns;split;[exact(YkI s t hp stop _ _ G(proj1 Span)Dom Byte Same)|exact Unique].
Qed.
End QbW7.
Module QbW8.
Import QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6 QaiH QahH QaiI Qdw QiH Qb3a Qb3f Qb3Y Qb3W Qfq QajJ QaI Qby Qcx Qb3g.
Theorem YgNx input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yj wrapper msg 24=Word target/\reached(Yi guestFn_process_unchecked_system_transaction)sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 wrapper bs pl rows n bo arr tx log builder/\exists fence first,YcW wrapper bs pl rows n bo arr tx log builder msg fence first/\Yet wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(Yeqr input ctxt s0 k sys fin lower bs pl rows n bo arr ret). Qed.
End QbW8.
Module QbW9.
Import QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6 QaiH QahH QaiI Qdw QiH Qb60 Qacq QaI QcQ Qby QaiJ QbW8 Qfq.
Theorem YgNy input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yj wrapper msg 24=Word target/\reached(Yi guestFn_process_unchecked_system_transaction)sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\clock fin=clock last/\
Ya wrapper(strlit "m")msg/\(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 wrapper bs pl rows n bo arr tx log builder/\exists fence first,YcW wrapper bs pl rows n bo arr tx log builder msg fence first/\Yet wrapper bs pl rows n bo arr tx log builder msg fence first/\exists hp other,Yo wrapper hp/\YdCN wrapper hp msg other.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(YgNx input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(wrapper&last&msg&tx&log&builder&target&Target&Word&To&W&Wrap&Exit&Time&Name&Ord&Gr&fence&first&Tables&Ix).
pose proof(YaO _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YczU input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(a&b&hp&P1&P2&_&_&_&Cold&Storage).
pose proof(proj1 Storage)as Heap.
assert(R:exists other,YdCN wrapper hp msg other).
{ apply(Yexf wrapper bs pl rows n bo arr tx log builder msg fence first hp(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _ Tables)Heap).
- destruct P1 as(_&A);unfold Yj in A;unfold Yaa;rewrite A.
destruct Cold as(keys&nodes&order&half&Layout&Head&Root&Rest);exact Root.
- destruct P2 as(_&A);unfold Yj in A;unfold Yaa;rewrite A.
destruct Storage as(_&_&_&keys&nodes&order&half&Layout&Head&Root&Rest);exact Root. }
destruct R as(other&R);exists wrapper,last,msg,tx,log,builder,target;repeat first[assumption|split|exists fence,first|exists hp,other].
Qed.
End QbW9.
Module QbWA.
Import QaA QCB Qbo Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qa6 QaiH QahH QaiI Qdw QiH Qb3a Qb3f Qb3Y Qfq QajJ QaI Qby Qcx QB1 Qb3W QgB.
Lemma YgNz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Ya1 s bs pl rows n bo arr tx log builder ->YcW s bs pl rows n bo arr tx log builder msg fence first ->Yet s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros G M((_&Cache&Idx) &Order)Frame.
pose proof(YCg s t bs pl rows n bo arr tx log builder msg fence first hp stop M Frame)as Mt.
pose proof(YOU s t bs pl rows n bo arr tx log builder msg fence first hp stop M Frame)as Room.
destruct Frame as[H P Al Span Bg Tg D B Old].
split;[split;[exact(Ycza t bs pl rows n bo arr tx log builder msg fence first Mt)|exact(Yeqd s t bs pl rows n bo arr tx log builder hp stop G H P(proj1 Span)Cache Idx D B(fun a _=>Old a))]|].
assert(Slots:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory s)msg off).
{ intros off Low;unfold Yaa;rewrite Old;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Slots by lia;exact Order.
Qed.
End QbWA.
Module QbWB.
Import QB1 QaA Qbo Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qa6 QaiJ QB1 Qacq QbW7 Qacx QmA QbW9 QbWA Qfq QgB.
Theorem YgO0 input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists en mid frame msg te before returned out tx log builder target,Ya sys(strlit "target")target/\memory en target=memory sys target/\Yj en msg 104=Word target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
reached(Yi guestFn_process_unchecked_system_transaction)sys Ycj en/\
evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\Yg1 en msg te/\
(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 en bs pl rows n bo arr tx log builder/\(exists fence first,YcW en bs pl rows n bo arr tx log builder msg fence first/\Yet en bs pl rows n bo arr tx log builder msg fence first/\exists hp other,Yo en hp/\YdCN en hp msg other/\Yby en msg) /\YfZ en msg bs/\
reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before/\
Ya before(strlit "out")out/\Yl before=Yl returned/\
exists entry,reached(Yi guestFn_process_unchecked_system_transaction)sys Ybf entry/\
reached Ybf entry Ycj en/\evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(YgNy input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(wrapper&last&msg&tx&log&builder&target&Target&OperandEq&To&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm&Ix&heap0&other&Heap0&Access).
pose proof(YaE _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
destruct(YIt start wrapper msg lower M(Yae _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Y8T input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:Yg1 wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd7z input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
destruct Inputs as(actual&Lower&UpperT&Cell24&Cell32&Cell104&Cell136&ZeroTail).
rewrite To in Cell24;injection Cell24 as<-.
assert(Inputs:YfZ wrapper msg bs)by(exists target;auto 8).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YKa _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya1 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd7x entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(Ientry:Yet entry bs pl rows n bo arr tx log builder msg fence first)by(destruct Ix as(Iw&Hw);split;[exact(Yis wrapper entry bs pl rows n bo arr tx log builder msg fence first Iw eq_refl eq_refl eq_refl)|exact Hw]).
pose proof(YgNz entry en bs pl rows n bo arr tx log builder msg fence first h stop G0 Warm Ientry Prefix)as Ien.
assert(WarmE:YcW en bs pl rows n bo arr tx log builder msg fence first)by(exact(YCg entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YfZ en msg bs)by(exact(Y0H entry en msg bs h stop Inputs Prefix(YOU entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaD panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Room:w2n msg+176<=w2n h)by(exact(YOU entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(H0s:Yo entry h)by(destruct Prefix as[H0 _ _ _ _ _ _ _ _];exact H0).
assert(Gentry:YdCN entry h msg other).
{ unfold Yo in Heap0,H0s;change(FLOOKUP(globals wrapper)(strlit "heap_ptr")=Some(ValWord h))in H0s;rewrite H0s in Heap0;injection Heap0 as<-.
exact(YdCq wrapper entry _ _ _ eq_refl Access). }
pose proof(YgNw entry en h stop msg other Gentry Room Prefix)as AccessEn.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap&o&f&Heap&_&_&BFit&TFit&_);unfold Yo in H0,Heap;rewrite H0 in Heap;injection Heap as<-.
pose proof(Yexg input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as Order0.
assert(OrderEn:Yby en msg)by(apply(Yrv entry en msg ltac:(pose proof(w2n_lt h);lia));[intros addr[Lw Hw];apply Keep;lia|exact Order0]).
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:Yj en msg 104=Word target).
{ unfold Yj;rewrite Keep;[exact Cell104|rewrite Yq;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(Yn _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;split;[exact WarmE|split;[exact Ien|];exists stop,other;exact(conj H1(conj AccessEn OrderEn))]|split;[exact ArgsEn|split;[exact I|split;[apply YaS|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End QbWB.
Module QbWC.
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Qa6 Qky QaiK Qacq QbW7 QDE Qb9f QhF Qby QgQ QmA Qb5 QbWB QbWA Qfq.
Theorem YgO1 input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(Yi guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YFH sys bs pl rows n bo arr ->Ysf sys bs ->YaJ(w2n(YE bs)+64)(globals sys) ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists after last frame msg te before returned out tx log builder target,Ya sys(strlit "target")target/\memory after target=memory sys target/\Yj after msg 104=panSem.Word target/\
reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Yl6 after frame/\
Yj after frame 112=panSem.Word msg/\Yg1 after msg te/\(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 after bs pl rows n bo arr tx log builder/\(exists fence first,YcW after bs pl rows n bo arr tx log builder msg fence first/\Yet after bs pl rows n bo arr tx log builder msg fence first/\exists hp other,Yo after hp/\YdCN after hp msg other/\Ybg after frame msg/\(exists a b,YeV after hp frame a b/\w2n bs<=w2n(Yx a) /\w2n bs<=w2n(Yx b)) /\YQa after frame 168 264/\YQa after frame 176 272) /\(YfZ after msg bs/\Ydf after frame msg) /\
reached(Yi guestFn_process_unchecked_system_transaction)sys Yfb before/\Ya before(strlit "out")out/\Yl before=Yl returned.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(YgO0 input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)as(en&mid&frame&msg&te&before&returned&out&tx&log&builder&target&Target&Operand&Code&Low&High&Site&Body&Name&Empty&Order&G& (fence&first&Warm&Ix&h0&other&H0&Access&OrderEn) &Inputs&I&Out&Frame&_).
assert(Un:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(YaO _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(YdEu input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn(Yn _ _ _ _ _ _ At Site)Name Empty G Body ltac:(lia))as(after&last&Tail&Exec&Ch&Layout&Packet&Link&Env&Active&h&Prefix&Handle).
pose proof(YgNz en after bs pl rows n bo arr tx log builder msg fence first h h G Warm Ix Prefix)as Ia.
pose proof(YCg en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as WarmA.
pose proof(Y0H en after msg bs h h Inputs Prefix(YOU en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix))as ArgsA.
assert(Room:w2n msg+176<=w2n h)by(exact(YOU en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
assert(Eh:h0=h)by(destruct Prefix as[H _ _ _ _ _ _ _ _];unfold Yo in H,H0;rewrite H in H0;injection H0 as E;exact(eq_sym E)).
subst h0;pose proof(YgNw en after h h msg other Access Room Prefix)as Aafter.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
pose proof G as(heap&o&f&Heap&_&_&BsFit&TxFit&_);unfold Yo in Hp,Heap;rewrite Hp in Heap;injection Heap as<-.
destruct(Handle fence first Warm)as(WarmHandle&Storage&SavedA&SavedB).
assert(Account:Yaa(memory after)frame 168=Yaa(memory after)msg 152).
{ destruct WarmHandle as(tab&Ev&ChA&MsA);unfold Yj in ChA,MsA;unfold Yaa;rewrite ChA,MsA;reflexivity. }
pose proof(Yf8C after h msg frame other Aafter(proj1 Layout)(proj2 Span)Account Storage)as(acc&stor&RowsPair).
assert(OrdA:Yby after msg)by(apply(Yrv en after msg ltac:(pose proof(w2n_lt h);lia));[intros addr[Lw Hw];apply Keep;lia|exact OrderEn]).
assert(Both:exists a b,YeV after h frame a b/\w2n bs<=w2n(Yx a) /\w2n bs<=w2n(Yx b)).
{ exists acc,stor;split;[exact RowsPair|];pose proof RowsPair as(Pa&Pb&_);rewrite Pa,Pb,Account,Storage;destruct WarmA as(_&_&_&_&_&_&_&BF&TF&MF&_);unfold Yby in OrdA;lia. }
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));exact Operand|split;[unfold Yj;rewrite Keep;[exact Code|rewrite Yq;pose proof(w2n_lt h);lia]|]]];exact(conj(Yn _ _ _ _ _ _ Site Tail)(conj Exec(conj Ch(conj Layout(conj Packet(conj Link(conj Env(conj Order(conj Active(conj(ex_intro _ fence(ex_intro _ first(conj WarmA(conj Ia(ex_intro _ h(ex_intro _ other(conj Hp1(conj Aafter(conj(conj Account Storage)(conj Both(conj SavedA SavedB)))))))))))(conj(conj ArgsA WarmHandle)(conj I(conj Out Frame))))))))))))).
Qed.
End QbWC.
Module QbWD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgQ Qb1 QaA Qdw Qb2 QB1 QhF Qb5 QY QT Qky QU Qdp Q8u Qcq Q4v Qff Qan QaM QbWC Qb7 Qacq QaK Qa6 Qe2 Qmi Qfq Qai Qbs Qaf QJ Qac QaS Qakf Qe9 Qaa QN Qas QG Qf9 Qaz QbN QdL Qae Qlg QVO QeR QjM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Import QfA Qfx.
Theorem YgO2 input ctxt s0 k b first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b(Yi guestFn_process_unchecked_system_transaction)first ->Yl first=Yl b ->lower<=clock first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs/\YFw first bo arr(n2w 0) /\forall fin ret,evaluate(Yi guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->exists after last frame msg te before returned out tx log builder target,Yj after frame 64=panSem.Word(n2w 30000000) /\(exists rc fee,(fee=0 \/fee=100 \/fee=3000) /\forall post,reached(Yi guestFn_process_unchecked_system_transaction)first prepared post ->YpN post frame rc/\spendable post frame+fee=30000000) /\Ya first(strlit "target")target/\Yj after msg 104=panSem.Word target/\
(forall q probe,reached QG.entry_call start q probe ->memory probe target=memory after target ->YQ0 probe target) /\
reached(Yi guestFn_process_unchecked_system_transaction)first Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Yl6 after frame/\
Yj after frame 112=panSem.Word msg/\Yg1 after msg te/\(Yak bs tx/\w2n YG<=w2n bs) /\Ya1 after bs pl rows n bo arr tx log builder/\(exists fence first_tab,YcW after bs pl rows n bo arr tx log builder msg fence first_tab/\Yet after bs pl rows n bo arr tx log builder msg fence first_tab/\exists hp other,Yo after hp/\YdCN after hp msg other/\Ybg after frame msg/\(exists a b,YeV after hp frame a b/\w2n bs<=w2n(Yx a) /\w2n bs<=w2n(Yx b)) /\YQa after frame 168 264/\YQa after frame 176 272) /\(YfZ after msg bs/\Ydf after frame msg) /\
reached(Yi guestFn_process_unchecked_system_transaction)first Yfb before/\Ya before(strlit "out")out/\Yl before=Yl returned.
Proof.
intros D start At First Frame Cut U P.
pose proof(Yn _ _ _ _ _ _ At First)as Root.
destruct(YczG input ctxt s0 k first lower D Root Cut U P)as(b0&f0&hdr&bo&arr&pl&rows&n&bs&At0&_&Frame0&_&J0&Input&KeyEnd&Head&I0&B0).
assert(b0=b)by exact(YfH start b0 b(evaluate_decls_functions _ guestAst s0 D)At0 At);subst b0.
assert(F:Yl first=Yl f0)by congruence.
assert(Journal:YFw first bo arr(n2w 0)).
{ change(YFw(Yl first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:Ysf first bs).
{ change(Ysf(Yl first)bs);rewrite F;exact I0. }
assert(Builder:YTN first(w2n arr+128)).
{ change(YTN(Yl first)(w2n arr+128));rewrite F;exact B0. }
pose proof(YmG input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(YczP b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
assert(HeapFloor:YaJ(w2n(YE bs)+64)(globals first)).
{ destruct Journal as(hp&key&log&b0&tab&_&_&_&_&_&_&_&Gap& (_&_& (h&Ptr&Fit) &_) &_);exists h;split;[exact Ptr|lia]. }
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret Run Time.
pose proof Input as(_&Bs&Lo&Fit&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&_&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
destruct(YgO1 input ctxt s0 k first fin lower bs pl rows n bo arr ret D(Yn _ _ _ _ _ _ At First)U P ltac:(lia)Run ltac:(lia)B Group Initial HeapFloor Floor KeyLo)as(after&last&frame&msg&te&before&returned&out&tx&log&builder&target&Target&Word&Code&Rest).
pose proof Rest as(Child&Exec&_&Layout&_).
assert(Prep:reached(Yi guestFn_process_unchecked_system_transaction)first preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(YdhI input ctxt s0 k first fin lower bs pl rows n bo arr ret D(Yn _ _ _ _ _ _ At First)U P ltac:(lia)Run ltac:(lia)B Group Floor KeyLo)as(a&z&c&m&rc&g&A&E&_&RootAt&_&Paid&_&_&_&finish&fee&value&_&Fee&_&_&_&_&All&_).
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(a=after)by(exact(YNi first a after(YP _ _ Cs _ _(Yn _ _ _ _ _ _ At First))A Prep));subst a.
rewrite Exec in E;injection E as<- _.
exists after,last,frame,msg,te,before,returned,out,tx,log,builder,target;split;[exact Paid|];split;[exists rc,fee;exact(conj Fee All)|];split;[exact Target|];split;[exact Code|split;[|exact Rest]].
intros q probe Reach Eq;apply(YdbD input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P q probe Reach);now rewrite Eq,Word.
Qed.
End QbWD.
Module QbWE.
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF QKN Qjz QhF Qb5 QFY Quw Qby QBc Qcc QacB QWJ Qc9 QacI Qcx.
Import QaiR QaiS QdZ QVN Qc7 Qag ProtectedGlobal.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qjz Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF Qace.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaiU.
Import QaiR QaiS QdZ QVN Qc7 Qag ProtectedGlobal.
Import QaiV.
End QbWE.
Module QbWF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Yl6 s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Yl6 t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbK _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yj in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QadO QacD Qc0 Qad Qae Qab QK5 Qa2 Qd2.
Lemma heap_away_child child a:YH child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L&Bound&_)Low i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma YgO3 {F}(s t:state 64 F)child a:mapped s ->YH child ->YF s child ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->evaluate(YdE7,s)=(None,t) ->locals t=locals s/\YF t child/\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&_&L&Body&_& ->).
assert(D:FLOOKUP Yh(strlit "refill_frame_state_gas")=Some([],(Yi guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in*.
destruct(YCC en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YCC en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(Yi guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(YF mid child);unfold YF;rewrite(YbI _ _(Ybx _ 0)_ Check en mid _(proj1 M)Body);exact Ev|].
apply(Yay9 en mid child left spill v Ev L0 S Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YgO4 {F}(s t:state 64 F)child err a:mapped s ->YH child ->YF s child ->Ya s(strlit "perr")err ->(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->evaluate(YdE8,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&A&L&Body&_& ->).
assert(D:FLOOKUP Yh(strlit "frame_halt")=Some([(strlit "err",One)],(Yi guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YCC en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YCC en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(YayA en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply Low;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YgO5 {F}(s t:state 64 F)child msg bank err rv a:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->
(forall i,i<=200 ->i<>168 ->i<>176 ->a<>(child+n2w i)%w) ->a<>(msg+n2w 48)%w ->evaluate(YxH,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(Yfs(strlit "ev")200)(Const(n2w 0)))(Seq YdE7(Seq YdE8 YdEB))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaD a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybl _ _ _ _ First)as(Lu&Gu),(Ybl _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbK _ _ _ _ _ _(Ybe s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&_&Wu).
destruct(YbK _ _ _ _ _ _(YdC u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YQ _ _ _ _ First M)as Mu;pose proof(YQ _ _ _ _ Second Mu)as My.
destruct(YgO3 y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YgO4 z last child err a(YQ _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(YbkF YdEB last a(proj1(YQ _ _ _ _ Halt(YQ _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdEB eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply Low;lia].
Qed.
End QbWF.
Module QbWG.
Import QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga QTi Qap Qby Qgl Quw Qad3 Q6X Qa6 QgJ Qbb QaI Qaq Qad4 QhF Qcp QeQ Qb5 Qbh Qa3 QwR.
Lemma YgO6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child floor a b hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YeV s floor child a b ->Ybg s child msg ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->(forall off,List.In off[48] ->addr<>(msg+n2w off)%w) ->memory t addr=memory s addr) ->
(forall off,off=168 \/off=176 ->Yj t child off=Yj s child off) ->YeV t hp child a b/\Ybg t child msg.
Proof.
intros G Hp R L Dom Byte Keep Slots.
destruct(YEA s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(h&H&Al&Lim&R').
assert(h=hp)by(unfold Yo in H,Hp;rewrite H in Hp;now injection Hp);subst h.
destruct(YdD4 s bs pl rows n bo arr tx log builder msg fence first child floor a b G R(proj1 L)(proj2 L))as(A&B).
pose proof G as(h&_&_&_&Ptr&_&_&_&_&Fence&Top&First&_).
assert(h=hp)by(change(Yo s h)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;now injection Ptr);subst h.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Reg:owns fence(w2n first-w2n fence))by(right;auto).
assert(Off:forall i,i<=168 ->w2n(msg+n2w i)%w=w2n msg+i)by(intros;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Range:forall i,List.In i[48] ->i<=168)by(intros i[<-|[]];lia).
assert(P:forall r,YaP s hp r ->Yaw owns r ->YaP t hp r).
{ intros r Row Sep;apply(Yeq s t hp r Row Dom Byte);intros base len addr Seg(Start&End).
pose proof Row as((Base&Width&Wide&Rep) &_).
pose proof(Ycw s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
apply Keep;[lia|];intros i In Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by exact(Range i In);specialize(Sep fence(w2n first-w2n fence)base len Reg Seg);unfold YV in Sep;pose proof(Range i In);lia. }
assert(C:forall i,i=168 \/i=176 ->Yaa(memory t)child i=Yaa(memory s)child i)by(intros i I;unfold Yaa;f_equal;exact(Slots i I)).
assert(M:forall i,i=152 \/i=160 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;f_equal;apply Keep;[rewrite Off by lia;lia|intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by(pose proof(Range j J);lia);destruct J as[<-|[]];lia]. }
destruct R' as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
split;[unfold YeV;rewrite !C by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra A)(conj(P b Rb B)(conj Apart(conj Ca Cb))))))))|].
unfold Ybg in*;rewrite !C,!M by auto;exact L.
Qed.
End QbWG.
Module QbWH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Yl6 s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Yl6 t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbK _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yj in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QadO QacD Qc0 Qad Qae Qab QK5 Qa2 Qd2 QavS Qac Qdj QadM QadN QadP QBZ Qai QjL QAI.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)YxH)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Q5P QaA QbF QacE QbWF QbWG QhF Qb5 Quw QaI Qav.
Theorem YgO7 {F}(s t:state 64 F)child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->owns fence(w2n first-w2n fence) ->YaT s bs tx msg fence first owns ->evaluate(YxH,s)=(Some(panSem.Return rv),t) ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YeV s floor child a b ->Ybg s child msg ->exists hp,YeV t hp child a b/\Ybg t child msg.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run Rt R L.
pose proof G as(hp&_&_&_&H&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YgO6 s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt H R L Dom Byte).
- intros addr Bound Away;exact(YeGu s t child msg bank err rv addr M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48(or_introl eq_refl))Run).
- intros j J;unfold Yj;apply(YgO5 s t child msg bank err rv _ M Fr Ev Msg Bank Err);try exact Run.
+intros off Small X Y Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(w2n hp<=scratchStart)in Hi;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);pose proof(proj1 Fr);lia.
Qed.
Theorem YgO8 {F}(start h t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->owns fence(w2n first-w2n fence) ->YaT h bs tx msg fence first owns ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->(forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l) ->YeV h floor child a b ->Ybg h child msg ->exists hp,YeV t hp child a b/\Ybg t child msg.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run Cover R L.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdE6 start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdE5 h t _ Run)as(err&Err).
destruct(YdE4 h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaD journal_call YxH h t _ eq_refl End)as(u&Call&Rest).
destruct(YdEE h u(proj1 Mh)Snap Call)as(Frame&Names).
assert(Gu:YaT u bs tx msg fence first owns)by(change(YaT(Yl u)bs tx msg fence first owns);now rewrite Frame).
apply(YgO7 u t child bs tx msg fence first owns bank err rv pl rows n bo arr log builder floor a b(YQ _ _ _ _ Call Mh)Fr);try assumption.
- change(YF(Yl u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
- apply Ycza;exact(YAY u bs tx msg fence first owns _ Cover Gu).
- exact(Yiv h u _ _ _ _ Frame R).
- exact(Ynw h u _ _(f_equal(@memory _ _)Frame)L).
Qed.
End QbWH.
Module QbWI.
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF QKN Qjz QhF Qb5 QFY Quw Qby QBc Qcc QacB QWJ Qc9 QacI Qcx.
Import QaiR QaiS QdZ QVN Qc7 Qag ProtectedGlobal.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qjz Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF Qace.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaiU.
Import QaiR QaiS QdZ QVN Qc7 Qag ProtectedGlobal.
Import QaiV Qak5 Qak6 Qyh Qfq Qayj Qd3 QbK.
End QbWI.
Module QbWJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ QY Qi7 QdL QaF QadM Qam Qak QaL QaG QaP QaB Qay Qrn QJ Qaf Qfw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Yl6 s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Yl6 t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbK _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yj in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import QadO QacD Qc0 Qad Qae Qab QK5 Qa2 Qd2 QavS Qac Qdj QadM QadN QadP QBZ Qai QjL QAI.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)YxH)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qah QakL Qfq Qyh QaA QaI Qajw QavT QgB QajJ Qby.
Theorem YgO9 {F}(s t:state 64 F)child bs pl rows n bo arr tx log builder msg fence first bank err rv:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->Yet s bs pl rows n bo arr tx log builder msg fence first ->YcW s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YxH,s)=(Some(panSem.Return rv),t) ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ev Msg Bank Err((Rt&Code&Idx) &Ord)G Run;pose proof G as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbI k _(Ybx k 4)YxH Checks s t _(proj1 M)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YeGv s t child bs tx msg fence first _ bank err rv M Fr Ev Msg Bank Err(or_intror(conj eq_refl eq_refl))G Run)as Gt.
assert(Pt:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a L Away;exact(YeGu s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia)Away Run)).
split;[split;[exact(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _ Gt)|eapply(YdgD s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros a Fit Away;apply Keep;[exact Fit|apply Away;lia]]]|].
pose proof G as(h&_&_&_&Ptr&_&_&_&_&_&Top&End&_);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Slots:forall j,j=152 \/j=160 ->Yaa(memory t)msg j=Yaa(memory s)msg j).
{ intros j J;unfold Yaa;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia|intros E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite(Slots 152(or_introl eq_refl)),(Slots 160(or_intror eq_refl));exact Ord.
Qed.
Theorem YgOA {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log builder msg fence first rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yj6 h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YAf h ->Yet h bs pl rows n bo arr tx log builder msg fence first ->YcW h bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yj6,h)=(Some(panSem.Return rv),t) ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M B U P At Time Fr Ev Msg Snap Ix G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdE6 start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdE5 h t _ Run)as(err&Err).
destruct(YdE4 h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaD journal_call YxH h t _ eq_refl End)as(u&Call&Rest).
destruct(YdEE h u(proj1 Mh)Snap Call)as(Frame&Names).
assert(Gu:YcW u bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl u)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
pose proof(lookup_handles_data h u bs pl rows n bo arr tx log builder msg fence first Ix(f_equal(@Yy _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Iu.
apply(YgO9 u t child bs pl rows n bo arr tx log builder msg fence first bank err rv(YQ _ _ _ _ Call Mh)Fr);try assumption.
- change(YF(Yl u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
Qed.
End QbWJ.
Module QbWK.
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF QKN Qjz QhF Qb5 QFY Quw Qby QBc Qcc QacB QWJ Qc9 QacI Qcx.
Import QaiR QaiS QdZ QVN Qc7 Qag ProtectedGlobal.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qjz Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 Qab QaF Qace.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaiU.
Import QaiR QaiS QdZ QVN Qc7 Qag ProtectedGlobal.
Import QaiV Qak5 Qak6 Qyh Qfq Qak7 QakA QakC QakH Qa8.
Theorem YgOB input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand hp0 account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->YfZ s msg bs ->Yet s bs pl rows n bo arr tx log builder msg fence first ->YcW s bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Ydf s child msg ->YeV s hp0 child account storage ->Ybg s child msg ->w2n bs<=w2n(Yx account) ->w2n bs<=w2n(Yx storage) ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->Ya sys(strlit "target")operand ->Yj s msg 104=Word operand ->Ygu s child ->exists raised finish hp acc,(raised=true ->Ybj s child 64<3000) /\Yet finish bs pl rows n bo arr tx log builder msg fence first/\YeV finish hp child acc storage/\Ybg finish child msg/\YcW finish bs pl rows n bo arr tx log builder msg fence first/\YBS raised s finish t(ValWord child) /\FLOOKUP(globals finish)journal_key=FLOOKUP(globals s)journal_key/\YF finish child/\memaddrs finish=memaddrs s/\be finish=be s/\(raised=false ->(Ygu finish child/\Yj finish child 16=Yj s child 16/\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\Yj finish rec 16=Yj s rec 16)) /\Yj finish msg 32=Yj s msg 32/\dispatch_startup_fields s finish child msg/\(Yj finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run BoundTarget Operand Stack.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(Yd9Z s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit)].
{ exists false,s,hp0,account;split;[discriminate|];split;[exact Ix|];split;[exact Rows|split;[exact Links|]];split;[exact Group|split;[exact Skip|split;[reflexivity|split;[exact(proj1(proj2 Layout))|split;[reflexivity|split;[reflexivity|]]]]]].
intros _;split;[exact(conj Stack(conj eq_refl(fun _ C _ _=>conj C eq_refl)))|split;[reflexivity|split;[|right;reflexivity]]];destruct Inputs as(ptr&_&_&To&_&Code&Flag&_);exact(conj Link(conj Flag(or_intror(eq_trans Code(eq_sym To))))). }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yg1 depth msg te)by(unfold Yg1,Yj in*;now rewrite Mem).
assert(Args:YfZ depth msg bs)by(unfold YfZ,Yj in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(Yn _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YCg s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Rec);[lia|reflexivity]).
destruct(YPE raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YfZ dispatch msg bs)by(change(YfZ(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcW dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydf dispatch child msg).
{ change(Ydf(Yl dispatch)child msg);rewrite Frame;change(Ydf depth child msg);unfold Ydf,Yj in*;now rewrite Mem,Gl. }
assert(Cells:YdT child)by(apply YkQ;rewrite<-(proj2 Me);apply(Ycg dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YD QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YC QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaO _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->Yge dispatch(child+n2w f)%w).
{ intros f Choice;apply(Yug start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At))as From.
assert(Rd:YeV depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qbg.reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Prep Visit))Rows)).
pose proof(Ynw s depth _ _ Mem Links)as Ld.
pose proof(lookup_handles_data s depth bs pl rows n bo arr tx log builder msg fence first Ix Eq ltac:(now rewrite(proj2 Md),(proj2 M))(Qbg.reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Prep Visit)))as Id.
pose proof(lookup_handles_data depth dispatch bs pl rows n bo arr tx log builder msg fence first Id(f_equal(@Yy _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Ie.
destruct(Ydfb input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ie Ge Order Floor Ord hp0 account storage(Yiv depth dispatch _ _ _ _ Frame Rd)(Ynw depth dispatch _ _(f_equal(@memory _ _)Frame)Ld)LA LB Eval)as(gate&z&hp1&Gate&Body&Same&G&Ig&Pair&WarmLinks).
assert(Edispatch:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(Egate:FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child))by(rewrite(proj2(Yal _ _(proj1 active_writer_table)_ dispatch _ _(proj1 Me)dispatch_keeps_ev Gate));exact Edispatch).
pose proof(Yn _ _ _ _ _ _ Child From)as Active.
destruct(Ydfa input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first hp1 account storage D Sys Active Gate U P Time Edispatch Cells(proj2 LinkE)Egate Rec G Ig Order Floor Pair WarmLinks LA LB Ord Body)as(Iz&top&acc&Rz&Lz).
assert(HandleG:Ydf gate child msg).
{ exists(Yaa(memory gate)child 168);split;[exact Egate|split;[apply Ybp|rewrite(proj1 WarmLinks);apply Ybp]]. }
pose proof(Yd8x input ctxt s0 k sys dispatch gate z raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Active Gate U P Time Edispatch Cells Rec(proj2 LinkE)G Order Floor(fun _=>HandleG)Body)as Gz.
assert(Fz:Yl finish=Yl z)by(now rewrite End,Same).
assert(J:FLOOKUP(globals finish)journal_key=FLOOKUP(globals depth)journal_key).
{ apply(Yd9a depth finish child msg te _ Md Ev Rec Cells K Sized Te Zero PrepRun);destruct raised;reflexivity. }
pose proof(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun)as GEv.
assert(Fields:raised=false ->(Ygu finish child/\Yj finish child 16=Yj s child 16/\(forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals finish)(strlit "cur_cont")=Some(ValWord rec) /\Yj finish rec 16=Yj s rec 16)) /\Yj finish msg 32=Yj s msg 32/\dispatch_startup_fields s finish child msg/\(Yj finish msg 168=Word(n2w 1) \/memory finish operand=memory s operand)).
{ intros ->;split.
2:{ assert(O:Yge dispatch(child+n2w 112)%w)by(apply(Yug start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
split.
{ pose proof(Ydfj input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as R32.
change(Yj(Yl finish)msg 32=Yj s msg 32);rewrite End;change(Yj ended msg 32=Yj s msg 32);rewrite R32.
change(Yj(Yl dispatch)msg 32=Yj s msg 32);rewrite Frame;unfold Yj;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem). }
destruct(Yd9t input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk&Transfer&Code).
assert(Oe:Yj dispatch msg 104=Word operand).
{ change(Yj(Yl dispatch)msg 104=Word operand);rewrite Frame;change(Yj depth msg 104=Word operand);unfold Yj;rewrite Mem;exact Operand. }
pose proof(Ydbe input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval BoundTarget Oe)as WordOr.
split.
2:{ change(Yj(Yl finish)msg 168=Word(n2w 1) \/memory(Yl finish)operand=memory s operand);rewrite End;destruct WordOr as[Flag|Held];[now left|right];change(memory ended operand=memory s operand);rewrite Held;change(memory(Yl dispatch)operand=memory s operand);rewrite Frame;change(memory depth operand=memory s operand);now rewrite Mem. }
destruct InputsE as(ptr&_&_&To&_&CodeAddr&Flag&_).
assert(Target:Yj dispatch msg 24=Yj s msg 24)by(change(Yj(Yl dispatch)msg 24=Yj s msg 24);rewrite Frame;change(Yj depth msg 24=Yj s msg 24);unfold Yj;now rewrite Mem).
change(dispatch_startup_fields s(Yl finish)child msg);rewrite End;change(dispatch_startup_fields s ended child msg).
split;[exact Lk|split;[exact(eq_trans Transfer Flag)|destruct Code as[Disabled|NoChange];[now left|right;congruence]]]. }
assert(Words:forall j,List.In j[8;16;232] ->Yj finish child j=Yj s child j).
{ intros j Member;assert(O:Yge dispatch(child+n2w j)%w).
{ apply(Yug start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Ydbb input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))Member O Eval)as Held.
change(Yj(Yl finish)child j=Yj s child j);rewrite End;change(Yj ended child j=Yj s child j);rewrite Held.
change(Yj(Yl dispatch)child j=Yj s child j);rewrite Frame;change(Yj depth child j=Yj s child j);unfold Yj;now rewrite Mem. }
split.
2:{ split;[exact(Words 16 ltac:(cbn;auto))|].
intros rec Cur Low Gap;split.
{ pose proof(YbI _ _(@YmU _ _)_(proj2 depth_frame_keys)depth finish _(proj1 Md)PrepRun)as GC;rewrite GC,Gl;exact Cur. }
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;apply Yq;pose proof(w2n_lt child);lia).
assert(O:Yge dispatch y)by(exact(Ydfc start s depth dispatch lower child rec y M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At Cur ltac:(lia))).
pose proof(Ydfh input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))ltac:(lia)O Eval)as Held.
change(memory(Yl finish)y=memory s y);rewrite End;change(memory ended y=memory s y);rewrite Held.
change(memory(Yl dispatch)y=memory s y);rewrite Frame;exact(f_equal(fun m=>m y)Mem). }
destruct Stack as(base&h&cap&fp&sp&Ptr&Ht&Cap&Size&Limit&Low&Fits&Sp&Fp&Floor0&Ordered&Upper).
assert(O:Yd8(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(Ydbc depth finish rv _(proj1 Md)O PrepRun)as(f&p&FpEnd&Sz&Both).
pose proof(YbI _ _(@YmU _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in FpEnd;injection FpEnd as<-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia]. }
exists raised,finish,top,acc;split.
{ intros Raised;subst raised.
assert(Orders:forall j,List.In j[64;192] ->Yge dispatch(child+n2w j)%w).
{ intros j slot;apply(Yug start s depth dispatch lower child _ M0(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
destruct slot as[<-|[<-|[]]];rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Ydfq input ctxt s0 k sys dispatch ended true val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child From)U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord 168(or_introl eq_refl))Orders Eval)as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
change(Ybj dispatch child 64<3000)in Result;unfold Ybj,Yj;rewrite<-In;exact Result. }
split;[exact(lookup_handles_data z finish bs pl rows n bo arr tx log builder msg fence first Iz(f_equal(@Yy _)Fz)(f_equal(@memaddrs _ _)Fz)(f_equal(@be _ _)Fz))|];split;[exact(Yiv z finish _ _ _ _ Fz Rz)|split;[exact(Ynw z finish _ _(f_equal(@memory _ _)Fz)Lz)|]];split;[change(YcW(Yl finish)bs pl rows n bo arr tx log builder msg fence first);now rewrite Fz|split;[exact Exit|split;[now rewrite J,Gl|split;[unfold YF;now rewrite GEv|]]]].
pose proof(evaluate_invariants _ _ _ _ PrepRun)as(DomF&_&ByteF&_);split;[now rewrite DomF,(proj2 Md),(proj2 M)|split;[rewrite ByteF;exact(Qbg.reached_byte_order _ _ _ _(Yn _ _ _ _ _ _ Prep Visit))|exact Fields]].
Qed.
End QbWK.
Module QbWL.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEu.
Import Qjx Qi0 QaMv Qabw QUh QiV.
Import Qvz QBW QbU Qfe QwF Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD Qui QqB Qaj Qam Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QgP QJm QcZ Qab QNd QhO QQB QaA8 QjO Qax Qbj QaO Qbw Qmy QaA9 Qga Q1p QVq QoM QBc QrE Qt4 QJs QJx QaEr Quf QKd QqG QCM QNJ QNZ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qau QaAa Qkx QwG QqJ Qai QbE Qa5t Qc7 QdA QcD QacK QbY QaP QyM QNF QaM Qb4 QaB Qe8 QaN QSV QAl QPW QaYU QacL Qg2 Qcf Qaa Qae Qbf Qad QAI QaA Qbg Qw3 QbC QaF Qe9 QaL QVF Qap QCb Qe2 QZ Qgp QgE Qo1 Qce Qcx QiW Qkl.
Theorem YgOC input ctxt s0 k lower s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->exists child rec,YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\Ya5 s child rec/\Yj s child 16=panSem.Word(n2w 0).
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
destruct(Yd9G start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycwt start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWU op z ret Run)as Tick;pose proof(Y3I start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Yez input ctxt s0 k QG.entry_call Yfv op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQI op)by(exists fp,sp;auto 7).
destruct(YbQJ op z ret(YP _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(Yez input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YGE op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybp op msg 120)Run)as Len.
pose proof(YG7 op z _ Mo Arena Run Logic.I)as Az.
destruct(YT0 op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybp op msg 120)Len Run Az)as(ch&rec&Ret' &Ac&C&Low&Gap&Stack&Height);rewrite Ret in Ret';injection Ret' as<-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|change(Yj(Yl s)c 16=panSem.Word(n2w 0));now rewrite End].
change(Ya5(Yl s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(Ybh z);unfold Ybh in*;rewrite<-(f_equal(@globals _ _)End:globals s=globals z);exact Es.
Qed.
End QbWL.
Module QbWM.
Import QSV QB1 QaA QdL QaK QbN QA4 Qb7 QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qabs Qcq QeR Qdp Qdw Qb2 Qe9 Qe2 Qrn Qmi.
Import QXv QMr Qjz Qa6 QKN Q9b Qky QaK Qacf Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU QaH Qbl Qf5 Qap QnZ Qd2 QbY QbD Qde Qbo Qag QaF QdZ Qa5.
Lemma YgOD {F}(s t:state 64 F)ev rec err rv:mapped s ->Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YmF,s)=(Some(panSem.Return rv),t) ->Yj t ev 16=Yj s ev 16.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 M);apply(Ycg s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[8;16;232] ->Yd0h t ev rec(ev+n2w i)%w(Yj s ev i)).
{ intros i In;apply(Yd0j s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply Yds in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep 16 ltac:(cbn;auto)))).
Qed.
End QbWM.
Module QbWN.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qap QaG.
Local Opaque guestAst Yh evaluate.
Import QF9 Qeg Q8u ProtectedGlobal Qag Qj4 Qack QU Qab Qad Qae QAI QaA Qak QQ.
Import Parameters.
Import QdZ Qgx QBF QaF Qce QbWM.
Lemma YgOE {F}(s t:state 64 F)ev:Yy t=Yy s ->Yj t ev 16=Yj s ev 16.
Proof. intro E;unfold Yj;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem YgOF {F}(s t:state 64 F)ev rec ret:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya5 s ev rec ->YjR s ev ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yj t ev 16=Yj s ev 16.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev&Cur&Empty&St).
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:Yj before ev 16=Yj s ev 16/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdAF s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Same.
split;[exact(YgOE s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(Yhz handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yy F)Hst)(YdAF s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body))as Same.
destruct(Yh7 s st ev rec Same Live)as(V&R&B&P).
pose proof(YgOD st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(YWw st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_&Cu&_).
split;[rewrite(YgOE u before ev(f_equal(@Yy F)Res)),Height;exact(YgOE s st ev Same)|change(FLOOKUP(globals(Yl before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H&CurB);rewrite(YgOE last t ev End),<-H.
destruct(YJV _ _ _ _ CurB Tail)as(_& [Same|(_&Safe)]);unfold Yj;[now rewrite Same|apply Safe].
intro E;apply(f_equal w2n)in E;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbWN.
Module QbWO.
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QdQ Q6r Q59 QgN Qym Q6L Qwr QQC QK5 QOD QPv QA4 Qb7 Qdm Qdg Qmi QJ6 Qabp Q70 QxS QbN Qo9 QyE Qbr Qe6 Qac2 Q6W Qe9 Qe2 Qrn QNF Q6s QFj Qjz Qdj QMr Qga QdL Qbl QXv QacV Qky Qyp QvW QbY Qi0 Qa6 QD9 QtA Qg2 Qa2 Qab QaF QavT Qbg Qacf Qayk QMs QaiV QdZ Qce QbWE QbWH QhF Qb5 Quw QFY QaI Qas QbWI QbWJ Qyh Qfq QbWK QbWL QbWN QaiL Qa8.
Theorem YgOG input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->YfZ s msg bs ->Yet s bs pl rows n bo arr tx log builder msg fence first ->YcW s bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->Ydf s child msg ->YeV s floor child account storage ->Ybg s child msg ->w2n bs<=w2n(Yx account) ->w2n bs<=w2n(Yx storage) ->Ya s(strlit "msg")msg ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->Ya sys(strlit "target")operand ->Yj s msg 104=Word operand ->
((exists hp acc,Ybj s child 64<3000/\Yet t bs pl rows n bo arr tx log builder msg fence first/\YeV t hp child acc storage/\Ybg t child msg/\YcW t bs pl rows n bo arr tx log builder msg fence first) \/exists post hp acc,Yet post bs pl rows n bo arr tx log builder msg fence first/\YeV post hp child acc storage/\Ybg post child msg/\reached Yay s prepared post/\evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\YF post child/\(Ygu post child/\Yj post child 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) /\Yj post rec 16=Word(n2w 0))) /\Yj post msg 32=Yj s msg 32/\dispatch_startup_fields s post child msg/\(Yj post msg 168=Word(n2w 1) \/memory post operand=memory s operand) /\YcW post bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Msg Run Target Operand.
assert(AtPrep:reached QG.entry_call start preparation s).
{ eapply reached_child;[eapply reached_child;[exact(Yn _ _ _ _ _ _ Sys Child)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(U0:YD QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P0:YC QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
assert(Ts:lower<=clock s)by(pose proof(YaO _ _ _ _ Child);pose proof(evaluate_clock _ _ _ _ Run);rewrite Run in*;cbn[snd]in*;lia).
destruct(YgOC input ctxt s0 k lower s D U0 P0 AtPrep Ts)as(c&rec&_&LowRec&GapRec& (A&CurRec&_&Stack) &Zero).
pose proof(proj1(proj2 Layout))as V;unfold YF in A,V;rewrite V in A;injection A as<-.
destruct(YgOB input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first operand floor account storage D Sys Child U P Time Layout Link Empty Inputs Ix Group Order Floor Handle Rows Links LA LB Run Target Operand Stack)as(raised&finish&hpf&acc&Rejected&Ifin&Rf&Lf&G&Exit&J&Ev&Df&Bf&Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root.
destruct raised.
- left;destruct Exit as(h&last&At&Frame&Handler&End&Names&Snap).
assert(Eh:YF h child)by(change(YF(Yl h)child);now rewrite Frame).
assert(Gh:YcW h bs pl rows n bo arr tx log builder msg fence first)by(change(YcW(Yl h)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(Mh:Ya h(strlit "msg")msg)by(unfold Ya;rewrite Names;exact Msg).
assert(U':YD QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YC QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Child At))as Tc;rewrite Handler in Tc;cbn[snd]in Tc;pose proof(evaluate_clock _ _ _ _ Handler)as Th.
pose proof(YeGw start h last lower child bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first) (ValWord child)M(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J) (or_intror(conj eq_refl eq_refl))Gh Handler)as Final.
destruct(YgO8 start h last lower child bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first) (ValWord child)pl rows n bo arr log builder hpf acc storage M(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J) (or_intror(conj eq_refl eq_refl))Gh Handler(fun _ _ I=>I) (Yiv finish h _ _ _ _ Frame Rf)(Ynw finish h _ _(f_equal(@memory _ _)Frame)Lf))as(hp&Rz&Lz).
pose proof(lookup_handles_data finish h bs pl rows n bo arr tx log builder msg fence first Ifin(f_equal(@Yy _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame))as Ih.
pose proof(YgOA start h last lower child bs pl rows n bo arr tx log builder msg fence first(ValWord child)M(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root At)ltac:(lia) (proj1 Layout)Eh Mh(Snap J)Ih Gh Handler)as Il.
exists hp,acc;split;[exact(Rejected eq_refl)|];split;[exact(lookup_handles_data last t bs pl rows n bo arr tx log builder msg fence first Il(f_equal(@Yy _)End)(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End))|];split;[exact(Yiv last t _ _ _ _ End Rz)|split;[exact(Ynw last t _ _(f_equal(@memory _ _)End)Lz)|]].
change(YcW(Yl t)bs pl rows n bo arr tx log builder msg fence first);now rewrite End.
- right;destruct Exit as(post&At&Eq&Tail);exists post,hpf,acc;split;[eapply(lookup_handles_data finish);[exact Ifin|exact Eq|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At)]|];split;[apply(child_rows_data finish post);[exact(f_equal fst Eq)|rewrite Df,(proj2(path_mapped _ _ _ _ M Root));exact(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At)))|rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Rf]|split;[exact(Ynw finish post _ _(f_equal fst Eq)Lf)|]];split;[exact At|split;[exact Tail|split]].
+unfold YF;rewrite(f_equal snd Eq:globals post=globals finish);exact Ev.
+split.
{ destruct(proj1(Fields eq_refl))as(Ps&Hs&Keep).
split;[exact(YdAW finish post child Eq Ps)|split;[rewrite(YgOE finish post child Eq),Hs;exact Zero|]].
destruct(YdbN input ctxt s0 k s D AtPrep)as(saved&Current&Tag);rewrite CurRec in Current;injection Current as<-.
destruct(Keep rec CurRec LowRec GapRec)as(Cf&Tf);exists rec;unfold Yj in*;rewrite(f_equal fst Eq:memory post=memory finish),(f_equal snd Eq:globals post=globals finish);exact(conj Cf(eq_trans Tf Tag)). }
split;[exact(eq_trans(f_equal(fun m=>m(msg+n2w 32)%w)(f_equal fst Eq)) (proj1(proj2(Fields eq_refl))))|].
destruct(proj2(proj2(Fields eq_refl)))as(F&Choice);split.
*unfold dispatch_startup_fields,Yj in*;rewrite(f_equal fst Eq:memory post=memory finish);exact F.
*split;[unfold Yj in*;rewrite(f_equal fst Eq:memory post=memory finish);exact Choice|].
apply(Yd5Q finish post bs pl rows n bo arr tx log builder msg fence first _(fun _ _ H=>H)G Eq).
-- rewrite Df,(proj2(path_mapped _ _ _ _ M Root)),(proj2(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At)));reflexivity.
-- rewrite Bf;exact(Qbg.reached_byte_order _ _ _ _ At).
Qed.
End QbWO.
Module QbWP.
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
Import Qb4 Qfe QbX Qak QY QN QT.
Open Scope N_scope.
Import QgE.
Local Opaque evaluate Yh.
Lemma YgOH(dst:word 64) (w:word_lab 64)dm m m':mem_stores dst[w]dm m=Some m' ->m' dst=w.
Proof.
cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[|discriminate].
intros[= <-];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Lemma YgOI(dst:word 64) (w:word_lab 64)dm m m':mem_stores dst[w]dm m=Some m' ->dm dst.
Proof. cbn[mem_stores];unfold mem_store;destruct(classical_dec _);[intros;assumption|discriminate]. Qed.
Lemma YgOJ {F} (s t:state 64 F)rec:code s=Yh ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->evaluate(Yb2X,s)=(None,t) ->memaddrs s(rec+n2w 24)%w/\ exists w,Yj t rec 24=panSem.Word w/\FLOOKUP(globals t)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur E;rewrite snapshot_cut_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body OPT_MMAP option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_&&_)%bool in E;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval set_locals dec_clock globals]in E.
change(globals(dec_clock s))with(globals s)in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[v|]eqn:V;[|discriminate E].
destruct(_<=?_)eqn:Size;[|discriminate E].
destruct(_&&_)%bool eqn:Shapes in E;[|discriminate E];apply Bool.andb_true_iff in Shapes as[Shape _];apply bool_decide_spec in Shape;destruct v as[atom|fields|nm fields];try discriminate Shape.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn Yq0)in E.
cbn[Yq0 evaluate_body]in E.
match type of E with context[eval ?u(Yfs _ _)]=>rewrite(YdC u _ _ 24 Cur)in E end.
cbn[eval set_var set_locals locals]in E;rewrite FLOOKUP_UPDATE in E.
destruct(decide(strlit "snapshot"=strlit "snapshot"));[|congruence];cbn[ValWord flatten]in E.
match type of E with context[mem_stores ?dst ?ws ?dm ?mem]=>destruct(mem_stores dst ws dm mem)as[m|]eqn:Store end;[|discriminate E].
rewrite(evaluate_eqn Skip)in E;cbn[evaluate_body]in E;injection E as<-.
split;[exact(YgOI _ _ _ _ _ Store)|].
destruct atom as[w];exists w;split;[|exact V].
change(m(rec+n2w 24)%w=panSem.Word w).
exact(YgOH _ _ _ _ _ Store).
Qed.
Import QaB QZ Qbp Qcf QaN QaK Qah.
Theorem YgOK {F} (s u:state 64 F)rec:code s=Yh ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(YkG "frame_start")Yce u prepared s ->memaddrs s(rec+n2w 24)%w/\ exists w,Yj u rec 24=panSem.Word w/\ FLOOKUP(globals u)(strlit "journal_n")=Some(ValWord w).
Proof.
intros C Cur Path;destruct(YfJ _ _ _ _ _ Path)as(t&E&Data).
destruct(YgOJ _ _ _ C Cur E)as(Dom&w&At&Key);split;[exact Dom|].
pose proof(f_equal fst Data:memory t=memory u)as Mt.
pose proof(f_equal snd Data:globals t=globals u)as Gt.
exists w;split.
- exact(eq_trans(eq_sym(f_equal(fun m=>m(rec+n2w 24)%w)Mt))At).
- exact(eq_trans(eq_sym(f_equal(fun g=>FLOOKUP g(strlit "journal_n"))Gt))Key).
Qed.
End QbWP.
Module QbWQ.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qap QaG.
Local Opaque guestAst Yh evaluate.
Import QF9 Qeg Q8u ProtectedGlobal Qag Qj4 Qack QU Qab Qad Qae QAI QaA Qak QQ.
Import Parameters.
Import Qgx QaAH QaRL QaJ Qa5B QaRK Qeg QdG QbWP QgE Qcf QaN QaB Qb4 QaK Qbp QbAL QaBL Qrg QhU Qde.
Import alignment.
Lemma YgOL {F}(s u:state 64 F)rec:code s=Yh ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(YkG "frame_start")Yce u prepared s ->Yj u rec 16=Yj s rec 16.
Proof.
intros C Cur Path;destruct(YfJ _ _ _ _ _ Path)as(t&E&Data).
destruct(YUq _ _ _ C Cur E)as(_&W).
unfold Yj;pose proof(f_equal fst Data:memory t=memory u)as Mt;rewrite<-Mt.
apply W;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate.
Qed.
Lemma YgOM {F}(s:state 64 F)child rec:mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->memaddrs s(rec+n2w 24)%w ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yj s rec 16=panSem.Word(n2w 0) ->YfBg s rec ->YdEJ s.
Proof.
intros M Fr Low Gap Dom Cur Kind(w&At&Key).
assert(Al:aligned 3(rec+n2w 24)%w=true)by(apply YbYY;rewrite<-(proj2 M);exact Dom).
apply aligned_iff in Al;change(w2n(rec+n2w 24)%w mod 8=0)in Al;rewrite Yq in Al by(pose proof(w2n_lt child);lia).
assert(FrR:YH rec).
{ destruct Fr as(Base&Top&Alg);unfold YH;split;[exact Low|split;[lia|]];apply aligned_iff;change(w2n rec mod 8=0);lia. }
pose proof(YLf s _ _ _(YdC s _ rec 16 Cur) (Ycg s rec 16 M FrR ltac:(lia)eq_refl)Kind)as K.
change(eval s(Ya9(strlit "cur_cont")16)=Some(ValWord(n2w 0)))in K.
split;[unfold YkZ;cbn[eval];rewrite K;reflexivity|right;exists w;split;[exact(YLf s _ _ _(YdC s _ rec 24 Cur)Dom At)|exact Key]].
Qed.
End QbWQ.
Module QbWR.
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
Import Qvz QBW QbU Qfe QwF.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qap QaG.
Local Opaque guestAst Yh evaluate.
Import QF9 Qeg Q8u ProtectedGlobal Qag Qj4 Qack QU Qab Qad Qae QAI QaA Qak QQ.
Import Parameters.
Import QdZ Qgx QBF QaF Qce QgE Qb4 Qcf Qbp QaK QaN QaB QbWN.
Lemma YgON {F}(s u:state 64 F)ev rec:code s=Yh ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(YkG "frame_start")Yce u prepared s ->Yj u ev 16=Yj s ev 16.
Proof.
intros C Fr Gap R Path;destruct(YfJ _ _ _ _ _ Path)as(last&Snap&Same).
destruct(YUq s last rec C R Snap)as(_&Keep);rewrite(YgOE last u ev(eq_sym Same));unfold Yj;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbWR.
Module QbWS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbWD Qdw Qb2 QjF QhF Qb5 QY QT QU Quw Qdp Q8u Qcq Qan QZ QbD Qap Qbg QaF Qaj QaM QbWO Qiz QbG QYU QdE QaN Qyh QQ QaK Qaju Qa6 QSV Qfq Qab Qai Qw4 Qakh QbAL QbWN Qce Qeg Qaf QJ QaV Qac Qah Qjc Qrg Qb4 Qe9 Qaa QaI QN Qacu QbWP QVF QbWQ Qayn QbWR Qad5 Qacg QG Qa8 Qf9 QbN Qgx Qae QeR Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yh.
Import lemmas.
Import alignment.
Theorem YgOO input ctxt s0 k b first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b(Yi guestFn_process_unchecked_system_transaction)first ->Yl first=Yl b ->lower<=clock first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->exists bo arr pl rows n bs,withdrawal_inputs b pl rows n bs/\YFw first bo arr(n2w 0) /\forall fin result,evaluate(Yi guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return result),fin) ->lower<=clock fin ->exists after last frame msg before returned out tx log builder fence first_tab,
(Yak bs tx/\w2n YG<=w2n bs) /\reached(Yi guestFn_process_unchecked_system_transaction)first Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
(exists launch en mid rv head done_ ret ptr,reached Yay after Yce launch/\sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\
YcW launch bs pl rows n bo arr tx log builder msg fence first_tab/\Yj launch frame 112=Word msg/\Yj launch msg 136=Word(n2w 0) /\
(Yj launch msg 168=Word(n2w 1) \/Yj launch msg 104=Word ptr) /\
reached Yce launch(Yi guestFn_frame_start)en/\evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Yce launch driver head/\Yl head=Yl mid/\evaluate(driver,head)=(Some(panSem.Return ret),done_) /\Yl last=Yl done_/\(exists fee n,(fee=0 \/fee=100 \/fee=3000) /\spendable head frame+fee<=30000000/\Yzn 1 head=Some n/\n+fee<=30000002) /\
Yet head bs pl rows n bo arr tx log builder msg fence first_tab/\(exists rec acc store,YH frame/\scratchStart<=w2n rec/\w2n rec+104<=w2n frame/\Ya5 head frame rec/\Ydc head bs pl rows n bo arr tx log builder msg fence first_tab frame acc store) /\Yj head frame 16=Word(n2w 0) /\(exists rec,FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\YfBg head rec) /\YdEJ head/\Yj head frame 112=Word msg/\Yj head msg 32=Word ptr/\YdEI head bs pl rows n bo arr tx log builder msg fence first_tab) /\
reached(Yi guestFn_process_unchecked_system_transaction)first Yfb before/\Ya before(strlit "out")out/\Yl before=Yl returned.
Proof.
intros D start At Entry Frame Cut U P.
destruct(YgO2 input ctxt s0 k b first lower D At Entry Frame Cut U P)as(bo&arr&pl&rows&n&bs&Input&Journal&Rows).
exists bo,arr,pl,rows,n,bs;split;[exact Input|split;[exact Journal|]].
intros fin ret SysRun Ord.
destruct(Rows fin ret SysRun Ord)as(after&last&frame&msg&te&before&returned&out&tx&log&builder&operand&InitialGas& (rc0&fee&Fee&Credit) &Target&CodeAtOpen&Test&Site&Run& (Ch&Name) &Layout&Packet&Link&Empty& (Order&Floor) &Block& (fence&first_tab&G&Ix&hp0&other&Hp&Linked&Links& (a&btab&Both&LA&LB) &Sa&Sb) & (Inputs&Handle) &Inc).
assert(Tm:lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,first))))by(rewrite SysRun;cbn;lia).
pose proof(Yn _ _ _ _ _ _ At Entry)as B.
exists after,last,frame,msg,before,returned,out,tx,log,builder,fence,first_tab;split;[exact(conj Order Floor)|];split;[exact Site|split;[exact Run|split;[|exact Inc]]].
destruct(YgOG input ctxt s0 k first after last lower frame msg te bs pl rows n bo arr tx log builder fence first_tab operand hp0 a btab D B Site U P Tm Layout Link Empty Inputs Ix G Order Floor Handle Both Links LA LB Name Run Target CodeAtOpen)as[(hp&acc&Insufficient&Il&Rf&Lf&Early)|(post&hpost&acc&Ip&Rpost&Lpost&Ready&Done&Ev& (Placed&PostHeight&saved&SavedCur&SavedKind) &Recipient32&Fields&PostWord&Group)];[unfold Ybj in Insufficient;rewrite InitialGas in Insufficient;vm_compute in Insufficient;discriminate|].
destruct(YgK _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u&launch_exit&Path&Go&_&End).
destruct(YjU _ _ _ _ _ Path _ _ End)as(z&Back&Final);rewrite Done in Back;injection Back as<-.
assert(U':YD QG.entry_call start(lower+1))by(intros p aa f args body ls sh Pair R Here Enter T Aren;exact(U p aa f args body ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YC QG.entry_call start(lower+1))by(intros tag aa sp fp R T;exact(P tag aa sp fp R ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ B Site)as Ra.
pose proof(Yn _ _ _ _ _ _ Ra Ready)as Rp;pose proof(Yn _ _ _ _ _ _ Ra Go)as Ru.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Site Go))as Tu;rewrite End in Tu;cbn[snd]in Tu.
pose proof(evaluate_clock _ _ _ _ End)as Tu0;pose proof(YaE _ _ _ _(YSF _ _ _ _ _ Path _ _(reached_root prepared post)))as Tp.
destruct(Yd9v input ctxt s0 k lower post u bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Rp ltac:(lia)Path Group)as(Gl&Gu).
assert(Eu:YF u frame)by(unfold YF;now rewrite Gl).
destruct(YWD input ctxt s0 k lower u frame D U' P' Ru ltac:(lia)Eu)as(rec&Fr&Cur&Low&Gap).
assert(Cs:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Mstart:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
destruct(YdD7 post u bs pl rows n bo arr tx log builder msg fence first_tab frame hpost acc btab rec(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _ Group)Rpost Lpost ltac:(now rewrite(proj2(path_mapped _ _ _ _ Mstart Ru)),(proj2(path_mapped _ _ _ _ Mstart Rp)))ltac:(rewrite(Qbg.reached_byte_order _ _ _ _ Ru),(Qbg.reached_byte_order _ _ _ _ Rp);reflexivity) (YP _ _ Cs _ _ Rp)Gl Cur Fr Low Gap Path)as(hu&RuRows&Lu).
destruct(Yd9x after post u frame msg rec(YP _ _ Cs _ _ Rp)Gl Fr Cur Low Gap(proj1 Empty)Path Fields)as(L&F&A).
destruct Inputs as(ptr&Base&Fit&To&Target32&CodeAt&_);rewrite CodeAt in CodeAtOpen;injection CodeAtOpen as<-.
destruct(YdAJ input ctxt s0 k lower u launch_exit frame bs pl rows n bo arr tx log builder msg fence first_tab D U' P' Ru ltac:(lia)Eu Gu End)as(en&mid&rv&head&done_&result&StartAt&EntryFrame&Started&Head&HeadFrame&Drive&ExitFrame&StartTables).
assert(Choice:Yj u msg 168=Word(n2w 1) \/Yj u msg 104=Word ptr)by(now rewrite To in A).
exists u,en,mid,rv,head,done_,result,ptr;split;[exact Go|split;[exact Base|split;[exact Fit|split;[exact Gu|split;[exact L|split;[exact F|split;[exact Choice|split;[exact StartAt|split;[exact Started|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[exact(eq_trans Final ExitFrame)|]]]]]]]]]]]]].
pose proof(w2n_lt frame)as Fr64.
pose proof(YdCl post u rec(YP _ _ Cs _ _ Rp)Gl Cur Low ltac:(lia)Path)as HeapWord.
assert(Try:Yj u msg 168=Word(n2w 1) \/YQ0 u ptr).
{ destruct PostWord as[Off|Preserved].
- left;unfold Yj;rewrite HeapWord;[exact Off|rewrite Yq;pose proof(proj1 Empty);change scratchStart with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia].
- right;apply(Test Yce u Ru);rewrite HeapWord;[exact Preserved|].
pose proof Gu as(hp&old&fresh&warm&_&_&Hi&Bf&Tf&Mf&Top&Hfirst&_);change(w2n Yz)with scratchStart in Hi;lia. }
assert(Q:YjR u frame).
{ destruct Choice as[Disabled|Address].
- destruct(Yj u msg 104)as[code]eqn:Code;exists msg,code;auto 8.
- exists msg,ptr;split;[exact L|split;[exact F|split;[exact Address|destruct Try;auto]]]. }
assert(EmptyPost:Ybh post)by exact(Yez input ctxt s0 k _ _ post(strlit "evm_empty")D Rp ltac:(cbn;auto)).
assert(Cpost:FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec))by now rewrite<-Gl.
destruct(Credit post(Yn _ _ _ _ _ _ Site Ready))as(RootCredit&Balance).
pose proof(proj1(proj2 RootCredit))as Cr;rewrite Cpost in Cr;injection Cr as<-.
pose proof(Yez input ctxt s0 k _ _ u(strlit "evm_empty")D Ru ltac:(cbn;auto))as EmptyU.
destruct(YdhL post u en mid head frame rec rv fee(path_mapped _ _ _ _ Mstart Rp)EmptyU(path_mapped _ _ _ _ Mstart Ru)Fr Gap RootCredit Balance Path Q EntryFrame Started HeadFrame)as(_&Budget&v&Meter&Max).
split;[exists fee,v;exact(conj Fee(conj Budget(conj Meter Max)))|].
pose proof(Yeab post u frame rec(YP _ _ Cs _ _ Rp)Fr Gap(conj Ev(conj Cpost(conj EmptyPost Placed)))Path)as StackU.
assert(Map:mapped start)by(split;[exact Cs|exact(YR guestAst _ s0 D)]).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite EntryFrame;exact(path_mapped _ _ _ _ Map Ru)).
assert(Se:Ya5 en frame rec)by(change(Ya5(Yl en)frame rec);now rewrite EntryFrame).
assert(Qe:YjR en frame)by(change(YjR(Yl en)frame);now rewrite EntryFrame).
pose proof(YdCM en mid frame rec rv Me Fr Gap Se Qe Started)as Sm.
assert(Sh:Ya5 head frame rec)by(change(Ya5(Yl head)frame rec);now rewrite HeadFrame).
assert(Ge:YcW en bs pl rows n bo arr tx log builder msg fence first_tab)by(change(YcW(Yl en)bs pl rows n bo arr tx log builder msg fence first_tab);now rewrite EntryFrame).
pose proof Group as(hp&_&_&_&HpostIx&Al&Hi&_).
assert(Pu:Yo u hp)by(unfold Yo;rewrite Gl;exact HpostIx).
destruct(YdfM post u bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ip Group HpostIx Pu Al(conj(N.le_refl _)Hi)ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite(proj2(path_mapped _ _ _ _ Map Ru)),(proj2(path_mapped _ _ _ _ Map Rp)))ltac:(now rewrite(Qbg.reached_byte_order _ _ _ _ Ru),(Qbg.reached_byte_order _ _ _ _ Rp))ltac:(intros addr Lb _;apply HeapWord;change(w2n hp<=scratchStart)in Hi;lia))as(_&Iu).
pose proof(lookup_handles_data u en bs pl rows n bo arr tx log builder msg fence first_tab Iu(f_equal(@Yy _)EntryFrame)(f_equal(@memaddrs _ _)EntryFrame)(f_equal(@be _ _)EntryFrame))as Ie.
pose proof(YgON post u frame rec(YP _ _ Cs _ _ Rp)Fr Gap Cpost Path)as SnapHeight.
assert(StartHeight:Yj en frame 16=Word(n2w 0))by(change(Yj(Yl en)frame 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans SnapHeight PostHeight)).
pose proof(YgOF en mid frame rec rv Me Fr Gap Se Qe Started)as MidHeight.
assert(HeadHeight:Yj head frame 16=Word(n2w 0))by(change(Yj(Yl head)frame 16=Word(n2w 0));rewrite HeadFrame;exact(eq_trans MidHeight StartHeight)).
destruct Se as(Een&Cen&Ben&Pen).
destruct(YdD8 en mid bs pl rows n bo arr tx log builder msg fence first_tab frame hu acc btab rec rv(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _ Ge) (Yiv u en _ _ _ _ EntryFrame RuRows)(Ynw u en _ _(f_equal(@memory _ _)EntryFrame)Lu)Me Ben Een Cen Fr Low Gap Qe Started)as(hm&Rmid&Lmid).
destruct(YdAH en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started)as(Keys&Keep).
assert(Pen0:Yo en hp)by(change(Yo(Yl en)hp);now rewrite EntryFrame).
assert(Pm:Yo mid hp)by(unfold Yo;rewrite Keys by(cbn;auto);exact Pen0).
pose proof(evaluate_invariants _ _ _ _ Started)as(Dom&_&Byte&_).
destruct(YdfM en mid bs pl rows n bo arr tx log builder msg fence first_tab hp hp Ie Ge Pen0 Pm Al(conj(N.le_refl _)Hi) (Keys(strlit "bs")ltac:(cbn;auto)) (Keys(strlit "ts")ltac:(cbn;auto))Dom Byte)as(_&Im).
{ intros addr H _;pose proof(proj1 Fr)as BaseFr;pose proof(proj1(proj2 Fr))as EndFr;change(w2n frame+280<=2965299200)in EndFr;change(w2n hp<=scratchStart)in Hi;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
split;[exact(lookup_handles_data mid head bs pl rows n bo arr tx log builder msg fence first_tab Im(f_equal(@Yy _)HeadFrame)(f_equal(@memaddrs _ _)HeadFrame)(f_equal(@be _ _)HeadFrame))|].
split.
{ exists rec,acc,btab;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact Sh|]]]].
split;[exact(Ycza _ _ _ _ _ _ _ _ _ _ _ _ _(StartTables Q))|split;[exists hm;exact(Yiv mid head _ _ _ _ HeadFrame Rmid)|exact(Ynw mid head _ _(f_equal(@memory _ _)HeadFrame)Lmid)]]. }
split;[exact HeadHeight|].
destruct(YgOK post u rec(YP _ _ Cs _ _ Rp)Cpost Path)as(D24&Ju).
assert(Jh:YfBg head rec).
{
assert(Je:YfBg en rec)by(change(YfBg(Yl en)rec);now rewrite EntryFrame).
pose proof(YfBh en mid frame rec rv Me Ben Een Cen Fr Gap Qe Started Je)as Jm.
change(YfBg(Yl head)rec);now rewrite HeadFrame. }
split;[exists rec;exact(conj(proj1(proj2 Sh))Jh)|split].
{ rewrite Cpost in SavedCur;injection SavedCur as<-.
pose proof(YgOL post u rec(YP _ _ Cs _ _ Rp)Cpost Path)as Ku.
assert(Ke:Yj en rec 16=Word(n2w 0))by(change(Yj(Yl en)rec 16=Word(n2w 0));rewrite EntryFrame;exact(eq_trans Ku SavedKind)).
assert(Km:Yj mid rec 16=Word(n2w 0)).
{ unfold Yj in*;rewrite Keep;[exact Ke|].
pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top.
split;[intros i Mem|];intro Bad;apply(f_equal w2n)in Bad.
- assert(i<=192)by(repeat destruct Mem as[<-|Mem];try contradiction;lia);rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Mh:mapped head)by(change(mapped(Yl head));rewrite HeadFrame;exact(YQ _ _ _ _ Started Me)).
apply(YgOM head frame rec Mh Fr Low Gap).
- rewrite(proj2 Mh),<-(proj2(path_mapped _ _ _ _ Map Rp));exact D24.
- exact(proj1(proj2 Sh)).
- change(Yj(Yl head)rec 16=Word(n2w 0));now rewrite HeadFrame.
- exact Jh. }
assert(TopFrame:w2n frame+280<=2965299200)by exact(proj1(proj2 Fr)).
assert(MsgBound:w2n msg+176<=scratchStart).
{ destruct Group as(hh&_o&_f&_w&_&_&Limit&_&_&_&Fm&Ft&_).
change(w2n hh<=scratchStart)in Limit;lia. }
assert(A32:w2n(msg+n2w 32)%w=w2n msg+32)by(apply Yq;change scratchStart with 2952790016 in MsgBound;change(dimword 64)with 18446744073709551616;lia).
assert(B32:Yj u msg 32=Word ptr)by(unfold Yj;rewrite HeapWord by lia;exact(eq_trans Recipient32 Target32)).
assert(Two:Yj head frame 112=Word msg/\Yj head msg 32=Word ptr).
{ change(Yj(Yl head)frame 112=Word msg/\Yj(Yl head)msg 32=Word ptr);rewrite HeadFrame;change(Yj mid frame 112=Word msg/\Yj mid msg 32=Word ptr).
assert(LiveEn:Yj en frame 112=Word msg/\Yj en msg 32=Word ptr)by(change(Yj(Yl en)frame 112=Word msg/\Yj(Yl en)msg 32=Word ptr);rewrite EntryFrame;exact(conj L B32)).
unfold Yj;rewrite !Keep;[exact LiveEn| |];split.
- intros i I Bad;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia).
apply(f_equal w2n)in Bad;rewrite A32,Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite A32,Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Bad;assert(i<=192/\ i<>112)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(proj1 Two)|split;[exact(proj2 Two)|]].
destruct Sh as(Eh&CurHead&Bh&Ph);exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]];exact(conj Eh(conj CurHead(conj Bh(conj Ph(StartTables Q))))).
Qed.
End QbWS.
Module QbWT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QbW6 QbWS QG Qb2 QaK Qai Qac QJ Qaf Qaa QN QT Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Theorem YgOP input ctxt s0 k b sys fin rv lower bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b body sys ->Yl sys=Yl b ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->exists head,reached body sys driver head/\YgNv head bs.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(YgOO input ctxt s0 k b sys lower D Beacon System Frame Time U P)as(bo&arr&pl&rows&n&bs1& (_&B&_) &_&Run).
assert(E:globals sys=globals b)by exact(f_equal(@globals 64 _)Frame).
rewrite<-E,Bs in B;injection B as<-.
destruct(Run fin rv Exec Cut)as(after&last&ev&msg&before&returned&out&tx&log&builder&fence&tab& (Order&Front) &Site&Child&Branch&Inc).
destruct Branch as(launch&en&mid&r&h&done_&ret&target&Path&Base&End&_&_&_&_&_&_&Head&_&_&_&_&Ix& (rec&acc&store&Fr&Low&Gap&Stack&_) &Zero&_&_&Ptr&To&_).
exists h;split;[exact(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Head))|].
pose proof Ix as(((hp&_&_&_&_&_&Max&_&_&_&Room&Tab&_) &_) &_).
assert(Fit:w2n msg+40<=scratchStart)by(change(w2n hp<=scratchStart)in Max;clear -Max Room Tab;lia).
exists ev,rec,msg,target,pl,rows,n,bo,arr,tx,log,builder,fence,tab.
refine(conj Fr(conj Low(conj Gap(conj Fit(conj Ptr(conj To(conj _(conj _(conj Order(conj Front(conj(conj Stack Ix)_))))))))))).
- change(2701131776<=w2n target)in Base;lia.
- lia.
- unfold Ybj;rewrite Zero;reflexivity.
Qed.
End QbWT.
Module QbWU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qij QcI QbWT QiM QbNb Qb2 Qar QY QT Qag QaF QQ QaK Qab Qai QvJ Qaf QJ Qb8 Qac Qaa QaI QN Qaq QG QZ1 QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Definition YgOQ {F}(head s:state 64 F)msg:=
(forall ev,YF s ev ->Yj s ev 112=panSem.Word msg) /\
Yj s msg 32=Yj head msg 32.
Theorem YgOR input ctxt s0 k b sys fin rv lower bs head msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaV b ->reached YaV b body sys ->Yl sys=Yl b ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reached body sys driver head ->
(forall ev,YF head ev ->Yj head ev 112=panSem.Word msg) ->exists target,Yj head msg 32=panSem.Word target/\ w2n target+20<=w2n bs/\ w2n msg+40<=scratchStart.
Proof.
intros D start Beacon System Frame Bs U P Exec Cut At Slot.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgOP input ctxt s0 k b sys fin rv lower bs D Beacon System Frame Bs U P Exec Cut)as(h&Reach&Data).
assert(h=head)by exact(YXh sys h head(YP _ _ C _ _(Yn _ _ _ _ _ _ Beacon System))Reach At);subst h.
destruct Data as(ev&rec&cm&target&pl&rows&n&bo&arr&tx&log&builder&fence&tab&_&_&_&Fit&Ptr&To&_&End&_&_& (Stack&_) &_).
rewrite(Slot ev(proj1 Stack))in Ptr;injection Ptr as<-.
exists target;auto.
Qed.
Import HostMemory.
Section Root.
Variables head s:state 64 HostMemory.HostMemory.
Variables bs msg target:word 64.
Hypotheses(To:Yj head msg 32=panSem.Word target)(End:w2n target+20<=w2n bs)(Fit:w2n msg+40<=scratchStart).
Lemma YgOS tx:YgOQ head s msg ->selfbalance_ready s bs tx.
Proof.
intros(Link&Same)ev A;exists msg,target;split;[exact Fit|split;[exact(Link ev A)|]].
split;[rewrite Same;exact To|now left].
Qed.
End Root.
 
Definition YgOT(head x:state 64 HostMemory.HostMemory)msg:=
(exists ev,YF x ev/\Yj x ev 112<>panSem.Word msg) \/Yj x msg 32<>Yj head msg 32.
Lemma YgOU(head x:state 64 HostMemory.HostMemory)msg:
~YgOT head x msg ->YgOQ head x msg.
Proof.
intros No;split.
- intros ev Active;apply NNPP;intro Bad;apply No;left;exists ev;auto.
- apply NNPP;intro Bad;apply No;now right.
Qed.
End QbWU.
Module QbWV.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qty QbW5 QbWU QY QcQ QaF Qm5 Qo0 Qa9 QaI Qas QaQ Qae Qbq QlH QaW Qcp.
Open Scope N_scope.
Definition YgOV {F}(s:state 64 F)tx:Prop:=exists spec hp row,
(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\
Yo s hp/\YaR s tx spec row/\Ybd s hp row/\
~Yd7 s(Yx row) /\~YCU s row.
Lemma YgOW {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao s bs pl rows n bo arr tx log builder msg fence first ->
~Yf9 s tx ->YgOV s tx.
Proof.
intros(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)Missing.
assert(Find:forall spec,(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) ->
~Yf1 s tx spec ->YgOV s tx).
{ intros spec Kind No.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&row&post&Eq&Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group row InRow))as Ready.
assert(Bad:~YCU s row).
{ intro Linked;apply No;exists hp,row;exact(conj Ptr(conj(proj2(proj1 Binding))(conj Ready Linked))). }
exists spec,hp,row;exact(conj Kind(conj Ptr(conj Binding(conj Ready(conj(fun E=>Bad(or_introl E))Bad))))). }
destruct(classic(Yf1 s tx(Build_record_table 24 52 56 32)))as[H|H].
- exact(Find _(or_intror eq_refl)(fun K=>Missing(conj H K))).
- exact(Find _(or_introl eq_refl)H).
Qed.
Lemma YgOX(head s:state 64 HostMemory.HostMemory)ev msg bs dst:Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->
~YgOT head s msg ->YF s ev ->Yyi s ev msg bs.
Proof.
intros To End Same Active.
destruct(YgOU head s msg Same)as(Ptr&Field).
exists msg,dst;refine(conj(Ptr ev Active)(conj(eq_trans Field To)(conj _(or_introl eq_refl)))).
left;lia.
Qed.
End QbWV.
Module QbWW.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import Qty QbW5 QbWU QY QcQ QaF Qm5 Qo0 Qa9 QaI Qas QaQ Qae Qbq QlH QaW Qcp.
Import QbWV Qb9 Qaq QeQ Qbx Qcg Qba FrameIterationWork QaK Qa1.
Import Qah.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Y5T {F}(x y:state 64 F)tx:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Yf9 x tx ->Yf9 y tx.
Proof.
intros D M B(St&Cr);split;[exact(YBi x y tx _ D M B St)|exact(YBi x y tx _ D M B Cr)].
Qed.
Definition YgOY {F}(x y:state 64 F)tx:Prop:=exists spec hp row stop broken,
(spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8) /\
Yo x hp/\Yj x tx(record_offset spec)=panSem.Word(Yx row) /\YaP x hp row/\
Yo y stop/\YaR y tx spec broken/\Ybd y stop broken/\
~Yd7 y(Yx broken) /\~YCU y broken/\
(Yj y tx(record_offset spec)<>Yj x tx(record_offset spec) \/exists b len a,YZ row b len/\YB b len a/\memory y a<>memory x a).
Lemma YgOZ {F}(x y:state 64 F)tx:Yf9 x tx ->YgOV y tx ->memaddrs y=memaddrs x ->be y=be x ->YgOY x y tx.
Proof.
intros(St&Cr)(spec&stop&broken&Kind&End&Binding&Ready&Pop&Bad)Dom Byte.
assert(Old:Yf1 x tx spec)by(destruct Kind as[->| ->];assumption).
destruct Old as(hp&row&H&Slot&Tr).
exists spec,hp,row,stop,broken;repeat first[assumption|split].
apply NNPP;intro None;apply Bad.
assert(Still:YaP y hp row).
{ refine(Yeq x y hp row Tr Dom Byte _).
intros b len a Seg Cell;apply NNPP;intro Diff;apply None;right;exists b,len,a;auto. }
assert(Same:Yj y tx(record_offset spec)=Yj x tx(record_offset spec))by(apply NNPP;intro Diff;apply None;now left).
rewrite Slot in Same.
pose proof(proj2(proj1 Binding))as Field;rewrite Same in Field;injection Field as Eq.
rewrite<-(Ya8 y hp stop row broken(proj1 Still)Ready Eq);exact(proj2 Still).
Qed.
Section Trace.
Context {F:Type}(head:state 64 F)(tx:word 64).
Definition YgOa(Filter:state 64 F->state 64 F->Prop)cut(C G:state 64 F->Prop):Prop:=exists x y,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
cut<=clock y/\clock y<clock x/\C x/\G x/\C y/\G y/\
Yf9(dec_clock x)tx/\~Yf9 y tx/\YgOY(dec_clock x)y tx/\Filter(dec_clock x)y.
End Trace.
End QbWW.
Module QIx.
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
Import QbWW Qty QY Qb8r Qsq QZ Qac Qah Qb9 Qbh QaI QN Qaq Qas QaQ Qae Qbq QlH QaW QeQ Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Definition Yfx {F}(s t:state 64 F)tx msg:Prop:=Yj t msg 32=Yj s msg 32/\(Yf9 s tx ->Yf9 t tx).
Lemma YgG {F}(s u t:state 64 F)tx msg:Yfx s u tx msg ->Yfx u t tx msg ->Yfx s t tx msg.
Proof. intros(A&B)(C&D);exact(conj(eq_trans C A)(fun H=>D(B H))). Qed.
Lemma Ygw {F}(s t:state 64 F)tx msg:Yl t=Yl s ->Yfx s t tx msg.
Proof.
intros E;split;[exact(f_equal(fun x=>Yj x msg 32)E)|].
exact(Y5T s t tx(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
Qed.
Definition call_mark(spec:record_table):Prop:=spec=Build_record_table 24 52 56 32 \/spec=Build_record_table 56 20 24 8.
Lemma YgOb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao t bs pl rows n bo arr tx log builder msg fence first ->memaddrs t=memaddrs s ->be t=be s ->Yj t msg 32=Yj s msg 32 ->
(forall spec,call_mark spec ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,call_mark spec ->forall hp r,Yo s hp ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->Yfx s t tx msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)Dom Byte Field Slots Keep.
assert(Pass:forall spec,call_mark spec ->Yf1 s tx spec ->Yf1 t tx spec).
{ intros spec Kind(h&r&H&Slot&Tr).
pose proof(Yeq s t h r Tr Dom Byte(Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite(Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(Ya8 t h top r q(proj1 Post)Ready Same)as Id;subst q.
exists top,r;split;[exact Ptr|rewrite Slots by assumption;exact(conj Slot(conj Ready(proj2 Post)))]. }
split;[exact Field|intros(A&B);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)B))].
Qed.
Lemma YgOc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yfx s t tx msg.
Proof.
intros(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_&_&_&Tx&_&G&_)R Ptr Dom Byte Keep.
pose proof(Yc3 s hp h Ptr H)as Eq;subst h.
refine(YgOb s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(Yc3 s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya8 s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as Id;subst q.
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YB in Cell;apply Keep;lia.
Qed.
End QIx.
Module QbWX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import finite_map.
Import QbH QT Qf4 Qdk QQ QaS Qip Qae QbAR Qad.
Open Scope N_scope.
Import Parameters.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Abbreviation append:=(Yi guestFn_log_append).
Theorem YgOd {F}(s t:state 64 F)b hp ret:List.In b[emitter;append] ->mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(b,s)=(Some(panSem.Return ret),t) ->exists top,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz.
Proof.
intros In M Ptr Al Limit E;pose proof ProofBatch0081.QbAR.log_effects as Tests;apply forallb_forall with(x:=b)in Tests;[|exact In].
apply andb_true_iff in Tests as(Arena&Keys).
assert(Frontier:@Y7c(YaJ(w2n hp))F b).
{ refine(YpQ _(YsP(w2n hp))_ _ _ Arena).
exact(YoE Yqn(@YsC(YaJ(w2n hp))F)
(@YCP(YaJ(w2n hp))(YsP(w2n hp))F)ProofBatch0081.QbAR.helpers YMp(YbJD(w2n hp))). }
assert(Alignment:@Y7c YER F b).
{ refine(YpQ _ Y82 _ _ _ Arena).
exact(YoE Yqn(@YsC YER F)
(@YCP YER Y82 F)ProofBatch0081.QbAR.helpers YMp YbkA). }
destruct(Frontier s t _ M(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Limit)))E Logic.I)as(top&End&Span).
destruct(Alignment s t _ M(ex_intro _ hp(conj Ptr Al))E Logic.I)as(w&W&Alw);rewrite End in W;injection W as<-.
exists top;auto.
Qed.
End QbWX.
Module QbWY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAu QHG Qmd Qnq QY QT Qag QbAt QbAw QbAv Qax Qcc QZ Qap QaF QQ Qzg Qab QfE Qf7 Qaf Qao QJ QN SiteTracker QG Qae Qad.
Open Scope N_scope.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Opaque evaluate Yh guestAst.
 
Lemma YgOe input ctxt s0 k en ev hp q x args b ls rt y v a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Yo en hp ->w2n hp<=w2n Yz ->w2n a+8<=w2n hp ->YiY en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->lreach emitter en q x ->YN q(strlit "log_append")args ->QJ.entry_call x(strlit "log_append")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->memory y a=memory x a.
Proof.
intros D start M Enter Fr Ev H Hi Low Layout Trail Here E Ex.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof(Yac _ _ _ _ Trail)as At.
pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ ProofBatch0082.QbAt.mark Trail
ltac:(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity))as Sites.
rewrite ProofBatch0082.QbAt.site_list in Sites;destruct Sites as[<-|[]].
pose proof(proj2 Here)as Arg;rewrite<-Arg in E;clear Arg Here args;assert(Here:YN ProofBatch0082.QbAw.log_site(strlit "log_append")ProofBatch0082.QbAw.log_args)by(split;reflexivity).
pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbAw.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y' args Visit Here';pose proof(YaU _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];discriminate Off. }
destruct(Ynf emitter en(w2n hp)(proj1 Me)NoReset YfFl Table Marks Pure(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbAw.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbAw.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Keep:forall p,scratchStart<=w2n p ->memory x p=memory en p).
{ intros p High;exact(YfFm input ctxt s0 k en x _ _ p D(proj1 M)Enter High At Here). }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(P:=fun p=>p=a \/p=(ev+n2w 88)%w).
assert(Px:YiY x ev P).
{ destruct Layout as(l&data&n&cap&Slot& (Data&Len&Size) &Above&Gap&Rest).
exists l,data,n,cap;split;[|split;[|exact(conj Above(conj Gap Rest))]].
- unfold Yj;rewrite Keep by(rewrite Off;change(scratchStart<=w2n ev)in Pf;lia);exact Slot.
- unfold Yfg,Yj;repeat split;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia);assumption. }
destruct(Ydl x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbAw.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbAw.append_decl eq_refl eq_refl)as(entry&_&_&Log).
assert(Band:forall p,P p ->w2n p+8<=w2n h \/w2n ev<=w2n p).
{ intros p[->| ->];[left;lia|right;rewrite Off;lia]. }
exact(proj2(Yf8U(set_locals ls(dec_clock x))y ev entry h v P Mx Fr Ptr(proj2 Bound)Band(or_intror eq_refl)Px Name Log Ex)a(or_introl eq_refl)).
Qed.
End QbWY.
Module QbWZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QfI QbWY QHG Qnq QT QaEo QU QbAt Qap QaF QbG QpQ QQ Qzg Qab QdT Qao QJ Qah QaS QhC QbAS QN SiteTracker QG Qae QbAO QbAP QbAQ QnV Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation YKM:=(Yi guestFn_emit_transfer_log).
Import finite_map.
Import lemmas.
Import Parameters.
Local Abbreviation append:=(Yi guestFn_log_append).
Import SourceSemantics.
Theorem YZl input ctxt s0 k en t ev hp ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YKM en ->YH ev ->YF en ev ->Yo en hp ->w2n hp<=w2n Yz ->w2n a+8<=w2n hp ->YiY en ev(fun p=>p=a \/p=(ev+n2w 88)%w) ->evaluate(YKM,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Decl start Map Root Fr Ev H Max Low Layout Run.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Sys:YhR en(strlit "vm_system_address")).
{ apply(YqU _ _ _ _ _ Root);change(YhR s0(strlit "vm_system_address")).
exact(Y1A _ guestAst _ s0 false ltac:(discriminate)Decl ProofBatch0082.QbAt.system_word). }
assert(Floor:YaJ(w2n hp)(globals en))by(exists hp;split;[exact H|lia]).
set(P:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
assert(Same:forall x y,Yy y=Yy x ->P x ->P y).
{ intros x y D Prev;unfold P in*;now rewrite(f_equal fst D:memory y=memory x). }
refine(YevR YKM en P Same ProofBatch0081.QbAS.leaf ProofBatch0081.QbAS.allows _ _ YKM(proj1 ProofBatch0081.QbAS.log_checked)en _ t(lr0 _ _)eq_refl Run Logic.I).
- intros q L;apply orb_true_iff in L as[Pure|Put].
+exact(ProofBatch0063.QhC.YdiD YKM en P Same(proj1 M)q Pure).
+intros x r y At Prior Ex Flow;unfold P in*;rewrite(YfCC en x y(w2n hp)q r a(proj1 M)Sys Floor At Put Ex Flow Low);exact Prior.
- intros q f args Good Here x b ls rt r y At Prior Enter Ex Flow.
apply existsb_exists in Good as(fn&K&Eq);apply bool_decide_spec in Eq;subst fn.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
destruct(YcD x y f args b ls rt r C(proj1(forallb_forall _ _)(proj2 ProofBatch0081.QbAS.log_checked)f K)Enter Ex Flow)as(value& ->).
unfold P in*;transitivity(memory x a);[|exact Prior].
destruct K as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+destruct Enter as(vs&_&L&_);rewrite C in L.
exact(f_equal(fun z=>fst z a)(@Ytn _ 2(strlit "u256_is_zero")eq_refl vs b ls rt L(set_locals ls(dec_clock x))y _ C Ex)).
+destruct Enter as(vs&_&L&_);rewrite C in L;exact(f_equal(fun m=>m a)(Ybn4 vs b ls rt(dec_clock x)y value L C Ex)).
+refine(YfCH en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
+refine(YfCH en x y(w2n hp)q _ args b ls rt value a(proj1 M)Floor At _ Here Enter Ex Low).
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity.
+assert(Mark:YfC8 q=true)by(destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(proj2(proj2(YfC9 en x(w2n hp)q(proj1 M)Floor At))Mark)as(data&D&B&High).
pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ At Mark)as Places;rewrite ProofBatch0081.QbAS.Yb9n in Places;destruct Places as[<-|[]].
destruct Here as(_&Args);subst args.
destruct(Ydl x _ _ _ _ _ _ _ _ 1%nat _ _ C Enter ProofBatch0081.QbAS.encode_decl eq_refl eq_refl)as(out& -> &Ep&Out).
change(Ya x(strlit "data")out)in Ep;unfold Ya in Ep,D;rewrite D in Ep;injection Ep as<-.
apply(proj2(YdPA(set_locals ls(dec_clock x))y data value C Out ltac:(pose proof(w2n_lt Yz);lia)Ex));left;lia.
+exact(YgOe input ctxt s0 k en ev hp q x args b ls rt y value a
Decl Map Root Fr Ev H Max Low Layout At Here Enter Ex).
Qed.
End QbWZ.
Module QbWa.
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
Import QIx QbWX QbWZ Qcs QY QT QbKI Qsq QZ Qap QaF QQ Qzg Qab QJ Qbh QN Qaq Qas QG QaQ Qae QlH QeQ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition record_word {F}(s:state 64 F)tx msg(p:word 64):Prop:=p=(msg+n2w 32)%w \/exists spec,call_mark spec/\
(p=(tx+n2w(record_offset spec))%w \/exists hp r base len,Yo s hp/\
Yj s tx(record_offset spec)=Word(Yx r) /\YaP s hp r/\
YZ r base len/\YB base len p).
Lemma YgOf {F}(s:state 64 F)tx msg hp:Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->forall p,record_word s tx msg p ->w2n p+8<=w2n hp.
Proof.
intros Hp Msg Tx p[->|(spec&Kind& [->|(h&r&base&len&H&Slot&Tr&Seg&Cell)])].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- pose proof(Yc3 s hp h Hp H)as Eq;subst h.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str base len Seg)as(_&_&End).
unfold YB in Cell;lia.
Qed.
Lemma YgOg {F}(s t:state 64 F)tx msg hp stop:Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall p,record_word s tx msg p ->memory t p=memory s p) ->Yfx s t tx msg.
Proof.
intros Hp Stop Le Dom Byte Keep.
assert(Pass:forall spec,call_mark spec ->Yf1 s tx spec ->Yf1 t tx spec).
{ intros spec Kind(h&r&H&Slot&Tr).
pose proof(Yc3 s hp h Hp H)as Eq;subst h.
exists stop,r;split;[exact Stop|split].
- unfold Yj;rewrite Keep;[exact Slot|right;exists spec;auto].
- apply(truncate_row_mono t hp stop r);[|exact Le].
apply(Yeq s t hp r Tr Dom Byte).
intros base len p Seg Cell;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,r,base,len;auto 6. }
split;[apply Keep;now left|intros(A&B);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)B))].
Qed.
Theorem YgOh input ctxt s0 k en t ev tx msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_emit_transfer_log)en ->YH ev ->YF en ev ->Ygg en ->
(forall hp,Yo en hp ->w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp) ->YiY en ev(fun p=>record_word en tx msg p \/p=(ev+n2w 88)%w) ->evaluate(Yi guestFn_emit_transfer_log,en)=(Some(panSem.Return ret),t) ->Ygg t/\Yfx en t tx msg.
Proof.
intros D start M Enter Fr Ev(hp&H&Lo&Max&Al)Fit Layout Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YgOd en t _ hp ret(or_introl eq_refl)Me H Al Max Run)as(top&Stop&Align&Le&Limit).
split;[exists top;split;[exact Stop|split;[lia|auto]]|].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YgOg en t tx msg hp top H Stop Le Dom Byte).
destruct(Fit hp H)as(Msg&Tx).
intros p Watch.
refine(YZl input ctxt s0 k en t ev hp ret p D M Enter Fr Ev H Max(YgOf en tx msg hp H Msg Tx p Watch)_ Run).
destruct Layout as(l&data&n&cap&Slot&Vec&Low&Gap&Pos&Size&End&Clear).
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Size(conj End _))))))).
intros a[->| ->];apply Clear;auto.
Qed.
End QbWa.
Module QbWb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QIx QbWa Qb8V Qb8W QY QT QU Qxq QZ Qt6 QkZ Qd6 QQ Qac Qb9 Qkt Ql7 Ql5 QaI QN Qaq QyJ Qas QnQ QaQ Qae Qbq QaW.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import SourceSemantics.
Local Opaque evaluate Yh.
 
Lemma YgOi {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall p,record_word s tx msg p ->Yf3H s bs tx msg old fresh warm p.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)p[->|(spec&Kind& [->|(h&r&b&len&Ptr&Slot&Tr&Seg&Cell)])].
- right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold YB;destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q I))as Ready.
pose proof(Ya8 s h hp r q(proj1 Tr)Ready Same)as Id;subst q.
right;right;right;exists r,b,len;refine(conj I(conj _(conj Seg Cell))).
right;right;exists(record_offset spec);split;[destruct Kind as[->| ->];cbn;tauto|exact Slot].
Qed.
Theorem YgOj {F}(w en fin:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv:Yrx w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->mapped en ->
((exists off,List.In off[16;32;48;64] /\Yj en tx off=Word tab) \/Yf8 prior tab) ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yi guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value/\evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->Yfx w fin tx msg.
Proof.
intros(_&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Frame M Tr T K Run.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)Frame).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(Hen:Yo en hp)by(unfold Yo in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
unfold Yj in Tr;rewrite Mem in Tr.
destruct(Yf3N w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv Tr)as(r&Addr&Ready&Apart).
assert(Rs:Ybd en hp r).
{ destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YlA w en hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl Dom Byt).
intros;now rewrite Mem. }
rewrite<-Addr in T.
assert(Keep:forall a,Yf3H w bs tx msg old fresh warm a ->memory fin a=memory w a).
{ intros a A;rewrite<-Mem.
destruct(Yf3O w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)as(b&len&R&Low&Sz&End&C).
destruct Run as[Del|(value&V&SetRun)].
- apply(YvN en fin r hp rv Rs(proj1 M)T Del).
intros(c&k&Hit&Cont);pose proof(Apart b len c k R Hit);unfold YV,YB in*;lia.
- apply(YHg en fin hp r key value rv a Rs Hen Lim M T K V SetRun).
exists b,len;exact(conj Low(conj Sz(conj End(conj(proj1(Yfk _ r)Apart b len R)C)))). }
assert(Words:forall a,record_word w tx msg a ->memory fin a=memory w a).
{ intros a A;exact(Keep a(YgOi w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a A)). }
destruct Run as[Del|(value&V&SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D&_&B&_).
assert(P:Yo fin hp)by(unfold Yo;rewrite(Ql5.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Del);exact Hen).
exact(YgOg w fin tx msg hp hp H P(N.le_refl _) (eq_trans D Dom)(eq_trans B Byt)Words).
- destruct(evaluate_invariants _ _ _ _ SetRun)as(D&_&B&_).
destruct(YoX en fin hp rv M Hen Al Lim SetRun)as(_&top&P&_&Span).
exact(YgOg w fin tx msg hp top H P(proj1 Span) (eq_trans D Dom)(eq_trans B Byt)Words).
Qed.
End QbWb.
Module QbWc.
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
Import QaA QIx Qb8M Qb8Q Qb4L Qp6 Qwc Qb8X QbWb Qb6 Qqz Qb8J Qb8U Qb8H Qar QY QT Qa2 QU Qb4H QaD Qds QtH QkZ QQ Qac QoF QJ7 Qkt QzI QiN Qjq Ql5 QaR QN Qaq Qip Qdv Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem YgOk(x ep e last:state 64 F):mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yl e=Yl x ->witer journal_guard journal_body e last ->Yl ep=Yl last ->
(G ep/\Yb8 x ep bs tx msg fence first) /\Yka x ep/\YqX x ep bs tx msg/\Yfx x ep tx msg/\YIL x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord Fe W Fl.
enough(End:(G last/\Yb8 x last bs tx msg fence first) /\Yka x last/\YqX x last bs tx msg/\Yfx x last tx msg/\YIL x last log).
{ destruct End as((Gt&Pres) &Prot&R&Words&Pass).
exact(conj(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last ep Fl Gt)(YeO x last ep bs tx msg fence first Pres(Ya4 last ep bs tx msg fence first Fl)))(conj(YoD x last ep Prot(YmE last ep Fl))
(conj(YzP x last ep bs tx msg R(YyV last ep bs tx msg Fl))(conj(YgG x last ep tx msg Words(Ygw last ep tx msg Fl))(Yetd x last ep log Fl Pass))))). }
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e Fe Gx)as Ge.
assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x e Fe Lx)as(prior& (rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv) &Floor).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;right;right;right;left;right;split;reflexivity. }
enough(Post:mapped last/\(G last/\Yb8 x last bs tx msg fence first) /\Yka x last/\YqX x last bs tx msg/\Yfx x last tx msg/\YIL x last log)by exact(proj2 Post).
pose proof(YmE x e Fe)as Pe.
pose proof(YyV x e bs tx msg Fe)as Re.
pose proof(Ya4 x e bs tx msg fence first Fe)as PeR.
pose proof(Ygw x e tx msg Fe)as BaseWords.
pose proof(pass_frame x e log Fe)as BasePass.
clear Fl.
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr];[auto 8|].
destruct IH as(Mw& (Gw&Pres) &Pw&Rw&KeepW&PassW).
pose proof(YetR e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L
Me ltac:(lia)Ord Low Cap N Dir Hist Regs Before After Rt O Ext Cv Wi)as LiveW.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets&_).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfT journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
split;[exact(YQ _ _ _ _ B Mw)|].
destruct(YapI w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeLd(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yj w(Yg2 log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yj w(Yg2 log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite FrEn;exact Mw).
assert(Gen:G en).
{ eapply Yco;[exact FrEn|].
eapply Yvb;[exact Mw|reflexivity|reflexivity| | |intros;reflexivity|].
- intros k InK;unfold YiF,Yl2 in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exact Gw. }
pose proof(Yf3S head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
split.
2:{ split.
2:{ split.
2:{ split.
2:{ apply(Yetd x fin u log FrU).
intros b len extra Lo Sz FitB Gr.
destruct(PassW b len extra Lo Sz FitB Gr)as(GrW&Keep).
destruct Target as(h&rr&Hh&Addr&Row&Zone&_).
pose proof(proj1(proj1 Gx))as(h0&os&fs&ws&P0&_&Lim0&_).
destruct(proj2(proj2(proj2 Pw))(w2n h0)(ex_intro _ h0(conj P0(conj(N.le_refl _)Lim0))))as(hw&Hw&Lhw&_).
assert(Hen:Yo en hw).
{ unfold Yo;rewrite(f_equal(@globals _ _)FrEn:globals en=globals(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))).
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact Hw. }
assert(hw=h)by(unfold Yo in Hen,Hh;rewrite Hh in Hen;now injection Hen);subst hw.
pose proof(proj1(proj1 Gen))as(h1&os1&fs1&ws1&P1&_&_&_&TxEnd&FM&MF&FH&_).
assert(h1=h)by(unfold Yo in P1,Hh;rewrite Hh in P1;now injection P1);subst h1.
destruct(Yetc w en fin log b len extra tab count h rr key rv GrW Lo Sz
ltac:(pose proof(FitB h0 P0);lia)Low ltac:(lia)Count CapW Lt Tab FrEn Men Hh Addr Row Zone T K
ltac:(destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right];exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]))as(GrF&Wf).
split;[exact GrF|intros a A;rewrite(Wf a A);exact(Keep a A)]. }
refine(YgG x w u tx msg KeepW _).
refine(YgG w fin u tx msg _(Ygw fin u tx msg FrU)).
refine(YgOj w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men _ T K _).
- destruct Target as(h&rr&Hh&Addr&Row&Zone& [Slot|(Registered&_)]).
+now left.
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
refine(YzP x fin u bs tx msg _(YyV fin u bs tx msg FrU)).
apply(YzP x w fin bs tx msg Rw);intro R.
refine(Yf3Q w en fin bs pl rows n bo arr tx log address builder msg fence first prior tab count key rv
LiveW FrEn Men R _ T K _).
- destruct Target as(h&rr&Hh&Addr&Row&Zone& [Slot|(Registered&_)]).
+now left.
+now right.
- destruct Branch as[(At&Eval)|(At&Eval&Value)];[now left|right].
exists old;split;[unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0|exact Eval]. }
refine(YoD x fin u _(YmE fin u FrU)).
apply(YoD x en fin).
- apply(YoD x w en Pw).
refine(YoD w(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w))en _(YmE _ _ FrEn)).
split;[intros;reflexivity|].
split.
2:{ split;[reflexivity|intros low(p&P&Bound);exists p;split;[|exact Bound]].
unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;exact P. }
intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold set_global;cbn[set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct Target as(h&rr&Hh&Addr&Row&_).
pose proof(proj1(proj1 Gen))as(h0&os&fs&ws&P0&_&Lim&_).
assert(h=h0)by(unfold Yo in Hh,P0;rewrite Hh in P0;now injection P0);subst h0.
rewrite<-Addr in T.
split;[|split].
3:{ destruct Branch as[(At&Eval)|(At&Eval&Value)];split.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low(p&P&Bound);exists p;split;[|exact Bound].
rewrite(delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 Men)Eval);exact P.
- exact(proj1(evaluate_invariants _ _ _ _ Eval)).
- intros low Alloc;exact(YGG low en fin _ Men Alloc Eval Logic.I). }
all:destruct Branch as[(At&Eval)|(At&Eval&Value)].
+intros a A;apply(YvN en fin rr h rv(proj1 Row)(proj1 Men)T Eval).
intros(c&len&Seg&C);pose proof(YiS en h rr c len Row Seg);unfold YB in C;lia.
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
exact(YLl en fin h rr key old rv(proj1 Row)Hh Lim Men T K V Eval).
+intros k I;exact(YbI k _(Ybx k 10)(Yi guestFn_htab_del)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval).
+intros k I;exact(YbI k _(Ybx k 10)(Yi guestFn_htab_set)ltac:(destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity)en fin _(proj1 Men)Eval). }
enough(End:G fin/\Yb8 en fin bs tx msg fence first).
{ split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u FrU(proj1 End))|].
apply(YeO x w u bs tx msg fence first Pres).
apply(YeO w en u bs tx msg fence first(Yf2k w en bs tx msg fence first count FrEn)).
exact(YeO en fin u bs tx msg fence first(proj2 End)(Ya4 fin u bs tx msg fence first FrU)). }
pose proof(Yqh en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gen)))as RtEn.
destruct Branch as[(At&Eval)|(At&Eval&Value)].
+destruct Target as(h&r0&Hp&Addr&Row&_& [(off&Ioff&Slot)|(Reg&Width&High)]).
*destruct(YWG off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf2d head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
exact(Yf2u en fin bs pl rows n bo arr tx log builder msg fence first spec tab rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr Row))))T Eval).
*exact(Yf2y head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab rv Men Gen LiveW FrEn Reg ltac:(lia)T Eval).
+assert(V:Ya en(strlit "value")old).
{ unfold Ya;rewrite Value;change(Yj(dec_clock w))with(Yj w);now rewrite Val0. }
pose proof Target as(h&r0&Hp&Addr&Row&Zone& [TxSlot|(Reg&Width&High)]).
*destruct TxSlot as(off&Ioff&Slot).
destruct(YWG off Ioff)as(spec&Tin&Mut&Eq).
split.
exact(Yf3F head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab key old rv
Men Gen Tin Mut ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
exact(Yf2v en fin bs pl rows n bo arr tx log builder msg fence first spec tab key old rv
Men RtEn Tin ltac:(now rewrite Eq) (ex_intro _ h(ex_intro _ r0(conj Hp(conj Addr(conj Row Zone)))))T K V Eval).
*exact(Yf37 head w en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
address prior count tab key old rv Men Gen LiveW FrEn Reg ltac:(lia)T K V Eval).
Qed.
End Restore.
End QbWc.
Module QbWd.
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
Import QIx QbWc Qb4L Qp6 Qwc Qb6 Qqz Qar QY QpU QT QU QUT QBK Qjr QSK QaD QkZ QQ QaC QJ Qac Qjq QN Qy7 Qam Qay.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem YgOl {F} root(start s t:state 64 F)child:reached root start Ycs s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->Yj s child 160<>panSem.Word(n2w 0) ->evaluate(Ycs,s)=(None,t) ->exists(x u:state 64 F),reached root start YZq x/\Yl x=Yl s/\
evaluate(YZq,x)=(None,u) /\Yl t=Yl u.
Proof.
intros Site Kind Kid Flag Run;destruct failed_prefix_shape as(Sel&Snap&Err).
rewrite Sel in Run,Site.
assert(G:eval s YTn=Some(ValWord(n2w 1)))by(unfold YTn;cbn[eval];rewrite Kind;reflexivity).
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ s _ G))as At.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run;change(evaluate(YbO1,s)=(None,t))in Run.
rewrite Snap in Run,At;destruct(YdV _ _ _ _ _ _ Run)as(snap&u&Read&B& ->).
set(x:=set_var(strlit "csnap")snap s)in*.
assert(Sh:One=shape_of snap).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Read in Run;destruct(bool_decide _)eqn:SH;[exact(proj1(bool_decide_spec _)SH)|discriminate Run]. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s snap Read Sh))as Choice.
fold x in Choice;rewrite Err in B,Choice.
set(g:=Cmp Equal(Yk4 160)(panLang.Const(n2w 0)):exp 64)in*.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
assert(R:exists err,eval x(Yk4 160)=Some(ValWord err)).
{ unfold g in B;cbn[eval]in B;destruct(eval x(Yk4 160))as[[[w]| | ]|];try discriminate B;eexists;reflexivity. }
destruct R as(err&R).
assert(Kx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kid).
pose proof(Yme _ _ _ _(QU.Ybe x _ _(n2w 160)Kx)R)as V.
assert(NZ:err<>n2w 0)by(intro Z;subst;exact(Flag V)).
assert(Test:eval x g=Some(ValWord(n2w 0)))by(unfold g;cbn[eval];rewrite R;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite Test in B;exists x,u;split;[exact(YbNZ _ _ _ _ _ _ Choice Test)|repeat split;try exact B].
Qed.
Lemma YgOm {F} (s t:state 64 F)child:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->Yj s child 160<>panSem.Word(n2w 0) ->evaluate(Ycs,s)=(None,t) ->exists e w,Yl e=Yl s/\witer journal_guard journal_body e w/\Yl t=Yl w.
Proof.
intros M Kind Ch Fail Run.
destruct(YgOl _ s s t child(reached_root _ _)Kind Ch Fail Run)as(x&u&At&Fe&Body&End).
destruct(YbE _ _ _ _ _ Body Logic.I)as(vs&b&ls&rt&rv&z&_&L&B&_& ->).
assert(Fn:FLOOKUP Yh(strlit "state_restore")=Some([(strlit "snap",One)],(Yi guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(eq_trans(f_equal(@code _ _)Fe) (proj1 M))Fn L)as ->.
destruct(Y2h _ _ _ B)as(w&W&_& ->).
exists(set_locals ls(dec_clock x)),w;split;[|split;[exact W|]].
- exact Fe.
- exact End.
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem YgOn(x ep:state 64 F)child:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Ya x(strlit "kind")(n2w 2) ->Ya x(strlit "child")child ->Yj x child 160<>panSem.Word(n2w 0) ->evaluate(Ycs,x)=(None,ep) ->
(G ep/\Yb8 x ep bs tx msg fence first) /\Yka x ep/\YqX x ep bs tx msg/\Yfx x ep tx msg/\YIL x ep log.
Proof.
intros M Gx Lx Fit Before After Low Ord K Ch Fail Run.
destruct(YgOm x ep child M K Ch Fail Run)as(e&w&E&W&T).
exact(YgOk head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x ep e w M Gx Lx Fit Before After Low Ord E W T).
Qed.
End Restore.
End QbWd.
Module QoN.
Import Lia.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf Qbg QlL.
Import SourceSemantics.
Import QlL Qc8 Qch Qsa Qaj Qav Qai.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qu1 Qns Qiq Qcv QdY QlL QG QaX QJ Qaf Qab QQ QN QT FrameIterationWork QbZ QU QY Qad Qac Qde QaJ QZ Qdm Qbz Qbx Qcg Qa1 Qba QbG Qaj QbD QpK Qqa Qag Qcc QkA Qaa QaK.
Import QbO QbV QP1 Qyu Qa8 QaJu Qjo Qap QaF Qbl Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Ql9 QkA QZ Qac QQ QY Qaj QT QN QJ Qab Qaa Qaf Qb8n Qad QdY Qam QcR.
Import Qch.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QAP Qyu Qh4 QL5 Qc8 QJ Qaf Qaa Qau Qaj Qav Qba FrameIterationWork Qcg Qbx QiD Qiq Qcv Qns Qja QdY QlL Qwj QoR Qdm Qbz QbE Qmn Qkf QnJ Qac QQ Qab QN QT QaX Qcc Qkr QaK QaM QDm QY QU Qak QaF Qa1 Qah Qag QET.
Import alignment.
Import QaKA QjL Qap Qby QZ QbD Qad QDn QX0 QfZ QbG QtU Qiz Qmh Qb4 Qkr QL5 QjG QnZ Qrk.
Import Qc8 Qai Qch.
Import Lia.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY Qak QU QN QT QJ QtH QA1 Qawg Qt6 Qas.
Import alignment.
Import QQ Qawk Q0a Qcp QmF QnH Qme QcQ Qad QZ QaP QawU Qab Qa3 Qae QiN Qac Qp2 QbA Qa9 Qbh Qawq QIX QzO Qag Qxm QaH Ql7 QnQ QZW Ql5 QeH Qa7 QI9 QeQ Qax2 QIf QGS QaD QkZ Qax3.
Import QKm Qax4 Qawh QJa Qa0 ProtectedGlobal Qi6.
Import QKw Qds Qaf QaB QJ7 QI4 Qax5 Qaq.
Import QIm Qax7 QaxX Qaxc Qaxa Qax6 Qax8 QKU QHZ QCX Qaa QEX Qby Qap QDL QhF QDx QaR Qbf QaxR QaxZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QES QmI.
Import QN QQ SiteTracker QJ Qao QU QaI QtH QgU QA1 QaD Qad Qaw QeA Qbb QaZ Qi6 QdI QbB Qbe Qah QEY Qi5 Qjq Qj0 Qeq QtW Qd0 QcA QzJ QZ QlJ.
Import alignment.
Import Qcd QpB QfH QeA Qan Qsq QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS Qb5 Qby Qap QlP Qax Qbr QIS QN Qa6 Qbv QaD QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC Qds QKw QKm QKU QiN Qab QI4 Qxm.
Import QEY Qac Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QaH QeQ QjS QGl QLu QFF QIf Qp2.
Import QMU QOo Qbq QOR QO8 QLX QJ7 QIX QzO QIm QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu Qah QOY Ql5 Qo0 Qkt QaP QQf QPd Qd4 QaQ QcC QaW Quo QQj QBg QKR QsD Qd6 QQE Qjq QzE QNH QkZ QPx QNV QPg QQy QxL QSK Qayg QHZ QEX QDL QCX Qt6 Qaq QtH QZ QdY.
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
Import QaA Qgf Qar QT Qdz QSK QxL Qb4H QaD Qds QkZ QQ Qb8i QN QaQ Qcu Qqz Qb6 Qb4L Qac Qae Qjq QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import QaA Qb4L Qb8j Qqz Qb5 QxL Qxq QZ Qap Qb9 Qby Qaq Qae Qad.
Import alignment.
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
Import QaA QBg QMj QsD QLu Qsq Qbh QaI QaR QN Qaq Qas Qae QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QwT QaA QbF Qc0.
Import Qou Ql7 QCw Qkt QaI Qbh Qfh QbU QgH Qrj ProtectedGlobal Qag.
Import QVz QD0 QSl QcQ Qo0 Qcp Qap Qb9 QhF Qacr Qby QaxZ QaR Qxm QDL Qt6 QaxY QaQ QEX QCX QHZ Qawh QIm Qb0B QkZ QaD QaxR Qax5 QzO Q7y Qb8k Qb8l Qb8m Ql9 Qd6 Qgf Qb5 QkA.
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
Import QIx QbWc Qb4L Qp6 Qwc Qb6 Qqz Qar QY QpU QT QU QUT QBK Qjr QSK QaD QkZ QQ QaC QJ Qac Qjq QN Qy7 Qam Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ QbD QY Qe2 QdL Qrn QaF Qb4 QaK QJ Qaf Qaa QiT Qba Qcg Qat QaE Qa1 QbY Qbl QnZ QF9 Qac QaB Qay Qam QU QaA.
Import Qnz QaJ QiX QeF Qap QZ Qab Qpy QbZ FrameIterationWork Qje QaC QId Qah Qbk Qei.
Import Parameters.
Import QIl QoR QdE QdV QHQ Qrg Qwj Qtm Qce QaI Qk3 Qcl QaT QcP QbE Qbx Qrv Qao Qax QaX Qdm QPM Qcv QdM QpK Qbz Qiq QQh QhF QAJ QdY Qde QbZ QkA QDx Qew Qfw QdR Qns Qag Qcc Qqa QBK Qjr Qbf Qbg QlL.
Import SourceSemantics.
Import QlL Qsa Qaj Qav.
Import QSK QbWd Qc8 Qai Qch Qxc Qf9 QY.
Import Qlp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma YgOo {F}(mid ep:state 64 F)child:mapped mid ->YCY mid child ->Y3y mid child ->evaluate(epilogue_call,mid)=(None,ep) ->YCY ep child/\(forall a,w2n Yz<=w2n a ->memory ep a=memory mid a) /\Y3y ep child.
Proof.
intros M Seed Data Run;destruct(Y9Q mid ep(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- split;[exact(YTX mid ep child(f_equal(@memory _ _)Fr)(f_equal(@memaddrs _ _)Fr)(f_equal(@be _ _)Fr)Seed)|].
split;[intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Fr)|exact(Yf4E mid ep child Fr Data)].
- assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(Yf4F e w child Me(Yf4E mid e child Fe Data)
(YTX mid e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Seed)W)as(R&High&Dw).
split;[exact(YTX w ep child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)R)|].
split;[|exact(Yf4E w ep child Fw Dw)].
intros a Ha;exact(eq_trans(f_equal(fun z:state 64 F=>memory z a)Fw)(eq_trans(High a Ha)(f_equal(fun z:state 64 F=>memory z a)Fe))).
Qed.
 
Theorem YgOp input ctxt s0 k cut fin child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start cut ->reached QG.entry_call start Qcv.finish_body fin ->cut<=clock fin ->YF fin child ->YCY fin child/\(Yj fin child 160<>panSem.Word(n2w 0) ->Y3y fin child).
Proof.
intros D start(Live&Data&_)Fin Cut Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdEW start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
assert(Loop:reached driver head Yb7 pre).
{ clear - Prefix;induction Prefix as[|x y P' IH Enter I];[apply YaxJ|].
destruct(YeL x Enter)as(w&G&Nz&Cl);eapply reached_child;[exact IH|apply(while_next_run _ _ _ w None y G Nz Cl I(or_introl eq_refl))]. }
assert(Late:cut+1<=clock pre).
{ destruct(YeL pre On)as(w&G&Nz&Tick).
pose proof(YaE _ _ _ _(reached_child _ _ _ _ _ _(YdJ _ _ _ _ _ Route)Edge))as T;change(clock fin<=clock pre-1)in T;lia. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Head Loop))as Mp.
assert(Mi:mapped(dec_clock pre))by exact Mp.
destruct(YdEo _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact Mi).
assert(Ev:YF(dec_clock pre)child).
{ unfold YF in*;change(FLOOKUP(globals(Yl fin))(strlit "ev")=Some(ValWord child))in Active.
rewrite Fs,End in Active;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Active.
rewrite(Yar _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run)in Active.
change(FLOOKUP(globals(Yl mid))(strlit "ev")=Some(ValWord child))in Active;rewrite Mid in Active;exact Active. }
pose proof(Live head pre child Head Prefix On Late Ev)as Seed.
assert(Move:Y3y(dec_clock pre)child ->YCY fin child/\Y3y fin child).
{ intros L.
assert(S:YCY mid child)by exact(YTX(dec_clock pre)mid child(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
destruct(YgOo mid ep child Mm S(Yf4E _ _ child Mid L)Run)as(R&_&Le).
pose proof(eq_trans Fs End)as E.
exact(conj(YTX ep fin child(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)R)(Yf4E ep fin child E Le)). }
pose proof(Data head pre site fin child Head Prefix On Late Route Fs Fin Ev)as Give.
destruct(classic(YYY(dec_clock pre)))as[Clean|Dirty].
- pose proof(YdEp _ _ _(proj1 Mi)Route Fs Clean)as E.
split;[exact(YTX(dec_clock pre)fin child(f_equal(@memory _ _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Seed)|].
intros Fail;change(Yj(Yl fin)child 160<>panSem.Word(n2w 0))in Fail;rewrite E in Fail.
exact(proj2(Move(Give(or_intror Fail)))).
- destruct(Move(Give(or_introl Dirty)))as(R&L);exact(conj R(fun _=>L)).
Qed.
 
Theorem YgOq {F}(fin ready mid:state 64 F)child:mapped ready ->Yl ready=Yl fin ->Ya ready(strlit "kind")(n2w 2) ->Ya ready(strlit "child")child ->Yj ready child 160<>panSem.Word(n2w 0) ->YCY ready child ->
(Yj fin child 160<>panSem.Word(n2w 0) ->Y3y fin child) ->evaluate(Ycs,ready)=(None,mid) ->YCY mid child/\forall a,w2n Yz<=w2n a ->memory mid a=memory ready a.
Proof.
intros M Frame Kind Ch Fail Seed Data Run.
assert(L:Y3y ready child).
{ apply(Yf4E fin ready child Frame);apply Data.
change(Yj(Yl fin)child 160<>panSem.Word(n2w 0));rewrite<-Frame;exact Fail. }
destruct(YgOm ready mid child M Kind Ch Fail Run)as(e&w&Fe&W&Fw).
assert(Me:mapped e)by(change(mapped(Yl e));rewrite Fe;exact M).
destruct(Yf4F e w child Me(Yf4E ready e child Fe L)
(YTX ready e child(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)Seed)W)as(R&High&_).
split;[exact(YTX w mid child(f_equal(@memory _ _)Fw)(f_equal(@memaddrs _ _)Fw)(f_equal(@be _ _)Fw)R)|].
intros a Ha;exact(eq_trans(f_equal(fun z:state 64 F=>memory z a)Fw)(eq_trans(High a Ha)(f_equal(fun z:state 64 F=>memory z a)Fe))).
Qed.
Lemma YgOr input ctxt s0 k cut head pre site fin rec off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start cut ->reached QG.entry_call start driver head ->Qbx.driver_prefix head pre ->Yam Yap pre=true ->cut+1<=clock pre ->reached QG.entry_call start YU(dec_clock pre) ->follows_route Ywd YU(dec_clock pre)Yl8 site ->child_run Yl8 site Qcv.finish_body fin ->FLOOKUP(globals pre)(strlit "cur_cont")=Some(ValWord rec) ->~YYY(dec_clock pre) ->
(FLOOKUP(globals pre)(strlit "journal_n")<>Some(ValWord(n2w 0)) ->w2n Yz<=w2n(rec+n2w off)%w) ->Yj fin rec off=Yj(dec_clock pre)rec off.
Proof.
intros D start(Live&Restore&_)H P On Late At Route Edge Cur Dirty High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(YdEo _ site(proj1 Mi)Route)as(mid&ep&Step&Mid&Run&End).
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Mid;exact Mi).
assert(Fin:Yl fin=Yl site)by(inversion Edge;reflexivity).
change(Yj(Yl fin)rec off=Yj(Yl(dec_clock pre))rec off);rewrite Fin,End,<-Mid.
change(memory ep(rec+n2w off)%w=memory mid(rec+n2w off)%w).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
- pose proof(YdzI mid ep(proj1 Mm)Zero Run)as Eq.
change(Yj(Yl ep)rec off=Yj(Yl mid)rec off);now rewrite Eq.
- destruct(Yez input ctxt s0 k QG.entry_call YU(dec_clock pre)(strlit "ev")D At ltac:(cbn;auto))as(child&Ev).
pose proof(YdzJ _ _ _ Route Step)as AtMid.
assert(F:YF fin child).
{ unfold YF;change(FLOOKUP(globals(Yl fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(Yar _ _(proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm)eq_refl _ _ Run).
change(FLOOKUP(globals(Yl mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ At(YdJ _ _ _ _ _ Route))Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:YCY mid child)by exact(YTX(dec_clock pre)mid child(f_equal(@memory _ _)Mid)(f_equal(@memaddrs _ _)Mid)(f_equal(@be _ _)Mid)Seed).
apply(proj1(proj2(YgOo mid ep child Mm S(Yf4E _ _ child Mid(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))).
apply High.
intros J;apply Populated;change(FLOOKUP(globals(Yl mid))(strlit "journal_n")=Some(ValWord(n2w 0)));now rewrite Mid.
Qed.
Theorem YgOs input ctxt s0 k lower fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start lower ->Ye0j start ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Qcv.finish_body fin ->lower<=clock fin ->exists ev rec,YF fin ev/\FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\YH ev/\
YYL(Yaa(memory fin)rec 48)(Yaa(memory fin)rec 56)=true.
Proof.
intros D start Layout Records U P Site T.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YdEW start fin C Site)as(head&pre&call&AtHead&Prefix&On&Route&Edge&Fin).
assert(Loop:reached driver head Yb7 pre).
{ clear - Prefix;induction Prefix as[|a b P IH E S];[apply YaxJ|].
destruct(YeL a E)as(w&G&Nz&Tick);eapply reached_child;[exact IH|exact(while_next_run _ _ _ w None b G Nz Tick S(or_introl eq_refl))]. }
destruct(YeL pre On)as(w&G&Nz&Tick).
pose proof(Yn _ _ _ _ _ _ AtHead(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ _ G Nz Tick)))as Iter.
pose proof(reached_child _ _ _ _ _ _(YdJ _ _ _ _ _ Route)Edge)as Inside.
pose proof(YaE _ _ _ _ Inside)as Clock;change(clock fin<=clock pre-1)in Clock.
destruct(Records lower U P head pre AtHead Prefix On ltac:(lia))as(ev&rec&Ev&Cur&Fr&Lo&Gap&Valid).
pose proof(YP _ _ C _ _ Iter)as Ci.
assert(EvFin:YF fin ev)by exact(eq_trans(Ye0B _ _ _(or_introl eq_refl)Ci Inside)Ev).
assert(CurFin:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by exact(eq_trans(Ye0C _ _ Ci Inside)Cur).
assert(Keep:forall off,off<104 ->Yj fin rec off=Yj pre rec off).
{ intros off Small;destruct(classic(YYY(dec_clock pre)))as[Clean|Dirty].
- pose proof(YdEp(dec_clock pre)call fin Ci Route Fin Clean)as E.
change(Yj(Yl fin)rec off=Yj(Yl(dec_clock pre))rec off);now rewrite E.
- apply(YgOr input ctxt s0 k lower head pre call fin rec off D Layout AtHead Prefix On ltac:(lia)Iter Route Edge Cur Dirty).
intros _;change(w2n Yz)with scratchStart;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;split;[exact EvFin|split;[exact CurFin|split;[exact Fr|]]].
destruct Valid as[Root|Safe].
- destruct(YYr _ _ _ C Site CurFin)as(kind&Kind&NZ);rewrite(Keep 16 ltac:(lia)),Root in Kind;congruence.
- unfold Yaa in*;change(YYL(theWord(Yj fin rec 48))(theWord(Yj fin rec 56))=true).
now rewrite(Keep 48 ltac:(lia)),(Keep 56 ltac:(lia)).
Qed.
 
Theorem YgOt input ctxt s0 k cut fin ready mid child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygo start cut ->reached QG.entry_call start Qcv.finish_body fin ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->YH child ->reached Qcv.finish_body fin Ycs ready ->Yl ready=Yl fin ->Ya ready(strlit "child")child ->Ya ready(strlit "kind")(n2w 2) ->evaluate(Ycs,ready)=(None,mid) ->cut<=clock mid ->Yf49 ready mid rec child.
Proof.
intros D start Inputs Fin Active Cur LowRec Fc Stage Frame Ch Kind Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Fin Stage)as Visit.
pose proof(evaluate_clock _ _ _ _ Run)as T1;pose proof(YaE _ _ _ _ Stage)as T2.
destruct(YgOp input ctxt s0 k cut fin child D Inputs Fin ltac:(lia)Active)as(R&Data).
pose proof(YTX fin ready child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
destruct(classic(Yj ready child 160=panSem.Word(n2w 0)))as[Clean|Failed].
- exact(proj2(proj2 Inputs)fin ready mid child rec Fin Active Cur Stage Frame Ch Kind Clean Seed Run Time).
- destruct(YgOq fin ready mid child(path_mapped _ _ _ _ M Visit)Frame Kind Ch Failed Seed Data Run)as(Rm&High).
split;[exact Rm|split].
+intros a Up _;apply High;change(w2n Yz)with scratchStart;lia.
+assert(W:forall i,List.In i[64;192] ->memory mid(child+n2w i)%w=memory ready(child+n2w i)%w);
[|unfold spendable,Ybj,Yj;rewrite !W by(cbn;tauto);lia].
intros i I;apply High;change(w2n Yz)with scratchStart;pose proof Fc as(L&Roof&_);change(w2n child+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
Qed.
Theorem YgOu input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgJ start ->(forall fin child,reached QG.entry_call start Qcv.finish_body fin ->YF fin child ->YH child) ->
(forall fin,reached QG.entry_call start Qcv.finish_body fin ->exists rec,FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec) ->Ygo start 0 ->Yd7Z start.
Proof.
intros D start Sites Records Cursors Inputs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(proj1 M)as C.
destruct(YgD start M(Qav.Yae _ _ _ D)(YgE _ C Sites))as(U&P).
apply(YdET start C);intros s child At Ch.
destruct(YdEn start s child C At Ch)as(head&pre&site&fin&ready&mid&Head&Prefix&On&Route&Fs&Fin&Active&Stage&Frame&Child&Run&Mem&Dom&Byte).
destruct(YgOp input ctxt s0 k 0 fin child D Inputs Fin(N.le_0_l _)Active)as(R&Data).
pose proof(YTX fin ready child(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)R)as Seed.
apply(YTX mid s child Mem Dom Byte).
destruct(classic(Ya ready(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(YdEq ready mid Other Run)].
pose proof(Yn _ _ _ _ _ _ Fin Stage)as Visit.
pose proof(Records fin child Fin Active)as Fr.
destruct(Cursors fin Fin)as(rec&Cur&LowRec).
exact(proj1(YgOt input ctxt s0 k 0 fin ready mid child rec D Inputs Fin Active Cur LowRec Fr Stage Frame Child Kind Run(N.le_0_l _))).
Qed.
End QoN.
Module QbWe.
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
Import Qpk ProtectedGlobal Qmx Qfz.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw Qc8 Qch Qam Qml Qae QmO QbW Qab QDX QaL QU Qak QY Qc5.
Import Qah5 QaXH QQJ Qhi Qay Qbw Qa2 QaG QaX Qau QbT QMC.
Import alignment.
 
Theorem YgOv {F}(s pub:state 64 F)hp fp sp x:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->follows_route allocation_route Yas s YtQ pub ->w2n x+8<=w2n hp ->memory pub x=memory s x/\FLOOKUP(globals pub)(strlit "bo")=Some(ValWord hp) /\
exists top,Yo pub top/\w2n hp+88<=w2n top<=w2n Yz.
Proof.
intros Ms P O Route Low.
destruct Route as(q&a& [= <-] &Ea&q2&b& [= <-] &Eb&q3&c& [= <-] &Ec&q4&d& [= <-] &Ed&_& <-).
assert(Alloc:evaluate(YtE,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(Yp7,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a hp fp sp Ms P O Alloc)as(Bo&Pa&Oa&Gap).
assert(Ma:memory a=memory s).
{ clear Ea Eb Clear Bo Pa Oa Gap.
unfold YtE in Alloc;rewrite evaluate_eqn in Alloc;cbn[evaluate_body eval extra.OPT_MMAP]in Alloc.
rewrite(proj1 Ms)in Alloc;cbn[option.OPTION_BIND]in Alloc;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate Alloc|];rewrite fix_clock_evaluate in Alloc.
destruct(evaluate(pc,_))as[[r|]z]eqn:Bd;[destruct r|];try discriminate Alloc.
destruct(negb _);[discriminate Alloc|];destruct(is_valid_value _ _ _ _);[injection Alloc as<-|discriminate Alloc].
destruct(YzZ _ _ _ _(dec_clock s)z hp fp sp _(proj1 Ms)P O L Bd)as(_&_&_&_&Mem).
exact Mem. }
pose proof(YQ _ _ _ _ Alloc Ms)as Ma'.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
assert(Room:w2n hp+88<=dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 88)));lia).
assert(G:globals b=globals a)by(apply(Ycqv a b hp(proj1 Ma')Bo);[exact Al|exact Room|exact Clear]).
assert(Mb':forall y,w2n y+8<=w2n hp ->memory b y=memory a y).
{ intros y Y;destruct(YbE _ _ _ _ _ Clear Logic.I)as(vs&p&ls&sh&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Bo in Args;injection Args as<-.
destruct(Y48 a mid 88 hp p ls sh ret ltac:(vm_compute;reflexivity)eq_refl(proj1 Ma')Look Al Room Body)as(_&Keep).
apply Keep;left;lia. }
set(array:=Yab hp(n2w 88))in*.
assert(Pb:YaK b array fp sp)by(unfold YaK;rewrite G;exact Pa).
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Clear Ma')).
destruct(Yma[seq_second]Ycqw _ _ _ _ _ YtQ b c(proj2(proj2 block_array_path)) (proj1 Mb)Ec)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Run& ->).
destruct(Ycql b vs Args)as(n&Ntx& ->);set(top:=Yab array(YGQ n)).
rewrite(proj1 Mb)in L;destruct(YzZ _ _ _ _(dec_clock b)mid array fp sp val(proj1 Mb)Pb Oa L Run)as(-> &Space&Pm&Om&Mem).
assert(Gb:FLOOKUP(globals mid)(strlit "bo")=Some(ValWord hp)).
{ rewrite(Qa2.Ybx(strlit "bo")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock b))mid _(proj1 Mb)Run);change(globals(set_locals ls(dec_clock b)))with(globals b);rewrite G;exact Bo. }
set(bound:=set_var(strlit "txs")(ValWord array)(set_locals(locals b)mid))in*.
assert(Wrote:evaluate(Ycqj,bound)=(None,d))by(inversion Ed;subst;assumption).
assert(V:Ya bound(strlit "txs")array)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbK bound d _(loc "txs")_ array(YdC bound _ _ 24 Gb)V Wrote)as(D&Value&Keep).
destruct(Ybl _ _ _ _ Wrote)as(Ld&Gd).
split;[|split;[rewrite Gd;exact Gb|exists top;split;[unfold Yo;rewrite Gd;exact(proj1 Pm)|split;[unfold top;lia|exact(proj1(proj2 Om))]]]].
rewrite Keep;[|intro E;rewrite E in Low;rewrite Yq in Low by(pose proof(w2n_lt array);lia);lia].
change(memory mid x=memory s x);rewrite Mem;change(memory b x=memory s x);rewrite Mb' by exact Low;rewrite Ma;reflexivity.
Qed.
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
Import Qpk ProtectedGlobal Qmx Qfz.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw Qc8 Qch Qam Qml Qae QbT QmO QbW QaXH Qab QaX Qbw QDX QaG QaL QU Qak Qa2 QY Qc5 Qhi QMC Qqt Qah7 QOt QaXz QaP QaS Qdd Qd9 Qbp Qag Qgo Qbc Qa0 QZ Qdg Qah5 Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Import extra.
Import Qao Qcl Qax QbW QaXF QcP Qc5 QaB QMC QaX QmO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QbC QdP QaM Qa1 QDX Qdf Qmw QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QaX QbT QdS QcX.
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
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Import QTd QmO QDX QcV QaG QY Qak QaO Qag Qbc QJy QaXz QaS Qaa QaB Qdd QZ QaL Qah7 Qdm Qah Qay QaC Qlk Qah8 QaXI QaXJ QaP Qqt Qcw.
Local Opaque evaluate Yh guestAst.
Lemma YgOw {F}(p q:prog 64)(s t:state 64 F):descend declaration_tail p=Some q ->child_run p s q t ->memory t=memory s/\globals t=globals s.
Proof. intros Dq Run;destruct Run;cbn[descend]in Dq;try discriminate;split;reflexivity. Qed.
 
Theorem YgOx {F}(start en:state 64 F):mapped start ->reached QG.entry_call start YiU en ->exists u,reached QG.entry_call start Yoc u/\reached Yoc u YiU en/\
globals en=globals u/\memory en=memory u.
Proof.
intros M Site;destruct execute_entry_origins as(Decl&Parents&Calls).
destruct(Yf2 Ycr6 YlH Ycr7 Decl Parents QG.entry_call start en YiU(proj1 M)eq_refl eq_refl Site eq_refl)as(p&u&At&Edge& [Impossible|(f&args&ls&rt&Name&Actual& (vs&A&L&_) &E)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(YaU Ycr8(fun _=>true)Calls QG.entry_call start p u(proj1 M)eq_refl At)as Good.
destruct(Ycr9 p args Actual Good)as(-> & ->).
exists u;split;[exact At|split;[eapply reached_child;[apply reached_root|exact Edge]|subst en;split;reflexivity]].
Qed.
Example block_environment_checked:forallb(Qag.entry_ok(strlit "be")Yny)(functions guestAst)=true/\
keeps_key(strlit "be")Yny YiU=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem YXx {F}(start b:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YkM b ->lower<=clock b ->exists before,reached QG.entry_call start Yoc before/\reached Yoc before YkM b/\
FLOOKUP(globals b)(strlit "be")=FLOOKUP(globals before)(strlit "be") /\
forall x hp,Yo before hp ->w2n x+8<=w2n hp ->memory b x=memory before x/\FLOOKUP(globals b)(strlit "bo")=Some(ValWord hp).
Proof.
intros M B U P At Cut.
destruct array_to_beacon_checked as(Route&Scan).
destruct(YeG _ _ _ _ start b Route(proj1 M)At)as(pub&Pub&Path1).
pose proof(path_mapped _ _ _ _ M Pub)as Mp;pose proof(YdJ _ _ _ _ _ Path1)as R1.
pose proof(YaE _ _ _ _ R1)as T1.
destruct(YeG _ _ _ _ start pub block_array_path(proj1 M)Pub)as(s&Rs&Path2).
pose proof(YdJ _ _ _ _ _ Path2)as R2;pose proof(YaE _ _ _ _ R2)as T2.
assert(Arenas:Y8 s).
{ refine(YkO Yh2 start s Yas lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M B U P eq_refl Rs _).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- lia. }
destruct Arenas as(hs&fs&ss&Ps&Os).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YeG _ _ _ _ start s(proj1 count_read_path) (proj1 M)Rs)as(e0&Re&Path3).
pose proof(YdJ _ _ _ _ _ Path3)as R3.
assert(Me:memory s=memory e0/\globals s=globals e0).
{ destruct Path3 as(q1&u1&D1&E1&q2&u2&D2&E2& -> & ->).
destruct(YgOw _ _ _ _ D1 E1)as(Ma&Ga);destruct(YgOw _ _ _ _ D2 E2)as(Mb&Gb).
split;congruence. }
destruct(YgOx start e0 M Re)as(before&Rb&Edge&Gb&Mb).
exists before;split;[exact Rb|split;[exact(Yn _ _ _ _ _ _ Edge(Yn _ _ _ _ _ _ R3(Yn _ _ _ _ _ _ R2 R1)))|split]].
{ rewrite(proj2(Yal _ _(proj1 block_environment_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Re)) (proj2 block_environment_checked)
(Yn _ _ _ _ _ _ R3(Yn _ _ _ _ _ _ R2 R1)))),Gb;reflexivity. }
intros x hp Hp Low.
assert(Eh:hs=hp).
{ unfold Yo in Hp;pose proof(proj1 Ps)as H;rewrite(proj2 Me),Gb,Hp in H;injection H as ->;reflexivity. }
subst hs.
destruct(YgOv s pub hp fs ss x Ms Ps Os Path2 Low)as(Kpub&Bo&top&Top&Fit).
set(fr:=YiE x(memory pub x)).
assert(Own:forall a,cells fr a ->w2n a+8<=w2n hp+32)by(intros a ->;lia).
assert(Ready:Y90 pub hp(w2n hp+88)fr).
{ split;[exact Bo|split;[exists top;split;[exact Top|lia]|reflexivity]]. }
destruct(YdYx _ pub b hp fr Mp Own Ready(YtK _ _ _ _ _ pub b Route Scan(proj1 Mp)Path1))as(Bb&_&Cell).
split;[|exact Bb].
change(memory b x=memory pub x)in Cell;rewrite Cell,Kpub,(proj1 Me),Mb;reflexivity.
Qed.
End QbWe.
Module QbWf.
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
Lemma YgOy {F}(start st:state 64 F):code start=Yh ->reached QG.entry_call start YbxO st ->exists en si pl raw,reached QG.entry_call start Yf6 en/\Ya en(strlit "si")si/\Yj en si 0=panSem.Word pl/\Yj en pl 0=panSem.Word raw/\Ya st(strlit "raw")raw.
Proof.
intros Code At;destruct raw_header_route as(U&Frame&U2&F2).
destruct(YeG _ _ _ _ _ _ U2 Code At)as(atbyte&Byte&q&after& [= <-] &Edge&Rem).
destruct(YeG _ _ _ _ _ _ U Code Byte)as(en&Site&a1&u& [= <-] &E1&a2&v& [= <-] &E2&Tail).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(pl& ->);destruct(YKZ en(strlit "si")0 pl V)as(si&Si&Object)end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(Yg4 _ _ _ V)as(raw& ->);destruct(YKZ _(strlit "pl")0 raw V)as(pl2&Pl&Raw)end.
unfold Ya in Pl;cbn[locals set_var set_locals]in Pl;rewrite FLOOKUP_UPDATE in Pl;injection Pl as<-.
exists en,si,pl,raw;split;[exact Site|split;[exact Si|split;[exact Object|split;[exact Raw|]]]].
inversion Edge;subst;lazymatch goal with E:evaluate(Yb8w,atbyte)=(None,?st2)|-_=>unfold Ya;rewrite(Ymc YbxR YbxN byte_tail YbxO(strlit "raw")st2 st(proj2 U2)F2(eq_trans(evaluate_code_invariant _ _ _ _ E)(YP _ _ Code _ _ Byte))Rem),(Yb91 _ _ _ _ E)end.
lazymatch type of Tail with follows_route _ _ ?bound _ _=>rewrite(Ymc YbxQ YbxS YbxP(Seq Yb8w byte_tail) (strlit "raw")bound atbyte(proj2(proj2 U))Frame(YP _ _ Code _ _ Site)Tail);apply YaS end.
Qed.
End QbWf.
Module QbWg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qix QaNx Qdr Qd0 Qmd QT QU Qbz QoM Qnh Qax Qb0i Qb0h QZ QaL QaG Qbt QcA Qge Qco Qc4 QbL Qdx QcG QaM Qhg Qd9 QaX Qbw QaN QQ Qacp Qdg Qaw Qfl Qab Qai Qcw QaGK QbWf QdS QfR Qrh Qaf Qao QJ Qaa QN Qdd SiteTracker QG QN3 Qae QcV Qam QRv Qay Qau Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Definition hinv {F}(s:state 64 F)(hv:word 64)(V:word 64->word_lab 64):=mapped s/\Ya s(strlit "h")hv/\
(exists hp,Yo s hp/\w2n hv+40<=w2n hp/\w2n hp<=w2n Yz) /\
forall x,w2n hv+24<=w2n x ->w2n x+8<=w2n hv+40 ->memory s x=V x.
Lemma YgOz {F}(s t:state 64 F)hv V hp:hinv s hv V ->mapped t ->Ya t(strlit "h")hv ->Yo t hp ->w2n hv+40<=w2n hp ->w2n hp<=w2n Yz ->
(forall x,w2n x+8<=w2n hv+40 ->memory t x=memory s x) ->hinv t hv V.
Proof.
intros(_&_&_&W)Mt Ht P Lo Hi K;split;[exact Mt|split;[exact Ht|split;[exists hp;auto|]]].
intros x A B;rewrite K by lia;exact(W x A B).
Qed.
Definition YgP0(a:exp 64):=match Yyo(strlit "h")a with Some off=>(40<=?off)&&(off<=?4096)|None=>false end.
Lemma YgP1 {F} mk g(t s:state 64 F)a e q hv V:mk(Seq(panLang.Store a e)q)=false ->caller_path mk g t(Seq(panLang.Store a e)q)s ->hinv s hv V ->YgP0 a=true ->exists s',caller_path mk g t q s' /\hinv s' hv V/\locals s'=locals s.
Proof.
intros Nm Path I Ok;unfold YgP0 in Ok;destruct(Yyo _ a)as[off|]eqn:Off;[|discriminate Ok].
apply andb_true_iff in Ok as(R1&R2);apply N.leb_le in R1;apply N.leb_le in R2;assert(Rg:40<=off<=4096)by lia;pose proof I as(M&H& (hp&Hp&Lo&Hi) &W).
destruct(YxT _ _ _ _ _ _ Nm Path)as(s' &E&P').
destruct(Ybl _ _ _ _ E)as(L&G).
exists s';split;[exact P'|split;[|exact L]].
pose proof(Yae5 _ _ _ s hv Off H)as A.
assert(Ad:w2n(hv+n2w off)%w=w2n hv+off)by(apply Yq;change(w2n Yz)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(YgOz s s' hv V hp I(YQ _ _ _ _ E M));
[unfold Ya;rewrite L;exact H|unfold Yo;rewrite G;exact Hp|lia|lia|].
intros x X;exact(Yr6 s s' a e(hv+n2w off)%w(w2n hv+40)M A ltac:(lia)E x ltac:(lia)).
Qed.
Lemma YgP2 {F} mk g(t s:state 64 F)k sh e q hv V:mk(Dec k sh e q)=false ->caller_path mk g t(Dec k sh e q)s ->hinv s hv V ->k<>strlit "h" ->exists s',caller_path mk g t q s' /\hinv s' hv V/\forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk;pose proof I as(M&H& (hp&Hp&Lo&Hi) &W).
assert(Step:exists v,caller_path mk g t q(set_var k v s))by(inversion Path;subst;try congruence;eauto).
destruct Step as(v&P').
exists(set_var k v s);split;[exact P'|split;[|intros y Y;exact(YgA _ _ _ _(fun Q=>Y(eq_sym Q)))]].
apply(YgOz s(set_var k v s)hv V hp I M);[unfold Ya;rewrite YgA by exact Nk;exact H|exact Hp|lia|lia|intros;reflexivity].
Qed.
Lemma YgP3 {F} mk g(t s:state 64 F)c eid ex q hv V:mk(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)=false ->caller_path mk g t(Seq(If c(panLang.Raise eid ex)panLang.Skip)q)s ->hinv s hv V ->exists s',caller_path mk g t q s' /\hinv s' hv V/\locals s'=locals s.
Proof.
intros Nm Path I.
destruct(YxT _ _ _ _ _ _ Nm Path)as(s' &E&P').
exists s';split;[exact P'|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[vv|];[|discriminate E].
destruct vv as[wl| |];try discriminate E;destruct wl;try discriminate E.
destruct(negb _).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;exact(conj I eq_refl).
Qed.
Lemma YgP4 {F} mk g(t s:state 64 F)k sh f args q hv V:mk(DecCall k sh f args q)=false ->caller_path mk g t(DecCall k sh f args q)s ->hinv s hv V ->k<>strlit "h" ->f=strlit "alloc" \/f=strlit "block_rlp_length" ->exists s' hp,caller_path mk g t q s' /\hinv s' hv V/\(f=strlit "alloc" ->Ya s' k hp/\w2n hv+40<=w2n hp/\w2n hp<=w2n Yz) /\
forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y.
Proof.
intros Nm Path I Nk Ff;pose proof I as(M&H& (hp&Hp&Lo&Hi) &W).
destruct(YPw _ _ _ _ _ _ _ _ _ Nm Path)as(pc&ls&rt&val&z&Ent&Run&Edge&P').
eexists _,hp;split;[exact P'|cut(forall y,y<>k ->FLOOKUP(locals(set_var k val(set_locals(locals s)z)))y=FLOOKUP(locals s)y);
[intros Ly;cut(hinv(set_var k val(set_locals(locals s)z))hv V/\(f=strlit "alloc" ->Ya(set_var k val(set_locals(locals s)z))k hp/\w2n hv+40<=w2n hp/\w2n hp<=w2n Yz));
[intros(A1&A2);exact(conj A1(conj A2 Ly))|]|intros y Y;rewrite YgA by(intro Q;apply Y;exact(eq_sym Q));reflexivity]].
pose proof Ent as(vs&Args&Look&Tick).
destruct Ff as[->| ->].
- destruct(Yeg2 s z(strlit "alloc")args pc ls rt val hp eq_refl M Ent Run Hp Hi)as((top&Top&Grow&Cap) &Keep&_).
pose proof(tracked_return s z(strlit "alloc")args pc ls rt val hp(proj1 M)eq_refl Ent Run Hp)as ->.
split;[|intros _;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|split;[exact Lo|exact Hi]]].
apply(YgOz s _ hv V top I);
[exact(YQ _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))
|unfold Ya;rewrite YgA by exact Nk;exact H|exact Top|lia|exact Cap|intros x X;exact(Keep x ltac:(lia))].
- assert(Fn:FLOOKUP Yh(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(Yi guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(Yaj s _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YcUd(set_locals ls(dec_clock s))z hp val M Hp Hi Run)as(Hz&Keep).
split;[|intros Bad;discriminate Bad].
apply(YgOz s _ hv V hp I);
[exact(YQ _ _ _ _ Run(M:mapped(set_locals ls(dec_clock s))))
|unfold Ya;rewrite YgA by exact Nk;exact H|exact Hz|lia|exact Hi|intros x X;exact(Keep x ltac:(lia))].
Qed.
Lemma YgP5 {F} mk g(t s:state 64 F)o k n q hv V z:mk(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)=false ->caller_path mk g t(Seq(panLang.Call o(strlit "memzero")[Var Local k;panLang.Const n])q)s ->hinv s hv V ->o=Some(None,None) ->Ya s k z ->w2n hv+40<=w2n z ->w2n z<=w2n Yz ->w2n n<=4096 ->exists s',caller_path mk g t q s' /\hinv s' hv V/\locals s'=locals s.
Proof.
intros Nm Path I ->Kz Zlo Zhi Nb;pose proof I as(M&H& (hp&Hp&Lo&Hi) &W).
destruct(YxT _ _ _ _ _ _ Nm Path)as(s' &E&P').
exists s';split;[exact P'|].
pose proof E as E';destruct(YbE _ _ _ _ _ E' Logic.I)as(vs&b&ls&rt&val&u&Args&Look&Run&_& ->).
split;[|reflexivity].
cbn[extra.OPT_MMAP eval]in Args;rewrite Kz in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),YWO in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Gl:globals u=globals s)by exact(YbS1 entry u _(proj1 M)Run).
apply(YgOz s _ hv V hp I);[exact(YQ _ _ _ _ Run(M:mapped entry))|exact H|unfold Yo;cbn[globals set_locals];rewrite Gl;exact Hp|lia|lia|].
intros x X.
assert(N1:w2n n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(N2:w2n z+w2n n<=dimword 64)by(change(dimword 64)with 18446744073709551616;change(w2n Yz)with 2952790016 in Zhi;lia).
assert(N3:w2n x+8<=w2n z \/w2n z+w2n n<=w2n x)by lia.
assert(Dz:Ya entry(strlit "dst")z)by reflexivity.
assert(Nz:Ya entry(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;reflexivity).
pose proof(YdBy entry z(w2n n)x Dz Nz N1 N2 N3)as Sep.
exact(Yg3(Yi guestFn_memzero)entry x(proj1 M)Sep(_,entry)(reached_root _ _)eq_refl _ _ Run).
Qed.
Definition YgP6(p:prog 64):=match p with|Seq(panLang.Call _ f(panLang.Load _(Op _[Var Local x;panLang.Const c])::_))_=>bool_decide(f=strlit "build_mpt_indexed") &&bool_decide(x=strlit "pl") &&(w2n c=?32)
|_=>false end.
Definition YgP7:=match YbxO with Seq _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YgP8:=Eval vm_compute in YgP7.
Example field_stores_shape:YgP7=YgP8.
Proof. vm_compute;reflexivity. Qed.
Lemma YgP9 {F} mk g(t s:state 64 F)p:caller_path mk g t p s ->mk p=true ->t=s.
Proof. intros P M;inversion P;subst;congruence. Qed.
Definition kept {F}(s:state 64 F)(hv:word 64)(ks:list varname):=List.Forall(fun k=>exists w,Ya s k w/\w2n hv+40<=w2n w/\w2n w<=w2n Yz)ks.
Lemma kept_same {F}(s s':state 64 F)hv ks:locals s'=locals s ->kept s hv ks ->kept s' hv ks.
Proof. intros L K;eapply List.Forall_impl;[|exact K];intros k(w&Hw&B);exists w;split;[unfold Ya;rewrite L;exact Hw|exact B]. Qed.
Lemma YgPA {F}(s s':state 64 F)hv ks k:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->memb k ks=false ->kept s hv ks ->kept s' hv ks.
Proof.
intros L Nm K;apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(w&Hw&B).
exists w;split;[|exact B];unfold Ya;rewrite L;[exact Hw|].
intros ->;unfold memb in Nm;assert(T:existsb(fun x=>bool_decide(k=x))ks=true)by(apply existsb_exists;exists k;split;[exact Y|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
Lemma YgPB {F}(s s':state 64 F)hv ks k w:(forall y,y<>k ->FLOOKUP(locals s')y=FLOOKUP(locals s)y) ->Ya s' k w ->w2n hv+40<=w2n w ->w2n w<=w2n Yz ->kept s hv ks ->kept s' hv(k::ks).
Proof.
intros L Hw Lo Hi K;constructor;[exists w;auto|].
apply List.Forall_forall;intros y Y;pose proof(proj1(List.Forall_forall _ _)K y Y)as(v&Hv&B).
destruct(decide(y=k))as[->|Ne];[exists w;auto|exists v;split;[unfold Ya;rewrite L by exact Ne;exact Hv|exact B]].
Qed.
Ltac hdr_walk_step P I K:=lazymatch type of P with caller_path ?mk ?g ?t ?p ?st=>lazymatch p with|Seq(panLang.Store ?a ?e)?q=>let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(YgP1 mk g t st a e q _ _ eq_refl P I ltac:(vm_compute;reflexivity))as(s' &P' &I' &L');pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K'
|Dec ?k ?sh ?e ?q=>let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(YgP2 mk g t st k sh e q _ _ eq_refl P I ltac:(discriminate))as(s' &P' &I' &L');pose proof(fun Hm=>YgPA _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K'
|Seq(If ?c(panLang.Raise ?eid ?ex)panLang.Skip)?q=>let s':=fresh "s" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(YgP3 mk g t st c eid ex q _ _ eq_refl P I)as(s' &P' &I' &L');pose proof(kept_same _ _ _ _ L' K)as K';clear P I K L';hdr_walk_step P' I' K'
|DecCall ?k ?sh ?f ?args(Seq(panLang.Call ?o(strlit "memzero")[Var Local ?k2;panLang.Const ?n])?q)=>let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in
let s2:=fresh "s" in let P2:=fresh "P" in let I2:=fresh "I" in let L2:=fresh "L" in let K1:=fresh "K" in let K2:=fresh "K" in
destruct(YgP4 mk g t st k sh f args _ _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' &z&P' &I' &A&L');destruct(A eq_refl)as(Kz&Zlo&Zhi);pose proof(YgPB _ _ _ _ k z L' Kz Zlo Zhi K)as K1;clear A P I K L';destruct(YgP5 mk g t s' o k2 n q _ _ z eq_refl P' I' eq_refl Kz Zlo Zhi ltac:(vm_compute;discriminate))as(s2&P2&I2&L2);pose proof(kept_same _ _ _ _ L2 K1)as K2;clear P' I' K1 L2 Kz Zlo Zhi;hdr_walk_step P2 I2 K2|DecCall ?k ?sh(strlit "alloc")?args ?q=>let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let A:=fresh "A" in let L':=fresh "L" in let K':=fresh "K" in
destruct(YgP4 mk g t st k sh(strlit "alloc")args q _ _ eq_refl P I ltac:(discriminate)(or_introl eq_refl))as(s' &z&P' &I' &A&L');destruct(A eq_refl)as(Kz&Zlo&Zhi);pose proof(YgPB _ _ _ _ k z L' Kz Zlo Zhi K)as K';clear A P I K L' Kz Zlo Zhi;hdr_walk_step P' I' K'
|DecCall ?k ?sh ?f ?args ?q=>let s':=fresh "s" in let z:=fresh "z" in let P':=fresh "P" in let I':=fresh "I" in let L':=fresh "L" in let K':=fresh "K" in
destruct(YgP4 mk g t st k sh f args q _ _ eq_refl P I ltac:(discriminate)(or_intror eq_refl))as(s' &z&P' &I' &_&L');pose proof(fun Hm=>YgPA _ _ _ _ k L' Hm K)as K';specialize(K' ltac:(vm_compute;reflexivity));clear P I K L';hdr_walk_step P' I' K'
|_=>rewrite(YgP9 _ _ _ _ _ P ltac:(vm_compute;reflexivity));exact(conj I K)end end.
Theorem YgPC {F}(t s:state 64 F)hv V:caller_path YgP6 indexed_transactions t YgP7 s ->hinv s hv V ->hinv t hv V/\kept t hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"].
Proof.
intros P I;rewrite field_stores_shape in P;unfold YgP8 in P.
assert(K:kept s hv[])by constructor.
hdr_walk_step P I K.
Qed.
Definition site_mark(p:prog 64):=match p with Seq(panLang.Store a v)_=>match Yyo(strlit "h")a,Yyo(strlit "raw")v with Some 24,Some 32=>true|_,_=>false end|_=>false end.
Definition YgPD:=match find_binding(strlit "h")Yf6 with Some b=>b|None=>panLang.Skip end.
Definition YgPE:=match YgPD with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YgPF:=spine_route YgP6 YbxO.
Definition YgPG:=spine_route Yb8v YgPD.
Example header_routes:unique_route YgPF YgP6 YbxO indexed_transactions/\
spine_check YgPF YgP6 YgP6 YbxO=true/\
unique_route YgPG YbxS YgPD(Seq Yb8w byte_tail) /\
slot_route(strlit "h")(List.tl YgPG)YgPE=true/\
unique_route(List.tl YgPG)YbxS YgPE(Seq Yb8w byte_tail) /\
slot_route(strlit "h")YbxR byte_tail=true/\
YgPD=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]YgPE/\
List.hd seq_first YgPG=binding_tail/\
YbxO=Seq(panLang.Store(increment(strlit "h")(n2w 24))(increment(strlit "raw")(n2w 32)))
(Seq(panLang.Store(increment(strlit "h")(n2w 32))(increment(strlit "raw")(n2w 52)))YgP7) /\
YjY[]YgPE=true/\Yhm YgPE=true/\
excludes_site Yl1 YEi YgPE=true/\
forallb(YaG site_mark QcG.writer_family)(functions guestAst)=true/\
site_mark YbxO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YgPH(p:prog 64):=match p with|DecCall k One f[panLang.Const w]_=>bool_decide(k=strlit "h") &&bool_decide(f=strlit "alloc") &&(w2n w=?248)
|_=>false end.
Example header_alloc_closed:forallb(YaG YgPH Yl4)(functions guestAst)=true/\
forallb(YaG YgPH Yjn)(functions guestAst)=true/\YgPH YgPD=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgPI {F}(start a0:state 64 F)lower hp:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YgPD a0 ->lower<=clock a0 ->Yo a0 hp ->w2n hp<=w2n Yz.
Proof.
intros M B U P At Cut Ptr.
destruct header_alloc_closed as(C&I&Mk).
assert(A:Y8 a0).
{ refine(YkO YgPH start a0 YgPD lower C I eq_refl eq_refl _ _ _ M B U P Mk At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h&fp&sp& (H&_) &_&Lim&_).
unfold Yo in Ptr;rewrite Ptr in H;injection H as<-;exact Lim.
Qed.
 
Theorem YgPJ {F}(start pre:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock pre ->reached QG.entry_call start indexed_transactions pre ->exists st hv raw,reached QG.entry_call start YbxO st/\Ya st(strlit "raw")raw/\
Ya st(strlit "h")hv/\Ya pre(strlit "h")hv/\
memory pre(hv+n2w 24)%w=panSem.Word(raw+n2w 32)%w/\memory pre(hv+n2w 32)%w=panSem.Word(raw+n2w 52)%w/\
kept pre hv[strlit "bh";strlit "rh";strlit "wr";strlit "z8";strlit "txr"] /\
exists hp,Yo pre hp/\w2n hv+40<=w2n hp/\w2n hp<=w2n Yz.
Proof.
intros M B U Sv Tpre Rpre.
destruct header_routes as(U1&S1&U2&Sl2&U2r&Sl3&Hb&Hd&Hs&Marks&Pure&NoMem&Excl&Obs).
destruct raw_header_route as(_&_&Ub&_).
destruct output_floor_checks as(_&Closed&_).
destruct(YeG _ _ _ _ start pre U1(proj1 M)Rpre)as(st&Rst&Route).
pose proof(path_mapped _ _ _ _ M Rst)as Mst.
pose proof(YtK _ _ _ _ _ st pre U1 S1(proj1 Mst)Route)as Lp.
 
destruct(YeG _ _ _ _ start st Ub(proj1 M)Rst)as(atb&Rb&Route2).
pose proof(YdJ _ _ _ _ _ Route2)as R2.
destruct Route2 as(q1&aft& [= <-] &Eb&Rest2).
destruct(YeG _ _ _ _ start atb U2(proj1 M)Rb)as(a0&Ra0&Route3).
pose proof(YdJ _ _ _ _ _ Route3)as R3.
assert(Ta0:lower<=clock a0)by(pose proof(YaE _ _ _ _(Yn _ _ _ _ _ _ R3(Yn _ _ _ _ _ _ R2(cut_path_reaches _ _ _ _ _ Lp))));lia).
assert(Ar:YgPG=binding_tail::List.tl YgPG)by(vm_compute;reflexivity).
rewrite Ar in Route3,U2;destruct Route3 as(q0&b0&D0&Edge0&Rest3).
rewrite Hb in D0,Edge0,U2;cbn[descend]in D0;injection D0 as<-.
pose proof(YP _ _(proj1 M)_ _ Ra0)as C0.
destruct(Yma _ _ _ _ _ _ _ _ a0 b0 U2 C0 Edge0)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite C0,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st0)=_=>destruct(YdU st0 z _ ret C0 eq_refl Call)as(p&Ptr&Space&Lim& -> &Mem&G)end.
change(Yo a0 p)in Ptr.
assert(Ma0:mapped a0)by exact(path_mapped _ _ _ _ M Ra0).
pose proof(YgPI start a0 lower p M B U Sv Ra0 ltac:(lia)Ptr)as Pl.
specialize(Space Pl).
set(b0:=set_var(strlit "h")(ValWord p)(set_locals(locals a0)z))in*.
 
assert(Hb0:Ya b0(strlit "h")p)by(unfold b0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]).
pose proof(Ymc _ _ _ _(strlit "h")b0 atb U2r Sl2(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _ Ra0 Edge0))Rest3)as K1.
inversion Eb;subst;match goal with E:evaluate(Yb8w,atb)=(None,?a2)|- _=>pose proof(Yb91 _ _ _ _ E)as K2;pose proof(Ymc YbxR YbxN byte_tail YbxO(strlit "h")a2 st(proj2 Ub)Sl3(eq_trans(evaluate_code_invariant _ _ _ _ E)(YP _ _(proj1 M)_ _ Rb))Rest2)as K3 end.
assert(Hst:Ya st(strlit "h")p)by(unfold Ya in*;rewrite K3,K2,K1;exact Hb0).
 
pose proof(reached_child _ _ _ _ _ _ Ra0 Edge0)as Rb0.
pose proof(YP _ _(proj1 M)_ _ Rb0)as Cb0.
assert(NoInit:forall q st0 args,reached YgPE b0 q st0 ->YN q(strlit "mem_init")args ->False).
{ intros q st0 args R Here;pose proof(YaU _ _ Closed _ _ _ _ Cb0 NoMem R)as Absent.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Absent. }
change(w2n(n2w 248:word 64))with 248 in Space.
assert(Fb:YjJ(Yky(w2n p+248))b0).
{ exists(Yab p(n2w 248));split;[unfold b0;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]|lia]. }
assert(Rs:reached YgPE b0 YbxO st).
{ exact(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Rest3)R2). }
destruct(Ynf YgPE b0(w2n p+248)Cb0 NoInit site_mark Excl Marks Pure Fb YbxO st Rs Obs)as(hs&Hs0&Lhs&Uhs).
 
rewrite Hs in Lp.
pose proof(fun H=>YxT _ _ _ _ _ _ H Lp)as X1;specialize(X1 eq_refl);destruct X1 as(st1&E1&Lp1).
pose proof(fun H=>YxT _ _ _ _ _ _ H Lp1)as X2;specialize(X2 eq_refl);destruct X2 as(st2&E2&Lp2).
destruct(YgOy start st(proj1 M)Rst)as(en&si&pl&raw&_&_&_&_&Raw).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ Hst)(Ybe _ _ _ _ Raw)E1)as(_&W1&K1').
destruct(Ybl _ _ _ _ E1)as(L1&G1).
assert(Hst1:Ya st1(strlit "h")p)by(unfold Ya;rewrite L1;exact Hst).
assert(Raw1:Ya st1(strlit "raw")raw)by(unfold Ya;rewrite L1;exact Raw).
destruct(YbK _ _ _ _ _ _(Ybe _ _ _ _ Hst1)(Ybe _ _ _ _ Raw1)E2)as(_&W2&K2').
destruct(Ybl _ _ _ _ E2)as(L2&G2).
assert(Off24:w2n(p+n2w 24)%w=w2n p+24)by(apply Yq;change(w2n Yz)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Off32:w2n(p+n2w 32)%w=w2n p+32)by(apply Yq;change(w2n Yz)with 2952790016 in Pl;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:(p+n2w 24)%w<>(p+n2w 32)%w)by(intro Q;apply(f_equal(@w2n 64))in Q;lia).
assert(I2:hinv st2 p(memory st2)).
{ split;[exact(YQ _ _ _ _ E2(YQ _ _ _ _ E1 Mst))|split;[unfold Ya;rewrite L2;exact Hst1|split;[|intros;reflexivity]]].
exists hs;split;[unfold Yo;rewrite G2,G1;exact Hs0|split;[lia|exact Uhs]]. }
pose proof(YgPC pre st2 p(memory st2)Lp2 I2)as((_&Hpre&Floor&Words) &Kp).
exists st,p,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hpre|split;[|split;[|split;[exact Kp|exact Floor]]]]]]].
- rewrite(Words(p+n2w 24)%w ltac:(lia)ltac:(lia)),K2' by exact Ne;exact W1.
- rewrite(Words(p+n2w 32)%w ltac:(lia)ltac:(lia));exact W2.
Qed.
 
Fixpoint has_index_site(p:prog 64):bool:=YgP6 p||match p with|Seq a b|If _ a b=>has_index_site a||has_index_site b|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_index_site b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>has_index_site b|_=>false end.
Definition YgPK:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_index_site(fst(snd(snd d))))(functions guestAst))).
Definition YgPL f:=negb(memb f YgPK).
Example index_free_checks:forallb(YaG YgP6 YgPL)(functions guestAst)=true/\
forallb(YaG no_mark YgPL)(functions guestAst)=true/\
excludes_site no_mark YgPL YOP=true/\
keeps_local(strlit "h")YOP&&nobind(strlit "h")YOP=true/\
YgP6 indexed_transactions=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgPM {F}(p pre:state 64 F):code p=Yh ->reached YOP p indexed_transactions pre ->FLOOKUP(locals pre)(strlit "h")=FLOOKUP(locals p)(strlit "h").
Proof.
destruct index_free_checks as(Ex&Calls&Root&Keep&Mk).
intros C R;destruct(YNo _ _ _ _ R)as[Lr|(q&s&f&args&b&ls&rt&Rq&Here&Enter&Lb)].
- exact(YiR _ _ _ _ _ Keep Lr).
- exfalso.
assert(Cq:excludes_site no_mark YgPL q=true).
{ clear -Rq C Root Calls;induction Rq;[exact Root|].
exact(YDu no_mark YgPL Calls _ _ _ _(YP _ _ C _ _ Rq)H IHRq). }
assert(Fr:YgPL f=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[excludes_site no_mark negb andb]in Cq;try(apply andb_true_iff in Cq;tauto).
destruct o as[[dst[[tag[k hh]]|]]|];try exact Cq;apply andb_true_iff in Cq;tauto. }
pose proof(YP _ _ C _ _ Rq)as Cs.
pose proof(Yer YgP6 YgPL Ex s f args b ls rt Cs Enter Fr)as Eb.
pose proof(YaU YgP6 YgPL Ex b(set_locals ls(dec_clock s))_ _ Cs Eb(Yac _ _ _ _ Lb))as No.
congruence.
Qed.
End QbWg.
Module QbWh.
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
Import lemmas.
Import extra.
Import QU Qav QbWg Qan QZ Qaj Qgm QaYr QaXA QaXD Qg4 Qhl QaYo QgL QgD Qhg Qg0 QdD QQ Qab Qai QaGK Qhn QdS Qg6 QfW Qe8 Qaf QJ QaV Qah QaS QaYp QaX9 QaX8 QajC Qho QaYy Qaa QN QG QeV QcE Qae QaYw QfY Qay Qad Qcn Qfl QbL Qco QfE Qax.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Lemma kept_word {F}(s:state 64 F)hv ks k:kept s hv ks ->List.In k ks ->exists w,Ya s k w/\w2n hv+40<=w2n w/\w2n w<=w2n Yz.
Proof. intros K I;exact(proj1(List.Forall_forall _ _)K k I). Qed.
Example request_tail_shape:after_request_encoding=Seq(panLang.Call(Some(None,None))(strlit "compute_requests_hash")[RField 0(Var Local(strlit "reqs"));RField 1(Var Local(strlit "reqs"));Var Local(strlit "rh")])
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 64)]);panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 72)]);Var Local(strlit "bh")])
(panLang.Return(Var Local(strlit "h")))).
Proof. vm_compute;reflexivity. Qed.
Lemma YgPN {F} f args q(s t:state 64 F)r:evaluate(Seq(panLang.Call(Some(None,None))f args)q,s)=(r,t) ->normal_or_return r ->exists u,locals u=locals s/\evaluate(q,u)=(r,t).
Proof.
intros E N;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(None,None))f args,s))as[r1 u1]eqn:E1.
destruct r1 as[r1|].
- injection E as<- <-.
destruct(YbE _ _ _ _ _ E1 N)as(vs&p&ls&rt&v&u&_&_&_&Bad&_);discriminate Bad.
- destruct(YbE _ _ _ _ _ E1 Logic.I)as(vs&p&ls&rt&v&u&_&_&_&_& ->).
exists(set_locals(locals s)u);split;[reflexivity|exact E].
Qed.
Lemma YgPO {F}(u t:state 64 F)ret hv:Ya u(strlit "h")hv ->evaluate(after_request_encoding,u)=(Some(panSem.Return ret),t) ->ret=ValWord hv.
Proof.
intros H E;rewrite request_tail_shape in E.
destruct(YgPN _ _ _ _ _ _ E Logic.I)as(u1&L1&E1).
destruct(YgPN _ _ _ _ _ _ E1 Logic.I)as(u2&L2&E2).
rewrite evaluate_eqn in E2;cbn[evaluate_body eval]in E2.
assert(H2:FLOOKUP(locals u2)(strlit "h")=Some(ValWord hv))by(rewrite L2,L1;exact H).
rewrite H2 in E2;destruct(_<=? _)%N in E2;[injection E2 as<- _;reflexivity|discriminate E2].
Qed.
Example request_tail_floor_checks:YjY[]after_request_encoding=true/\Yhm after_request_encoding=true/\
excludes_site Yl1 Ymb after_request_encoding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgPP input ctxt s0 k en fin hdr si pl arr n ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yf6 en ->Yo en hdr ->w2n hdr<=w2n Yz ->YcA en hdr ->Ya en(strlit "si")si ->memory en si=Word pl ->w2n YG<=w2n pl ->w2n pl+48<=w2n hdr ->memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n YG<=w2n arr/\YxL start hdr arr) ->w2n arr+16*n<=w2n hdr ->YoF en arr hdr n ->
(forall x,FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord x) ->w2n x+16<=w2n si) ->w2n si+96<=w2n pl ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yf6,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->ret=ValWord hdr/\exists st raw,reached QG.entry_call start YbxO st/\Ya st(strlit "raw")raw/\
Ya st(strlit "h")hdr/\memory fin(hdr+n2w 24)%w=Word(raw+n2w 32)%w/\YaJ(w2n hdr+40)(globals fin).
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Ord Room V Keys Gap Prior Saved Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YcUE start en M B Site)as Layout.
destruct(Ycdc en fin ret hdr _ _ Me Hp Cap Table Layout Run)as(p&z&At&Tail&Key&Row&Mem1).
pose proof(YcUB en p(w2n hdr)(proj1 Me)ltac:(exists hdr;split;[exact Hp|lia])At)as Floor.
destruct(Ycdd p z hdr ret(path_mapped _ _ _ _ Me At)Key Cap Row Floor Tail)as(pre&last&size&Next&End&Actual&Small&Credit&T&Mem2).
pose proof(Yn _ _ _ _ _ _ At Next)as To;pose proof(Yn _ _ _ _ _ _ Site To)as Here.
destruct(YccM en fin pre hdr ret Me Hp Cap Run To)as(dst&Dest&Low&Fit).
destruct(Ycdb en fin pre hdr ret Me Hp Cap Run To)as(wd&W&L&Bw).
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory pre a=memory en a)by(intros;rewrite Mem2 by assumption;apply Mem1;assumption).
pose proof(YceL en pre si pl Me Si Obj To)as Pl.
assert(A:memory pre(pl+n2w 32)%w=Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
destruct(Ycg7 pre last pl arr n ret Pl A N End)as(ReadA&ReadN).
destruct Credit as(mark&HpM&Grow);assert(Vpre:YoF pre arr mark n).
{ intros j J;destruct(V j J)as(ptr&len&Pj&Lj&Range&Nz);exists ptr,len;unfold YpY in*.
destruct(Ord ltac:(lia))as(Base&_);rewrite !Keep by(rewrite Yq;pose proof(w2n_lt hdr);lia).
exact(conj Pj(conj Lj(conj(Ycg0 hdr mark ptr len ltac:(lia)Range)Nz))). }
pose proof(YaO _ _ _ _ To)as Cut;rewrite Run,End in Cut;cbn[snd]in Cut.
 
destruct(YgPJ start pre lower M B Prior Saved ltac:(pose proof(evaluate_clock _ _ _ _ End);lia)Here)as(st&hv&raw&Rst&Raw&Hst&Hpre&W24&W32&Kp&hp&Hhp&HpLo&HpHi).
pose proof(YgPM p pre(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Site At))Next)as Hk.
unfold Ya in Hpre,Key;rewrite Hk,Key in Hpre;injection Hpre as<-.
destruct(kept_word _ _ _(strlit "txr")Kp ltac:(cbn;tauto))as(txr&Ht&TxLo&_).
unfold Ya in Ht,Dest;rewrite Dest in Ht;injection Ht as<-.
destruct(kept_word _ _ _(strlit "wr")Kp ltac:(cbn;tauto))as(wr&Hw&WrLo&_).
unfold Ya in Hw,W;rewrite W in Hw;injection Hw as<-.
set(top:=(hdr+n2w 40)%w).
assert(Top:w2n top=w2n hdr+40)by(apply Yq;change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot8:(hdr+n2w 24+n2w 8)%w=(hdr+n2w 32)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Tp:YcA pre top).
{ exact(Yqk pre pre hdr top T ltac:(lia)eq_refl eq_refl(fun _ _ _=>eq_refl)). }
assert(Ap:YaJ(w2n top)(globals pre))by(exists hp;split;[exact Hhp|lia]).
assert(OrdA:0<n ->YxL start top arr).
{ intros Pos;destruct(Ord Pos)as(_& [Le|Kx]);[lia|right;exact Kx]. }
assert(OrdS:YxL start top(hdr+n2w 24)%w).
{ right;intros x X;pose proof(Keys x X);lia. }
assert(Pair:YJP pre(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w)by(split;[exact W24|rewrite Slot8;exact W32]).
destruct(YcyK input ctxt s0 k pre last top dst wd arr n mark ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w
D Here End Ap Tp Dest ltac:(lia)Fit W HpM ReadA ReadN OrdA Bound ltac:(lia)Vpre Prior Saved OrdS ltac:(lia)ltac:(lia)Pair ltac:(lia))as(b&Path&Rest&Out&CreditB&Loc&Tab&PairB).
pose proof(Yn _ _ _ _ _ _ Here Path)as Hb.
destruct(YcyM input ctxt s0 k b last top wd ret lower(hdr+n2w 24)%w(raw+n2w 32)%w(raw+n2w 52)%w
D Hb CreditB Out ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)Tab Prior Saved OrdS ltac:(lia)ltac:(lia)PairB Rest ltac:(lia))as(u&last' &More&Finish&Fl&Pu).
pose proof(Yn _ _ _ _ _ _ To(Yn _ _ _ _ _ _ Path More))as PB.
pose proof(Yn _ _ _ _ _ _ Site PB)as Bs.
destruct(Ycy2 u last' top ret(path_mapped _ _ _ _ M Bs)Fl Finish)as(base&hp2&m&u2&lastu&HitU&U&SmallN&Reqs&Hu&LowBase&Space&Prefix&Lk&Keep2).
pose proof(Yn _ _ _ _ _ _ Bs HitU)as Us.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Path More)HitU)as PU.
pose proof(YcqI pre u2(path_mapped _ _ _ _ Me To)PU)as Slots.
destruct(YcqQ true en fin pre hdr ret Me Hp Cap Run To)as(rh&R&RL&RF).
destruct(YcqQ false en fin pre hdr ret Me Hp Cap Run To)as(bh&BH&BL&BF).
destruct(kept_word _ _ _(strlit "rh")Kp ltac:(cbn;tauto))as(rh' &Hr' &RhLo&_).
unfold Ya in Hr',R;cbn[YcqL]in R;rewrite R in Hr';injection Hr' as<-.
destruct(kept_word _ _ _(strlit "bh")Kp ltac:(cbn;tauto))as(bh' &Hb' &BhLo&_).
unfold Ya in Hb',BH;cbn[YcqL]in BH;rewrite BH in Hb';injection Hb' as<-.
assert(Ru:Ya u2(strlit "rh")rh)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact R).
assert(Bu:Ya u2(strlit "bh")bh)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact BH).
assert(Hu2:Ya u2(strlit "h")hdr)by(unfold Ya;rewrite(Slots _(or_intror(or_intror(or_introl eq_refl))));rewrite Hk;exact Key).
pose proof(Ycy8 u2 lastu base hp2 m rh bh top ret(path_mapped _ _ _ _ M Us)
(YcqE start u2 M B Us)(YcqF start u2 M B Us)Hu(proj2 Space)Reqs Ru Bu SmallN LowBase(proj1 Space)ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)Prefix ltac:(lia)U)as Out2.
destruct header_hash_spine as(Closed&Spine&_).
pose proof(YUs YcqG YccL Closed Yf6 Spine en u2 after_request_encoding(proj1 Me)(Yn _ _ _ _ _ _ To PU)eq_refl)as Path0.
destruct(YrC _ _ _ _ _ Path0 _ _ U)as(zf&Same&Data);rewrite Run in Same;injection Same as<-.
unfold Yy in Data;injection Data as Mem G.
split;[exact(YgPO u2 lastu ret hdr Hu2 U)|].
exists st,raw;split;[exact Rst|split;[exact Raw|split;[exact Hst|]]].
destruct Pu as(P24&_).
split;[rewrite Mem,Out2,Keep2;[exact P24|..];lia|].
destruct request_tail_floor_checks as(Mk1&Pu1&No1).
assert(Fu:YaJ(w2n hdr+40)(globals u2))by(exists hp2;split;[exact Hu|destruct Space;lia]).
pose proof(Yhw _ u2 lastu _ ret(YP _ _(proj1 M)_ _ Us)Mk1 Pu1 No1 Fu U)as Fl2.
rewrite G;exact Fl2.
Qed.
End QbWh.
Module QbWi.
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
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaVf QaVh QjC QaVi.
Theorem YgPQ input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygs d ->evaluate(Ygs,d)=(None,c) ->reached YnP c p u ->Yd4 p=true ->exists si pl fin key b,(exists raw,memory b pl=Word raw/\w2n YG<=w2n(raw+n2w 32)%w/\w2n(raw+n2w 32)%w+27<=w2n si) /\reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\
Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\
FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YG<=w2n key/\w2n key+16<=w2n si/\Y9G b pl fin/\Y8 b/\Yb5 b Yc9 Yc8 YG/\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824/\Yj b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin/\
(forall digits,Yo(YcC start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,sourceBase<=lo/\Ycm4 b si arr count lo/\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycjp input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yab si(n2w 96))in*.
destruct(YciI input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ycjw c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yal _ _ Post YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YciL h t si root(Yab root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yab root(n2w 32)));lia)ltac:(rewrite Mem;apply(YciJ _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc3K input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Ycib start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc36 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&RawC&Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
fold si in RawC;fold pl in RawC.
assert(GapRaw:w2n((base+n2w 62)+n2w 32)%w+27<=w2n si)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;exact Gap).
rewrite Yq in Gap by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(RawFront:w2n YG<=w2n((base+n2w 62)+n2w 32)%w).
{ rewrite<-WORD_ADD_ASSOC,word_add_n2w,Yq by(change(w2n Yz)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SiFit:w2n si+96<=w2n Yz)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAH si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yz-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yab si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));exact Sih).
pose proof(YQ _ _ _ _ Hash Mh)as Mt.
destruct(YckC _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split;[exists(base+n2w 62)%w;split;[rewrite MemB,Saved by lia;exact RawC|exact(conj RawFront GapRaw)]|];split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YciN h t _ Mh);[exists(Yab root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(YcjX c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y8,YaK in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcEv start d Ygs M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(Ygs,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yal _ _(proj1 mpt_scratch_checks)YnP c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yar _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+split.
*destruct(Ycip input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ycip input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yj in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
*split;[lia|split].
{ intros digits Before.
destruct(YcmF start d Ygs M Base(YGW _ _ D)eq_refl At)as(w&Startup&_&limit&DigitHeap&Fits&_).
unfold Yo in Before,Startup;rewrite Before in Startup;injection Startup as<-.
rewrite Hp in DigitHeap;injection DigitHeap as<-;lia. }
destruct(YcmB input ctxt s0 k d c D At Dec)as(original&Origin&_&arr&count&Rows&top&Top&Fit).
unfold Yo in Origin;rewrite Hp in Origin;injection Origin as<-.
rewrite Hfin in Top;injection Top as<-;fold si in Rows.
exists(w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia. }
split;[|lia].
apply(Ycm6 c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.
Qed.
End QbWi.
Module QbWj.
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
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD QaL6 QaHZ QaHC QaJA QaLO QaLN.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaLP QaH2 QaGg Qia Qa01 QaH1 QH2 QtQ QaLQ QaH5 QaH4 QaH3 Qa39 QaFB QkK QfK QlQ Qpc QaUf QaHd QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHi QaHh Qag Qa2 Qa0 QaUg QaUh QaHz QGs QaLN QaIx QaIK QaHx QbH QaS.
Local Opaque guestAst evaluate_decls.
Import QaUi QaHg QaHf QaHe QaUl Qcd Qan Qau QaUq Qjg Qag QaB QaVC QaV6 QaVD QaVE Qbi QdD QaHG QaVi QaVm QaVl QaW4 QaW5 QaW6 QfC Qa7 QaNI QaVf QaX3 QaVd QaX1 QaWO QpC QaWN QaWx QaX4 QbWi.
Theorem YgPR input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yeo u ->exists si pl raw,Ya u(strlit "si")si/\memory u si=Word pl/\memory u pl=Word raw/\w2n YG<=w2n(raw+n2w 32)%w/\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Mk:Yd4 Yeo=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ycjv HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(YgPQ input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b& (raw&RawB&GapR) &Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(YcmI b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:YsD v(w2n fin)Yc9 Yc8 out)by(unfold YsD;change(YsD b(w2n fin)Yc9 Yc8 out);unfold YsD;auto 8).
pose proof(proj1 Desc)as Size.
destruct(YcmK v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(Ycmw h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycm6 b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
destruct(Ycpt db u si arr Yc9 Yc8 out
count m lo(w2n si) (w2n fin)Yeo
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder
As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)as(tab&z0&finish&en&last0&hash&decoded&_&Route&Code&_&_&_&_&_&_&ws&bs&Forest&Pointer&Registry&RegistryRange&RegistryLow&RowsLow&Protect).
pose proof(Ycmz finish u Code Route)as Equal;subst finish.
destruct(Ycmx db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)as(z&Rz&Mz& (Az&Fz&_) &Kz&Lz).
destruct(Ycmy z u _ _ Mz Az Fz Rz Mk)as(last&Rest&Ml&Ll&Al&Fl&Kl).
pose proof(Ycmz last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,raw;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[rewrite Keep by lia;exact RawB|exact GapR].
Qed.
End QbWj.
Module QbWk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfj QaX5 QaO6 Qhk Qbi Qa7 Qf3 Qaa QJ Qaf Qao QaO QcD Qah QT QN QU QcX Qbj Qqo QY QcV Qc9 Qax QbC QIW QaT QG QJz Qava QfB QaX4 QbWj QafC QaZ1.
Import SourceSemantics Parameters.
Import QaX Qaa Qbz Qam QQ Qav Qaj QU.
Import lemmas.
Import Qan.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YgPS(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "payload_header") |_=>false end.
Example payload_binding_unique_check:forallb(YaG YgPS YeH8)(functions guestAst)=true/\
YeY(fun p=>negb(separated YgPS YeH8 p))QG.entry_call=[] /\
YgPS YxO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgPT {F}(start s t:state 64 F):code start=Yh ->reached QG.entry_call start YxO s ->reached QG.entry_call start YxO t ->s=t.
Proof.
intros C A B;destruct payload_binding_unique_check as(Closed&Static&Mark).
exact(YdbB _ _ Closed QG.entry_call start YxO s t C Static Mark A B).
Qed.
 
Theorem YgPU input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YxO h ->forall si pl,Ya h(strlit "si")si ->memory h si=Word pl ->exists raw,memory h pl=Word raw/\w2n YG<=w2n(raw+n2w 32)%w/\w2n(raw+n2w 32)%w+27<=w2n si.
Proof.
intros D start Root si pl Si Obj;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeG _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st&Reach&Route).
destruct(Ycpx input ctxt s0 k st D Reach)as(si' &pl' &fin&key&Si' &Pl&Obj' &_&_&_&_&_&Desc).
destruct Desc as(Size&arr&n&Pa&Nu&N&_).
destruct(header_binding_scan_data st h pl' arr n(YP _ _ C _ _ Reach)Pl Pa Nu ltac:(lia)Route)as(_&Mem&_&_&_&Loc).
destruct(YgPR input ctxt s0 k st D Reach)as(si2&pl2&raw&S2&O2&R2&G2).
unfold Ya in Si,S2;rewrite Loc,S2 in Si;injection Si as ->.
rewrite Mem,O2 in Obj;injection Obj as ->.
exists raw;rewrite Mem;exact(conj R2 G2).
Qed.
End QbWk.
Module QbWl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qah Qbz QcA Qax Qeq Qc8 QdK QjC QhQ QgX QgY Qht Qafa Qafe Qafc Qafd QaZ4 Qafh QafD QafC Qafg QbWg QbWh QeC QbWk QbWf Qbj QfB QaO Qao Qf8 Qaa QaGK Qaj Qav Qan Qaff Qfj Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QWI QJP QVE QbW Qbf QmO QbC QdP QaM Qa1 QDX Qdf Qmw QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QaX QbT QdS QcX QaB QaXH Qhi QQJ QcJ Qdd QaGJ Qcf Qbp Qd9 QaL Qa0.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Definition YgPV(p:prog 64):=forall F(s caller:state 64 F),code s=Yh ->reached p s Yoc caller ->FLOOKUP(locals caller)(strlit "hdr")=FLOOKUP(locals s)(strlit "hdr").
Local Lemma YgPW p q:excludes_site ProofBatch0060.Qafa.YdT5 YVp p=true ->keeps_local(strlit "hdr")p=true ->YgPV q ->YgPV(Seq p q).
Proof.
intros Ex Frame Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaU _ _ ProofBatch0060.Qafa.outside_constructor _ _ _ _ C Ex Tail)as Bad;discriminate Bad.
- match goal with W:evaluate(p,s)=(None,_) |- _=>rewrite(Next F _ caller(Yfi _ _ _ _ C E)Tail);exact(YeJ _(p,s)Frame _ _ W(or_introl eq_refl))end.
Qed.
Local Lemma YgPX key sh f args q:YVp f=true ->key<>strlit "hdr" ->YgPV q ->YgPV(DecCall key sh f args q).
Proof.
intros Allowed Ne Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst.
- match goal with Call:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ ProofBatch0060.Qafa.outside_constructor _ _ _ _ _ _ C Call Allowed)as No end.
pose proof(YaU _ _ ProofBatch0060.Qafa.outside_constructor _ _ _ _(Yfi _ _ _ _ C E)No Tail)as Bad;discriminate Bad.
- rewrite(Next F _ caller(Yfi _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Local Lemma YgPY key sh exp q:key<>strlit "hdr" ->YgPV q ->YgPV(Dec key sh exp q).
Proof.
intros Ne Next F s caller C R.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(a&u&E&Tail)];[discriminate Bad|].
inversion E;subst;rewrite(Next F _ caller(Yfi _ _ _ _ C E)Tail);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Theorem YgPZ:YgPV constructor_tail.
Proof.
assert(Stop:YgPV Yzb)by(intros F s caller C Path;rewrite(YdTI s caller C Path);reflexivity).
repeat first[exact Stop|apply YgPW;[vm_compute;reflexivity|vm_compute;reflexivity|]|apply YgPX;[vm_compute;reflexivity|discriminate|]|apply YgPY;[discriminate|]].
Qed.
Local Lemma environment_route:YdT6 YcrB Yow Yzb.
Proof. unfold YcrB;repeat first[apply YdT9|apply YdT7;[reflexivity|vm_compute;reflexivity|]]. Qed.
Local Example environment_header_slot:slot_route(strlit "hdr")Y2J Yaul=true.
Proof. vm_compute;reflexivity. Qed.
 
Local Definition heads:=match Ycr3 with Seq a(Seq b(Seq c(Seq d(Seq e _))))=>[a;b;c;d;e] |_=>[]end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0)end.
Local Example prefix_shape:Ycr3=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq YbxE YbxG)))).
Proof. vm_compute. reflexivity. Qed.
Lemma YgPa {F}(s t:state 64 F):mapped s ->evaluate(Yaum,s)=(None,t) ->locals t=locals s.
Proof.
intros M E;unfold Yaum in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
rewrite(proj1 M)in E;cbn[option.OPTION_BIND]in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _);[discriminate E|];destruct(is_valid_value _ _ _ _);[injection E as<-|discriminate E].
reflexivity.
Qed.
Lemma YgPb {F}(s t:state 64 F)off e q be:off<120 ->mapped s ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->w2n be+120<dimword 64 ->evaluate(Seq(panLang.Store(be_address off)e)q,s)=(None,t) ->exists u,evaluate(q,u)=(None,t) /\mapped u/\locals u=locals s/\globals u=globals s/\
forall a,w2n a+8<=w2n be ->memory u a=memory s a.
Proof.
intros K M B Fit Run;destruct(Ya3 _ _ _ _ Run)as(u&S&R).
destruct(Ycr1 off e K F s u be M B Fit S)as(G&W).
exists u;split;[exact R|split;[exact(YQ _ _ _ _ S M)|split;[exact(proj1(Ybl _ _ _ _ S))|exact(conj G W)]]].
Qed.
Theorem YgPc {F}(s t:state 64 F)hp fp sp hdr key:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "hdr")hdr ->w2n hdr+32<=w2n hp ->memory s(hdr+n2w 24)%w=Word key ->evaluate(before_mark(YkG "execute_block")Yow,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\memory t(hp+n2w 32)%w=Word key.
Proof.
intros M P O H Low K Run.
change(evaluate(Seq panLang.Skip(Seq Yaum(Seq Ycqz Ycr3)),s)=(None,t))in Run.
destruct(Ya3 _ _ _ _ Run)as(i&S&R);rewrite evaluate_eqn in S;injection S as<-.
destruct(Ya3 _ _ _ _ R)as(b&Alloc&Rest).
destruct(Ya3 _ _ _ _ Rest)as(c&Clear&Writes).
destruct(Ycqy s b hp fp sp M P O Alloc)as(B&_&_&Fit&Mem).
pose proof(YgPa s b M Alloc)as Lb.
assert(Mb:=YQ _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 120)));lia).
pose proof(YQ _ _ _ _ Clear Mb)as Mc.
destruct(YbE _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&sh&val&mid&Args&Look&Body&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y48 b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(lia)Body)as(G&W).
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(change(FLOOKUP(globals mid)(strlit "be")=Some(ValWord hp));rewrite G;exact B).
assert(Kc:forall a,w2n a+8<=w2n hp ->memory(set_locals(locals b)mid)a=memory s a).
{ intros a L;change(memory mid a=memory s a);rewrite W,Mem;[reflexivity|left;lia]. }
rewrite prefix_shape in Writes.
destruct(YgPb _ _ 0 _ _ hp ltac:(lia)Mc Bc Room Writes)as(d1&W1&M1&L1&G1&K1).
destruct(YgPb _ _ 8 _ _ hp ltac:(lia)M1 ltac:(rewrite G1;exact Bc)Room W1)as(d2&W2&M2&L2&G2&K2).
destruct(YgPb _ _ 16 _ _ hp ltac:(lia)M2 ltac:(rewrite G2,G1;exact Bc)Room W2)as(d3&W3&M3&L3&G3&K3).
destruct(YgPb _ _ 24 _ _ hp ltac:(lia)M3 ltac:(rewrite G3,G2,G1;exact Bc)Room W3)as(d4&W4&M4&L4&G4&K4).
assert(Slot:w2n(hdr+n2w 24)%w+8<=w2n hp)by(rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
apply(YbxM d4 t hp hdr key M4);[rewrite G4,G3,G2,G1;exact Bc|unfold Ya;rewrite L4,L3,L2,L1;change(FLOOKUP(locals b)(strlit "hdr")=Some(ValWord hdr));rewrite Lb;exact H|exact Room| |exact W4].
rewrite K4,K3,K2,K1,Kc by exact Slot;exact K.
Qed.
Import Qai.
Theorem YgPd input ctxt s0 k before lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock before ->reached QG.entry_call start Yoc before ->exists st raw be hdr,reached QG.entry_call start YbxO st/\Ya st(strlit "raw")raw/\
Ya st(strlit "h")hdr/\Ya before(strlit "hdr")hdr/\
FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\memory before(be+n2w 32)%w=Word(raw+n2w 32)%w/\
w2n YG<=w2n(raw+n2w 32)%w/\w2n(raw+n2w 32)%w+27<=w2n hdr/\YaJ(w2n hdr+40)(globals before).
Proof.
intros D start Prior Saved Cut A.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YdTQ start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
destruct(YdSN start en(proj1 M)En)as(h2&bindings&rt&To2&Act&Eq).
destruct(YdSK input ctxt s0 k h2 D To2)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
destruct(YdTN input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront&Gap&SiDigit&Keys).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h2 _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To2)Fn Act Ar)as(_&Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:Ya e(strlit "si")si)end.
{ unfold Ya;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(YgPP input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(YaE _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))as(-> &st&raw&Rst&Raw&Hst&W&Fl).
destruct(YgOy start st(proj1 M)Rst)as(en3&si3&pl3&raw3&En3&Si3&P3&R3&Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YdSN start en3(proj1 M)En3)as(h3&ls3&rt3&To3&Act3&Eq3).
pose proof(YgPT start h3 h2(proj1 M)To3 To2)as ->.
destruct(Yo3 h2 _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To2)Fn Act3 Ar)as(_&Bd3);subst en3;subst ls3.
unfold Ya in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold Yj in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YgPU input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' &R' &FrontRaw&G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply Yq;change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:YaJ(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(YdTE start resumed before(hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)as(v&Root&_&Next&Arenas&Floor&Earlier).
destruct(YcyX start v Yna M Base(YGW _ _ D)eq_refl Root)as(ws&HpW&Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(YdTG input ctxt s0 k v before(hdr+n2w 40)%w(w2n(hdr+n2w 24)%w)D Root Next Arenas Floor(ex_intro _ ws(conj Wv WsLow)))as(env&E&Rest&Ae&Words).
destruct(YdTK start env before(hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab&_).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w(N.le_refl _)ltac:(lia)ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia)ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(Ycuq start env lower M Base Prior Saved E ltac:(pose proof(YaE _ _ _ _ Rest);lia))as(hp&fp&sp&P&O).
destruct Ae as(ptr&Pp&Lo&_);rewrite(proj1 P)in Pp;injection Pp as<-.
destruct(environment_route _ env before(proj1 Me)Rest)as(t&Path&Tail).
pose proof(YdJ _ _ _ _ _ Path)as At.
pose proof(YdTI t before(YP _ _(proj1 Me)_ _ At)Tail)as ->.
destruct execute_from_setup as(_&U&Ch&_).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 Me)Path))as(last&Run&Mg).
assert(Hb:Ya before(strlit "hdr")hdr).
{ unfold Ya;rewrite(YgPZ _ resumed before(YP _ _(proj1 M)_ _ Resume)To).
unfold resumed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
assert(He:Ya env(strlit "hdr")hdr).
{ change(follows_route(seq_second::seq_second::Y2J)Yow env Yzb before)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Steps).
assert(Sk':evaluate(panLang.Skip,env)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(Yaum,env)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y2J(YkG "execute_block")Yaul Yzb)by(exact(proj2(proj2 U))).
pose proof(Ymc _ _ _ _ _ _ _ U' environment_header_slot(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Me))Steps)as Slots.
unfold Ya in*;rewrite<-(Yauj _ _ _ _ _ Alloc),<-Slots;exact Hb. }
destruct(YgPc env last hp fp sp hdr _ Me P O He ltac:(lia)Kenv Run)as(Be&Cell).
exists st,raw,hp,hdr;split;[exact Rst|split;[exact Raw|split;[exact Hst|split;[exact Hb|]]]].
rewrite<-(f_equal fst Mg:memory last=memory before),<-(f_equal snd Mg:globals last=globals before).
refine(conj Be(conj Cell(conj FrontRaw(conj RawBound _))));rewrite(f_equal snd Mg:globals last=globals before);exact Ab.
Qed.
End QbWl.
Module QbWm.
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
Import QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QN3 QaN Qfw Qvg Qag QU Qaf.
Section Prefix.
Variables(mark:prog 64->bool) (allow:funname->bool).
Fixpoint normal_prefix_effects(p:prog 64):bool:=if mark p then true else match p with|Seq a b=>effect_body YcSs(fun _ _=>false)allow a&&normal_prefix_effects b|Dec _ _ _ b=>normal_prefix_effects b|DecCall _ _ f _ b=>allow f&&normal_prefix_effects b|_=>false end.
Theorem YgPe {F} root(start:state 64 F)addr target u p s:code start=Yh ->YbkD root start addr allow ->caller_path mark target u p s ->reached root start p s ->normal_prefix_effects p=true ->memory u addr=memory s addr.
Proof.
intros C Calls Path;induction Path;intros Site Check;[reflexivity|..].
all:cbn[normal_prefix_effects]in Check;rewrite H in Check.
- apply IHPath;[eapply reached_child;[exact Site|apply dec_run;eassumption]|exact Check].
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ H0))B).
exact(YbkF _ start addr C YcSs(fun _ _=>false)allow Calls(YcSt _ start addr)ltac:(intros;discriminate)_ A _ _ _(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))H0 Logic.I).
- apply Bool.andb_true_iff in Check as[A B].
rewrite(IHPath(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ _ _ _ _ _ _ H0 H1 H2 H3))B).
pose proof H0 as(vs&Args&Look&Tick);rewrite(YP _ _ C _ _ Site)in Look.
exact(Calls _ _ _ _ _ A Look _ _ _(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ H0))H1).
Qed.
End Prefix.
End QbWm.
Module QbWn.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QagQ QdH Qbm QcJ QZ.
Definition YqO(balance:bool):=Yi(if balance then guestFn_set_account_balance else guestFn_increment_nonce).
Definition YgPf(balance:bool):N:=if balance then 8 else 0.
Definition YgPg(balance:bool):exp 64:=if balance then Var Local(strlit "amount")else
Op asm.Add[panLang.Load One(increment(strlit "a")(n2w 0));Const(n2w 1)].
Definition YgPh balance:=Store(increment(strlit "a")(n2w(YgPf balance)))(YgPg balance).
Definition YgPi balance:=Seq YY1(Seq(YgPh balance)YwT).
Example sender_edit_shape balance:YqO balance=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")](YgPi balance).
Proof. destruct balance;reflexivity. Qed.
Lemma YgPj {F}(s:state 64 F)op args v:eval s(Op op args)=Some v ->N.of_nat(List.length(flatten v))=1.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _)as[ws|];[|discriminate].
destruct(list.EVERY _ _)eqn:E;[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[intros[= <-];reflexivity|discriminate].
Qed.
Definition YgPk {F}(s:state 64 F)balance:=balance=true ->forall v,FLOOKUP(locals s)(strlit "amount")=Some v ->N.of_nat(List.length(flatten v))<=4.
End QbWn.
Module QbWo.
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
Import QagP Qbe QaB QT Qaai QU QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QagQ QdH Qbm QcJ QZ Qc1 QbWn QcG Qc4 Qeu Qmd Qao Qax Qdx Qfc Qaa Qac Qcl Qaf QG.
Import list.
Definition YgPl(p:prog 64):=match p with|DecCall _ _ f _(Seq(Call _ cp _)(Seq(Store _(Var Local k))_))=>bool_decide(f=strlit "get_account" /\cp=strlit "acct_copy" /\k=strlit "amount")
|_=>false end.
Definition YgPm(f:funname):=bool_decide(f=strlit "set_account_balance").
Example balance_set_tree:forallb(YqQ YgPl YgPm)(functions guestAst)=true/\
forallb(YaG(YhY YgPl(fun _=>false))(fun _=>true))(functions guestAst)=true/\
YgPl(YqO true)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgPn {F}(start en:state 64 F)balance:code start=Yh ->reached QG.entry_call start(YqO balance)en ->YgPk en balance.
Proof.
intros C At ->v V;destruct balance_set_tree as(Decl&Parents&Tag).
destruct(Yf2 YgPl(fun _=>false)YgPm Decl Parents QG.entry_call start en(YqO true)C eq_refl eq_refl At Tag)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vs&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
assert(Fn:FLOOKUP Yh(strlit "set_account_balance")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(YqO true,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YP _ _ C _ _ Visit),Fn in Look;destruct(_&&_)%bool eqn:G in Look;[|discriminate Look].
apply Bool.andb_true_iff in G as(_&Sh);apply bool_decide_spec in Sh.
inversion Sh as[|? addr ? ? As Ts];subst;inversion Ts as[|? amount ? ? Ty Nil];subst;inversion Nil;subst.
injection Look as<- _;change(FLOOKUP(FUPDATE_LIST FEMPTY[(strlit "addr",addr);(strlit "amount",amount)])(strlit "amount")=Some v)in V.
change(Some amount=Some v)in V;injection V as<-.
assert(Shape:shape_of amount=Comb[One;One;One;One])by(exact(eq_sym Ty)).
pose proof(length_flatten_eq_size_of_shape amount ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity.
Qed.
End QbWo.
Module QbWp.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaf Qaa Qah Qbr QaM.
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg QN3 Qc5 QbIi QaX Qbz.
Definition YgPo(balance:bool)(p:prog 64):=match p with|Seq(Call _ f _)(Dec k _ _ _) =>negb balance&&bool_decide(f=strlit "increment_nonce" /\k=strlit "bal")
|Seq(Call _ f _)(Seq Skip(DecCall k _ g _ _))=>balance&&bool_decide(f=strlit "set_account_balance" /\k=strlit "te" /\g=strlit "te_new")
|_=>false end.
Definition YgPp:=match first_before(YgPo true)YOj Qc5.launch_tail with Some p=>p|None=>Skip end.
Definition YgPq(balance:bool):=if balance then YgPp else Qc5.launch_tail.
Definition YgPr(balance:bool):=match YgPq balance with Seq _ q=>q|_=>Skip end.
End QbWp.
Module QbWq.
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
Import QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf QagX Qdx Qc4 QaD QeH Qac Qagj QagY QaeL Qew.
Local Opaque guestAst Yb4.
Definition YgPs(f:funname):=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del").
End QbWq.
Module QbWr.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaa Qah Qbr QaM.
Import QtE QFx Qai ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu QbIi QuX QxK Qvg QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb Qaf QAA QzG Qb0y Qbz Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QZ QbIj QbIk QvC Qgg Qiw Qa4 Qfw Qae Qbp Qdg QbIm Qrx Qc6 QbIl QbWn QbWo Qaai.
Local Abbreviation lookup:=(Yi guestFn_get_account).
Local Abbreviation setter:=(Yi guestFn_htab_set).
Import QbWp Qbm Qac Qa0 QbWq.
Definition YgPt {F}(en:state 64 F)balance bo off:=
(forall q u field holder tab key z v,reached(YqO balance)en lookup q ->reached lookup q setter u ->YflX field ->YDU u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),z) ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w) /\
(forall mid,reached(YqO balance)en YwT mid ->YbkD YwT mid(bo+n2w off)%w YgPs).
Definition YgPu {F}(start:state 64 F)bo off balance:=forall s en,reached QG.entry_call start(YgPq balance)s ->reached(YgPq balance)s(YqO balance)en ->YgPt en balance bo off.
End QbWr.
Module QbWs.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qag Qaf Qaa Qah Qbr QaM Q4k QnD QFx Qan Qcd Qkc.
Example ordinary_init_exclusion:forallb(YaG YeaK before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b(s dest:state 64 F)p:code s=Yh ->YeaK(Seq a b)=false ->excludes_site YeaK before_digit_output_calls a=true ->YeaK p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import QdD Qjg Qae.
Theorem YgPv {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yhy=Some(ValWord(n2w 0)) ->reached QG.entry_call s(Ydg false)u ->Yb5 u Yc9 Yc8 YG/\
exists ws,Yo(YcC s)ws/\FLOOKUP(globals u)Yhy=Some(ValWord ws).
Proof.
intros M Base Zero Path;set(p:=Ydg false)in*.
assert(Mark:YeaK p=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(before_ordinary_workspaces Yf3 _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces Ymr _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces YmX _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Y7u entry a b c M Base Mem Sha Sponge p u T3)as Layout.
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(before_ordinary_workspaces(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(before_ordinary_workspaces(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(before_ordinary_workspaces Ybea _ e u p Ce eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(YY4,a)=(None,e))by(unfold YY4;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YQ _ _ _ _ Mem M)as Ma.
destruct(Ybee _ _ None Ma(Yx1 entry a M Base Mem)Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yhy=Some(ValWord(n2w 0))).
{ rewrite(Ybef YY4 _ _(proj1 Ma)eq_refl Before),
(Ybef Yf3 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybec e f ws Ce H Hi Ze Init)as(Lo&Fit&Hp&Stable).
split;[exact Layout|exists ws;split;[|exact(Stable p u T6)]].
change(evaluate(mpt_ssz_start,c)=(None,d))in Ssz;change(evaluate(YCX,d)=(None,e))in Mpt.
assert(Eentry:entry=set_locals FEMPTY(dec_clock s))by reflexivity;unfold YcC;rewrite<-Eentry;cbn[List.fold_left];rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite Ssz;cbn[snd];rewrite Mpt;exact H.
Qed.
End QbWs.
Module QbWt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QQ QnD QN QT Qab Qaa Qaj Qav QU Q3B Qam Qvh Q4y Q7Q QSq Qcf Q7D Qbp QN3 QaN Q3D QCE Qkg QSY QaM Qai Qad Qae Q5i Qaw Qah QdK Qan Qaf ProtectedGlobal Qag.
Open Scope N_scope.
Local Opaque guestAst Yh.
Local Abbreviation mark:=(Yfd "sender").
Local Abbreviation price:= (Yfd "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks:first_before mark price(Ydg false)=Some YC8/\
spine_slot price(strlit "sender")sender_body=true/\
YlJ validation(before_mark price YehV)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QbWs QhQ QjC.
Theorem YgPw input ctxt s0 k m p lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->lower<=clock p ->caller_path price YfS p(Ydg false)m ->YhA start pl ->w2n YG<=w2n pl ->exists alloc key,caller_path mark YC8 alloc(Ydg false)m/\
Yo alloc key/\Ya p(strlit "sender")key/\
forall a,w2n pl<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path Digit Sponge.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
destruct admission_prefix_checks as(First&Slots&Read).
destruct(YwK mark price _ _ _ _ _ Path First)as(alloc&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(Yn _ _ _ _ _ _ At A)as Ra.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YPw price YfS p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)as(pc&ls&rt&v&z&_&_&Edge&Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(Yemw _ _(path_mapped _ _ _ _ M Ra)Edge(fun hp=>YejI start alloc lower hp M Base U P Ra ltac:(lia)))as(key&hp&Hkey&Hptr&Sender&Al&Ah&Space&Mem&G).
pose proof(YxA _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(YejK _ _ _ _ _ _ Body eq_refl)as(post&Run&End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start YehV post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)]. }
destruct(YfJ _ _ _ _ _ End)as(last&Before&Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact Yadx).
pose proof(Yf7 _ Env _ Read _ _ _(proj1(path_mapped _ _ _ _ M Post))Before)as Kept.
destruct(YgPv start m M Base(YGW _ _ D)At)as(_&ws&Hpws&W).
pose proof(reached_child _ _ _ _ _ _ A Edge)as Into.
assert(Stable:forall cmd u,reached sender_body(set_var(strlit "sender")v(set_locals(locals alloc)z))cmd u ->FLOOKUP(globals u)Yhy=Some(ValWord ws)).
{ intros cmd u Visit. rewrite(proj2(Yal _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ At)
(eq_refl:keeps_key Yhy YKp(Ydg false)=true)
(Yn _ _ _ _ _ _ Into Visit))). exact W. }
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros a Above Below.
destruct(YejD start _ post lower hp key a ws M Base U P Rb Run
ltac:(pose proof(YaE _ _ _ _ E);lia)Sender Hptr ltac:(lia)ltac:(lia)Below
ltac:(specialize(Digit ws Hpws);lia)Stable)as(_&Word).
rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post),Word,Mem;reflexivity.
Qed.
Import QYj QHT QiB Qb1 Qar Qez QpT QgF Qon Qca Qd7 QaG QZ QY QPO.
Theorem YgPx input ctxt s0 k first m p lower bs pl rows n bo arr cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Ydg false)m ->lower<=clock p ->caller_path price YfS p(Ydg false)m ->YhA start pl ->w2n YG<=w2n pl ->mapped first ->YnC start first bo arr ->YkJ bo arr pl rows n bs cells m ->YeaT bo arr pl rows n bs cells m ->(exists c,cells c) ->w2n bs+80<=w2n bo ->Yj m bo 24=Yj first bo 24 ->
(forall tx log buf,Ya1 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YGO m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->
(forall off,List.In off[48;56] ->Yj p pl off=Yj m pl off) /\
(forall off,List.In off[56;64] ->Yj p bo off=Yj m bo off).
Proof.
intros D start U P At Cut Path Digit Sponge Mf Seed Inv Fresh(c&C)Bs Ptr Gap.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
destruct(YgPw input ctxt s0 k m p lower pl D U P At Cut Path Digit Sponge)as(alloc&key&Head&Hp&Sender&Word).
destruct(Fresh c C)as(tx&log&buf&dir&floor&Fl&Buf&Al&Tx&Group&Scan).
destruct(ordinary_sender_allocation_cells start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Head ltac:(lia)Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap C)as(PlWords&BoWords).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At Head ltac:(lia)Mf Seed Inv Fl Buf Tx Group Scan Bs Ptr Gap)as(G&_).
destruct G as(h&os&fs&Heap&_&_&_&Fit&_).
unfold Yo in Hp,Heap;rewrite Hp in Heap;injection Heap as<-.
destruct Inv as((_h&sk&hdr&tab&_&_&_&Order&_) &Cats).
destruct(Cats c C)as((_&_&Pl&_) &_).
split;intros off I;[rewrite<-(PlWords off I)|rewrite<-(BoWords off I)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yj;apply Word;rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End QbWt.
Module QbWu.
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
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ.
Definition YgPy:=Ydx[strlit "tx_has_access_list"].
Example access_flag_keeps_heap:forallb(entry_ok(strlit "heap_ptr")YgPy)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgPz {F}(start last:state 64 F)array:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yno last ->Yo last array ->exists te,Ya last(strlit "te")te/\w2n te+200<=w2n array.
Proof.
intros M Base At H;destruct environment_to_addresses as(U&Spine&Frame).
destruct(YeG _ _ _ _ _ _ U(proj1 M)At)as(en&Site&b&u& [= <-] &Edge&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(Yma _ _ _ _ _ _ _ _ en u U(proj1 Me)Edge)as(pc&ls&rt&ret&z& (vs&Args&Look&Tick) &Call& ->).
assert(Fn:FLOOKUP Yh(strlit "te_new")=Some([],(Yi guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(proj1 Me)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YbxD st z ret(proj1 Me)Call)as(te&Ptr& -> &Next&Room)end.
destruct(YbxA start en Yeb M Base eq_refl Site)as(h&Hp&_&Fit&_).
change(Yo en te)in Ptr;unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;specialize(Room Fit).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st)in Tail end.
assert(Cb:code bound=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 Me)).
exists te;split;[unfold Ya;rewrite(Ymc YbxC(Yfd "al_addrs")YbxB Yno(strlit "te")bound last(proj2 U)Frame Cb Tail);apply YaS|].
pose proof(YtK YbxC(Yfd "al_addrs") (Yfd "al_addrs")YbxB Yno bound last(proj2 U)Spine Cb Tail)as Pre.
destruct(YfJ _ _ _ _ _ Pre)as(endstate&Run&Eq).
pose proof(Yar _ _ access_flag_keeps_heap(before_mark(Yfd "al_addrs")YbxB,bound)Cb eq_refl _ _ Run)as G.
pose proof(f_equal snd Eq)as Gl;change(globals endstate=globals last)in Gl;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr"))in G.
unfold Yo in H,Next;rewrite Gl,H,Next in G;injection G as ->;exact Room.
Qed.
End QbWu.
Module QbWv.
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
Import QaGD QxG QaC QTA Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QfE Qb2A QbWu QaGH.
Definition YgQ0 {F}(start:state 64 F):=forall s array,reached QG.entry_call start Yno s ->Yo s array ->exists n be key,Ya s(strlit "nal")(n2w n) /\(n+1)*8<dimword 64/\
FLOOKUP(globals s)(strlit "be")=Some(ValWord be) /\memory s(be+n2w 32)%w=panSem.Word key/\w2n key+27<=w2n array/\
(0<n ->exists tx records,Ya s(strlit "tx")tx/\YR7 s tx records array array n).
Theorem YgQ1 {F}(start last:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgQ0 start ->reached QG.entry_call start YOG last ->forall out,Yo last out ->Ybwu last out.
Proof.
intros M Base Inputs At out End;destruct(YeG _ _ _ _ _ _ Ybws(proj1 M)At)as(s&Site&b&u&D&Edge&Tail).
assert(Path:follows_route(binding_tail::Ybwi)YuZ s YOG last)by(exists b,u;auto).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeG _ _ _ _ _ _ address_array_route(proj1 M)Site)as(en&Origin&z&v&D2&Edge2&Tail2).
assert(Route:follows_route(binding_tail::YbwB)Yno en YuZ s)by(exists z,v;auto).
destruct(Ybwp start en Yno M Base eq_refl Origin)as(array&H&Floor&EnFit).
pose proof(YP _ _(proj1 M)_ _ Origin)as Cen.
destruct(YgPz start en array M Base Origin H)as(te&Te&TeLow).
destruct(Inputs en array Origin H)as(n&be&key&Nl&Small&Be&B&Earlier&Rows).
set(stop:=Yab array(n2w((n+1)*8))).
destruct(Ybwq en s array n Cen H EnFit Nl Small Route)as(A&Nn&Stop&Room);fold stop in Room,Stop.
assert(Filled:YNt s stop array(n+1)).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exact(YemJ en s array be key Cen H EnFit Nl Be B Earlier Route).
- destruct(Rows ltac:(lia))as(tx&recs&Tx&R).
exact(Ybwn en s tx recs array stop n be key Cen H EnFit Small Tx Nl Be B ltac:(lia) (N.le_refl _) (Ybwz en tx recs array array stop n ltac:(lia)R)Route). }
destruct(transaction_array_heap start s YuZ M Base eq_refl Site)as(h&Hp&_&Fit&_).
unfold Yo in Hp;pose proof Stop as Cur;unfold Yo in Cur;rewrite Cur in Hp;injection Hp as<-.
destruct(Ybwt s last _ Ms Stop Fit Path)as(Keep&hi&Now&Limits).
unfold Yo in End,Now;rewrite End in Now;injection Now as<-.
exists array,(n2w n),te.
assert(Cast:w2n(n2w n+n2w 1:word 64)%w=n+1)by(rewrite word_add_n2w,w2n_n2w;apply N.mod_small;lia).
rewrite Cast.
assert(TeHere:Ya s(strlit "te")te).
{ unfold Ya;rewrite(Ymc _ _ _ _(strlit "te")en s address_array_route eq_refl(YP _ _(proj1 M)_ _ Origin)Route);exact Te. }
split;[unfold Ya;rewrite(Ymc _ _ _ _(strlit "al_addrs")s last Ybws eq_refl(proj1 Ms)Path);exact A|split].
- unfold Ya;rewrite(Ymc _ _ _ _(strlit "nal")s last Ybws eq_refl(proj1 Ms)Path);exact Nn.
- split;[unfold Ya;rewrite(Ymc _ _ _ _(strlit "te")s last Ybws eq_refl(proj1 Ms)Path);exact TeHere|split;[exact Floor|split;[lia|split;[|exact TeLow]]]].
intros j J;destruct(Filled j J)as(L&k&K&Low);split;[lia|exists k;rewrite Keep by exact L;split;[exact K|lia]].
Qed.
End QbWv.
Module QbWw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qak Qg5 QcX QY QpR QaG QaO Qrj Qv6 Qy8 Qaa QN QlW Qay QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY QaN QdP Qds Qam QcV.
Import panProps.
Import Q1c QaO QY6 QZw Q0N Qbc QaX QJ Qbw Qad Qae.
Local Opaque evaluate.
 
Definition YgQ2 {F}(s:state 64 F)(records:word 64)(n:N)(P:word 64->Prop):=forall j,j<n ->exists k,memory s(Ygr records(n2w j)24)=panSem.Word k/\P k.
Definition YgQ3 {F}(s:state 64 F)(array:word 64)(count:N)(P:word 64->Prop):=forall j,j<count ->exists k,memory s(Ygr array(n2w j)8)=panSem.Word k/\P k.
Lemma YgQ4 {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(P:word 64->Prop):YR7 s tx records array tab n ->YgQ2 s records n P ->
(forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->YgQ2 t records n P.
Proof.
intros(_&_&Rows)K Keep j J;destruct(K j J)as(k&M&Pk);exists k;split;[|exact Pk].
rewrite Keep;[exact M|exact(proj1(Rows j J))].
Qed.
Lemma YgQ5 {F}(s t:state 64 F)(tab array:word 64)(j:N)(key:word 64)(P:word 64->Prop):w2n array+(j+1)*8<=w2n tab ->YgQ3 s array j P ->P key ->memory t(Ygr array(n2w j)8)=panSem.Word key ->
(forall cell,cell<>Ygr array(n2w j)8 ->memory t cell=memory s cell) ->YgQ3 t array(j+1)P.
Proof.
intros End Old Pk W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(Ybve array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne];[exists key;auto|].
destruct(Old i ltac:(lia))as(k&V&K);exists k;split;[|exact K].
rewrite Keep;[exact V|intro Eq;pose proof(Ybve array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.
Theorem YgQ6 {F}(s t:state 64 F)(tx records array tab:word 64)(n j:N)(P:word 64->Prop):Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s YuX(n2w j) ->YR7 s tx records array tab n ->YgQ2 s records n P ->YgQ3 s array(j+1)P ->j<n ->w2n array+(n+1)*8<=w2n tab ->evaluate(YIx,s)=(None,t) ->YgQ2 t records n P/\YgQ3 t array(j+2)P.
Proof.
intros T A I Rows KR KS J Room Run;rewrite address_row_code in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&last&V&Body& ->).
destruct Rows as(C&Low&All);pose proof(Ybvv s tx records j v T I C V)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya3 _ _ _ _ Body)as(u&Put&Tail);destruct(Ya3 _ _ _ _ Tail)as(z&Bump&Next).
destruct(YcY _ _ _ _ Bump)as(w&_& ->);destruct(YcY _ _ _ _ Next)as(w2&_& ->).
destruct(KR j J)as(key&Cell&Pk).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Ie:Ya en YuX(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Re:Ya en(strlit "acc")(Ygr records(n2w j)24))by apply YaS.
assert(Dst:eval en Y7T=Some(ValWord(Ygr array(n2w(j+1))8))).
{ cbn[Y7T eval extra.OPT_MMAP];rewrite Ae,(Ybe en _ _ _ Ie),word_add_n2w.
unfold Ygr;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybe en _ _(n2w 0)Re)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put)as(W&Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite Ybve in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(YgQ4 s u tx records array tab n P(conj C(conj Low All))KR Below)|].
replace(j+2)with((j+1)+1)by lia;exact(YgQ5 s u tab array(j+1)key P ltac:(lia)KS Pk W Frame).
Qed.
Theorem YgQ7 {F}(tx records array tab:word 64)(n:N)(P:word 64->Prop):forall j(s t:state 64 F),Ya s(strlit "al_addrs")array ->Ya s YuX(n2w j) ->Ya s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/Ya s(strlit "tx")tx/\YR7 s tx records array tab n/\YgQ2 s records n P) ->YNt s tab array(j+1) ->YgQ3 s array(j+1)P ->evaluate(YTP,s)=(None,t) ->YNt t tab array(n+1) /\YgQ3 t array(n+1)P.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t A I Nl J Room Rows Old OldK Run.
assert(Fit:w2n tab<18446744073709551616)by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64)by(change(INT_MIN 64)with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i)by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
change(evaluate(While Ybvx YIx,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybvy s j n(Cast _ J)(Cast n ltac:(lia))J Small I Nl)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;replace n with j by lia;exact(conj Old OldK). }
destruct Rows as[Z|(T&Rows&KR)];[lia|].
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YIx,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfT YIx eq_refl _ _ _ Row)as Ex;destruct r;try discriminate;contradiction. }
destruct(Ybvw(dec_clock s)u tx records array tab n j T A I Rows Old Lt Room Row)as(Ru&Bu&Iu).
destruct(YgQ6(dec_clock s)u tx records array tab n j P T A I Rows KR OldK Lt Room Row)as(KRu&KSu).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YIx eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaO.Ybi(strlit "al_addrs")YIx eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")(n2w n))by(unfold Ya;rewrite(QaO.Ybi(strlit "nal")YIx eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
replace(j+2)with(j+1+1)in Bu,KSu by lia.
exact(IH(clock u)ltac:(lia) (j+1)u eq_refl t Au Iu Nu ltac:(lia)Room(or_intror(conj Tu(conj Ru KRu)))Bu KSu Run).
Qed.
 
Theorem YgQ8 {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->P key ->w2n array+(n+1)*8<=w2n tab ->
(n=0 \/Ya s(strlit "tx")tx/\YR7 s tx records array tab n/\YgQ2 s records n P) ->follows_route YbwB YXp s YuZ t ->YNt t tab array(n+1) /\YgQ3 t array(n+1)P.
Proof.
intros A Nl Be Cell Low Pk Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
inversion Edge;subst.
match goal with E:evaluate(Ybvd,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(Ybvg s u tab array be key A Be Cell ltac:(lia)Low Put)as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Put)as(W0&Keep).
assert(Z0:Ygr array(n2w 0)8=array)by(unfold Ygr;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
assert(FirstK:YgQ3 u array 1 P).
{ apply(YgQ5 s u tab array 0 key P ltac:(lia));[intros j J;lia|exact Pk|rewrite Z0;exact W0|rewrite Z0;exact Keep]. }
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a)by(intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
assert(Ru:n=0 \/Ya u(strlit "tx")tx/\YR7 u tx records array tab n/\YgQ2 u records n P).
{ destruct Rows as[Zr|(T&Rs&KR)];[left;exact Zr|right].
destruct(Ybl _ _ _ _ Put)as(Lu&_).
split;[unfold Ya;rewrite Lu;exact T|split;[exact(Ybvu s u tx records array tab n Rs Below)|exact(YgQ4 s u tx records array tab n P Rs KR Below)]]. }
destruct(Ybl _ _ _ _ Put)as(Lu&_).
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(YTP,?st)=(None,?last) |- _=>apply(YgQ7 tx records array tab n P 0 st last);
[apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact A]]|apply YaS|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact Nl]]|apply N.le_0_l|exact Room| |exact First|exact FirstK|exact E]end.
destruct Ru as[Zr|(T&Rs&KR)];[left;exact Zr|right;split;[|split;[exact Rs|exact KR]]].
apply Yat;[discriminate|apply Yat;[discriminate|exact T]].
Qed.
Theorem YgQ9 {F}(s t:state 64 F)(tx records array tab:word 64)(n:N)(be key:word 64)(P:word 64->Prop):code s=Yh ->Yo s array ->w2n array<=w2n Yz ->(n+1)*8<dimword 64 ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->P key ->w2n(Yab array(n2w((n+1)*8)))<=w2n tab ->
(n=0 \/Ya s(strlit "tx")tx/\YR7 s tx records array tab n/\YgQ2 s records n P) ->follows_route(binding_tail::YbwB)Yno s YuZ t ->YNt t tab array(n+1) /\YgQ3 t array(n+1)P.
Proof.
intros C H Fit Small Nl Be Cell Low Pk End Rows(q&u& [= <-] &Edge&Path).
destruct(Ybwm s u array n C H Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
apply(YgQ8 u t tx records array tab n be key P);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- destruct Rows as[Zr|(T&Rs&KR)];[left;exact Zr|right].
split;[unfold Ya;rewrite L,FLOOKUP_UPDATE;exact T|split;[unfold YR7 in*;rewrite Mem;exact Rs|unfold YgQ2 in*;rewrite Mem;exact KR]].
Qed.
Import QG Qaa Qaf QQ QfE QbWv Qan.
Import Parameters.
 
Lemma YgQA {F}(s:state 64 F)tx records array tab tab' n:YR7 s tx records array tab n ->w2n tab<=w2n tab' ->YR7 s tx records array tab' n.
Proof.
intros(C&Low&Rows)Le;split;[exact C|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B&k&K&L);split;[exact B|exists k;split;[exact K|lia]].
Qed.
 
End QbWw.
Module QbWx.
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
Import QaGD QxG QaC Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QaGC Qah QTA QiO QaGI.
Lemma YgQB x y:(forall k,QaO.framed k x=true) ->Ybx6 x ->Ybx6 y ->Ybx6(Seq x y).
Proof.
intros Frame X Y F s t te M Te Values Fit Run;destruct(Ya3 _ _ _ _ Run)as(u&Head&Tail).
destruct(X F s u te M Te Values Fit Head)as(G&W).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaO.Ybi k _(Frame k)_ _ _ Head Logic.I)).
assert(Tu:Ya u(strlit "te")te)by(unfold Ya;rewrite L;exact Te).
assert(Vu:Ybx1 u)by(intros k K v;rewrite L;apply Values,K).
destruct(Y F u t te(YQ _ _ _ _ Head M)Tu Vu Fit Tail)as(Gt&Wt);split;[congruence|intros a H;exact(eq_trans(Wt a H)(W a H))].
Qed.
Lemma YgQC g x y:Ybx6 x ->Ybx6 y ->Ybx6(If g x y).
Proof. intros X Y F s t te M Te Values Fit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _)in Run;[exact(X _ _ _ _ M Te Values Fit Run)|exact(Y _ _ _ _ M Te Values Fit Run)]. Qed.
Lemma YgQD k sh f args body:k<>strlit "te" ->Ybx0 k=false ->Ybx8 f=true ->Ybx6 body ->Ybx6(DecCall k sh f args body).
Proof.
intros Diff No Flag Inner F s t te M Te Values Fit Run;destruct(Yhf _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&ret&z&u&Args&Look&Call&Body& ->).
rewrite(proj1 M)in Look;pose proof(Ybx9 f Flag _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)Call)as Data.
pose proof(f_equal fst Data)as Mem;change(memory z=memory s)in Mem;pose proof(f_equal snd Data)as Glob;change(globals z=globals s)in Glob.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
assert(Ten:Ya en(strlit "te")te)by(apply Yat;[exact Diff|exact Te]).
assert(Ven:Ybx1 en).
{ intros name H v;unfold en;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=name));[congruence|apply Values,H]. }
destruct(Inner F en u te(YQ _ _ _ _ Call M)Ten Ven Fit Body)as(G&W).
split;[change(globals u=globals s);exact(eq_trans G Glob)|intros a H;change(memory u a=memory s a);rewrite W by exact H;exact(f_equal(fun m=>m a)Mem)].
Qed.
Definition YgQE:=before_mark YbwO YOG.
Theorem YgQF:Ybx6 YgQE.
Proof.
unfold YgQE.
repeat first[apply YgQB;[intro;reflexivity| |]|apply YgQD;[discriminate|reflexivity|reflexivity|]|apply YgQC|apply Ybx7;[lia|first[apply Ybx3;reflexivity|apply Ybx4|apply Ybx5|intros F s v _[= <-];eexists;reflexivity]]|solve[intros F s t te M T V R E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;auto]].
Qed.
End QbWx.
Module QbWy.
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
Import QaGD QxG QaC Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QtQ QaGC Qah QTA QiO QaGH.
Definition YgQG:=spine_route YbwO YOG.
Example fields_to_hash:unique_route YgQG YbwO YOG YbwD/\
spine_check YgQG YbwO YbwO YOG=true/\
slot_route(strlit "al_addrs")YgQG YOG=true/\
slot_route(strlit "nal")YgQG YOG=true/\
slot_route(strlit "te")YgQG YOG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbWy.
Module QbWz.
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
Import QaGD QxG QaC QTA Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QaGH QbWx QaGI QbWy QaGC.
Lemma YgQH {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s YOG u ->exists out,Yo u out/\w2n out<=w2n Yz.
Proof.
intros M Base At;destruct(YeG _ _ _ _ _ _ Ybws(proj1 M)At)as(en&Site&b&v&D&Edge&Tail).
destruct(transaction_array_heap s en YuZ M Base eq_refl Site)as(h&Hp&_&Fit&_).
destruct(Ybwt en u h(path_mapped _ _ _ _ M Site)Hp Fit ltac:(exists b,v;auto))as(_&stop&Ptr&Limits).
exists stop;split;[exact Ptr|lia].
Qed.
Theorem YgQI {F}(s:state 64 F):mapped s ->base_addr s=n2w sourceBase ->
(forall u h,reached QG.entry_call s YOG u ->Yo u h ->Ybwu u h/\Ybx1 u) ->Ybwv s.
Proof.
intros M Base Inputs last out At Hp;destruct fields_to_hash as(U&Spine&AFrame&NFrame&TFrame).
destruct(YeG _ _ _ _ _ _ U(proj1 M)At)as(en&Site&b&v&D&Edge&Tail).
assert(Path:follows_route YgQG YOG en YbwD last)by(exists b,v;auto).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct(YgQH s en M Base Site)as(h&H&Fit).
destruct(Inputs en h Site H)as((array&n&te&A&Nl&T&Floor&End&Old&TeLow) &Scalars).
pose proof(YtK YgQG YbwO YbwO YOG YbwD en last U Spine(proj1 Me)Path)as Pre.
destruct(YfJ _ _ _ _ _ Pre)as(z&Run&Eq).
destruct(YgQF F en z te Me T Scalars ltac:(pose proof(w2n_lt array);lia)Run)as(G&W).
pose proof(f_equal snd Eq)as Gz;change(globals z=globals last)in Gz;unfold Yo in Hp,H;rewrite<-Gz,G,H in Hp;injection Hp as<-.
exists array,n,te;split;[unfold Ya;rewrite(Ymc _ _ _ _ _ en last U AFrame(proj1 Me)Path);exact A|split].
- unfold Ya;rewrite(Ymc _ _ _ _ _ en last U NFrame(proj1 Me)Path);exact Nl.
- split;[unfold Ya;rewrite(Ymc _ _ _ _ _ en last U TFrame(proj1 Me)Path);exact T|split;[exact Floor|split;[exact End|split;[|exact TeLow]]]].
pose proof(f_equal fst Eq)as Mem;change(memory z=memory last)in Mem.
intros j J;destruct(Old j J)as(L&k&K&Low);split;[exact L|exists k;split;[|exact Low]].
rewrite<-Mem,W;[exact K|rewrite Ybve by(pose proof(w2n_lt h);lia);lia].
Qed.
End QbWz.
Module QbX0.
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
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI.
Lemma YgQJ {F}(s:state 64 F)p:eval s(Panop Mul[Var Local(strlit "nkeys");panLang.Const(n2w 52)])=Some(ValWord p) ->exists n,Ya s(strlit "nkeys")n.
Proof. cbn[eval extra.OPT_MMAP];destruct(FLOOKUP(locals s)(strlit "nkeys"))as[[[n]| | ]|]eqn:Nk;try discriminate;intros _;exists n;exact Nk. Qed.
Theorem YgQK {F}(start t:state 64 F):code start=Yh ->reached QG.entry_call start YOG t ->exists keys n,Ya t(strlit "al_keys")keys/\Ya t(strlit "nkeys")n.
Proof.
intros Cs At;destruct(YeG _ _ _ _ _ _ Ybws Cs At)as(s&Site&b&u& [= <-] &Edge&Tail).
pose proof(YP _ _ Cs _ _ Site)as C.
destruct(Yma _ _ _ _ _ _ _ _ s u Ybws C Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A;let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-;destruct(YA8 _ _ _ _ V)as(p&r&Prod&_& ->).
destruct(YgQJ s p Prod)as(n&Nk).
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st z _ ret C eq_refl Call)as(keys&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(b:=st)in Tail end.
assert(Cb:code b=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C).
exists keys,n;split.
- unfold Ya;rewrite(Ymc Ybwi Ybwr Ybwh YOG(strlit "al_keys")b t(proj2 Ybws)eq_refl Cb Tail);apply YaS.
- unfold Ya;rewrite(Ymc Ybwi Ybwr Ybwh YOG(strlit "nkeys")b t(proj2 Ybws)eq_refl Cb Tail);apply Yat;[discriminate|exact Nk].
Qed.
End QbX0.
Module QbX1.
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
Import QaGD QxG QaC Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QtQ QaGC Qah QTA QiO QaGH Qml.
Definition YgQL:=spine_route Ybwr YbDr.
Lemma YgQM:unique_route(seq_second::YgQL)Ybwr(Seq YbDq YbDr)YOG/\slot_route(strlit "index")YgQL YbDr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbX1.
Module QbX2.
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
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI QbX0 QbX1 Qml QbWz.
Lemma YgQN {F}(s t:state 64 F):evaluate(YbDq,s)=(None,t) ->exists i,Ya t(strlit "index")i.
Proof.
intros E;unfold YbDq in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Op Add[loc "index";panLang.Const(n2w 1)]))as[v|]eqn:V;[|discriminate].
destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate].
destruct(YA8 _ _ _ _ V)as(i&_&I&_);exists i;exact I.
Qed.
Lemma YgQO {F}(start t:state 64 F):code start=Yh ->reached QG.entry_call start YOG t ->exists i,Ya t(strlit "index")i.
Proof.
intros C At;destruct YgQM as(U&Frame);destruct(YeG _ _ _ _ _ _ U C At)as(s&Site&b&u& [= <-] &Edge&Tail).
inversion Edge;subst;lazymatch goal with E:evaluate(YbDq,s)=(None,?st)|-_=>destruct(YgQN s st E)as(i&I);exists i;unfold Ya;rewrite(Ymc YgQL Ybwr YbDr YOG(strlit "index")st t(proj2 U)Frame(eq_trans(evaluate_code_invariant _ _ _ _ E)(YP _ _ C _ _ Site))Tail);exact I end.
Qed.
Theorem YgQP {F}(start t:state 64 F):mapped start ->(exists array,Ya t(strlit "al_addrs")array) ->reached QG.entry_call start YOG t ->Ybx1 t.
Proof.
intros M(array&A)Site.
destruct(YgQK start t(proj1 M)Site)as(keys&n&Ks&N).
destruct(YgQO start t(proj1 M)Site)as(i&I).
intros name K v V;apply Ymj in K;destruct K as[<-|[<-|[<-|[<-|[]]]]];unfold Ya in*;first[rewrite A in V|rewrite Ks in V|rewrite N in V|rewrite I in V];injection V as<-;eexists;reflexivity.
Qed.
End QbX2.
Module QbX3.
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
Import QaGD QxG QaC QTA Q4P Q6p QeY QaGE QaGG QaGF Q1c Q0N QaGH QbWx QaGI QbWy QaGC QbWz QbX2 QbWv Qb2G QaXP.
Definition YgQQ {F}(start:state 64 F):=forall s tx n,reached QG.entry_call start Yno s ->Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->0<n ->(n+1)*8<dimword 64 ->YcrS s tx/\Yj s tx 216=panSem.Word(n2w n).
Theorem YgQR {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YgQ0 start ->YgQQ start ->Ybvo start/\YemR start.
Proof.
intros M Base Data Widths;split.
- apply(YbwT start M), (Ybwy start M Base), (YgQI start M Base).
intros u h Site H;pose proof(YgQ1 start u M Base Data Site h H)as A;split;[exact A|].
apply(YgQP start u M);[destruct A as(array&n&te&Ar&_);exists array;exact Ar|exact Site].
- intros u array At Hp;destruct(Data u array At Hp)as(n&be&key&Nl&Small&Be&Val&Low&Rows).
destruct(N.eq_dec n 0)as[->|Pos];[left;exact Nl|right].
destruct(Rows ltac:(lia))as(tx&recs&Tx&R).
exists n,tx,recs,be,key;split;[exact Nl|split;[exact Small|split;[exact Tx|split;[exact Be|split;[exact Val|split;[exact Low|split;[exact R|exact(Widths u tx n At Tx Nl ltac:(lia)Small)]]]]]]].
Qed.
End QbX3.
Module QbX4.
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
Import QG QJ Qaf Qab QQ Qaw QN QT QU Qbp Qdg Qb2k QN3 QaN Qkg QbWm Qfw Qvg Qag Qgo Qaa QZ Qb2i QFg Q0N QaC Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbc QY QRm Qak QaX Qbw QcX QdS QbJ QNp QaXP QbX3.
Definition YgQS:=If(Cmp asm.NotEqual(Var Local(strlit "hal"))(panLang.Const(n2w 0)))
(Assign Local(strlit "nal")(Ykh(strlit "tx")216))Skip.
Definition YgQT:=DecCall(strlit "hal")One(strlit "tx_has_access_list")[Var Local(strlit "tx")](Seq YgQS Yno).
Definition YgQU:=Dec(strlit "nal")One(panLang.Const(n2w 0))YgQT.
Example access_count_route:unique_route[declaration_tail;binding_tail;seq_second](Yfd "al_addrs")YgQU Yno.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YgQV {F} key body(s t:state 64 F):child_run(Dec key One(panLang.Const(n2w 0))body)s body t ->t=set_var key(ValWord(n2w 0))s.
Proof. intro E;inversion E;subst;match goal with H:eval _(panLang.Const _) =_|- _=>injection H as<- end;reflexivity. Qed.
Theorem YgQW {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start Yno s ->Ya s(strlit "nal")(n2w 0) \/exists tx n,Ya s(strlit "tx")tx/\Ya s(strlit "nal")n/\Yj s tx 216=panSem.Word n.
Proof.
intros C At;destruct(YeG _ _ _ _ _ _ access_count_route C At)as(en&Seen&b&a& [= <-] &D&f&u& [= <-] &Call&q&last& [= <-] &Edge&_& <-).
pose proof(YP _ _ C _ _ Seen)as Ce.
pose proof(YgQV _ _ _ _ D)as ->.
destruct(Yma _ _ _ _ _ _ _ _ _ _(proj2 access_count_route) (Ce:code(set_var(strlit "nal") (ValWord(n2w 0))en)=Yh)Call)as(pc&ls&rt&val&z&_&_& ->).
assert(Ne:YgQS<>Yno)by(intro H;apply(f_equal(fun x:prog 64=>match x with If _ _ _=>true|_=>false end))in H;change(true=false)in H;discriminate).
pose proof(YcGL YgQS Yno _ _ Ne Edge)as Run.
unfold YgQS in Run;destruct(Yqs _ _ _ _ Run)as[(w&_&_&SetRun)| ->].
- destruct(YcY _ _ _ _ SetRun)as(v&Read& ->);destruct(Yg4 _ _ _ Read)as(n& ->).
destruct(YKZ _ _ _ _ Read)as(tx&Tx&Cell).
right;exists tx,n;split;[unfold Ya in Tx|-*;cbn[set_var set_locals locals]in Tx|-*;repeat rewrite FLOOKUP_UPDATE in Tx|-*;exact Tx|split;[apply YaS|exact Cell]].
- left;unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbX4.
Module QbX5.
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
Import QG QJ Qaf Qab QQ Qaw QN QT QU Qbp Qdg Qb2k QN3 QaN Qkg QbWm Qfw Qvg Qag Qgo Qaa QZ Qb2i QFg Q0N QaC Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbc QY QRm Qak QaX Qbw QcX QdS QbJ QNp QaXP QbX3.
Import Qae Q1S Qg5 Q6m Qau Qad Q1c QbX4.
Lemma YgQX p j:16<=w2n(Yle p j) ->w2n(Ygr p j 24)+16=w2n(Yle p j).
Proof.
intro H;assert(E:Ygr p j 24=(Yle p j-n2w 16)%w)by(unfold Ygr,Yle;stack_removeProof.wring).
rewrite E,word_sub_w2n by(apply WORD_LS;exact H);change(w2n(n2w 16:word 64))with 16;lia.
Qed.
Theorem YgQY {F}(s:state 64 F)tx n array:YcrS s tx ->Yo s array ->Yj s tx 216=panSem.Word n ->0<w2n n ->exists p,Yj s tx 208=panSem.Word p/\w2n(tx+n2w 208)%w+8<=w2n array/\
w2n n<=123032918/\forall j,w2n j<w2n n ->w2n(Ygr p j 24)+8<=w2n array.
Proof.
intros(p&count&ws&Addr&Number&_&_&_& (hp&fp&sp& (H&_) & (_&Top&_) &TxFit&End) &Low)Hp Num Pos.
rewrite Num in Number;injection Number as<-.
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
change scratchStart with 2952790016 in Top.
assert(Small:w2n n<=123032918).
{ destruct(N.le_gt_cases(w2n n)123032918)as[Yes|Big];[exact Yes|].
pose proof(End(n2w 0)Pos)as First.
pose proof(End(n2w 123032918)Big)as TooFar.
assert(Step:Yle p(n2w 123032918)=(Yle p(n2w 0)+n2w 2952790032)%w)by(unfold Yle;stack_removeProof.wring).
rewrite Step,Yq in TooFar by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists p;split;[exact Addr|split;[rewrite Yq by(pose proof(w2n_lt array);lia);lia|split;[exact Small|]]].
intros j J;pose proof(Low j J)as L;pose proof(End j J)as U;pose proof(YgQX p j ltac:(lia));lia.
Qed.
End QbX5.
Module QbX6.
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
Import Qir Q5N QV0 Qad Qaw QcV Qg2 Qa2 QbH Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Q7X.
Import Qa3B QdI QgA Qpm Qbb Qg5 ProtectedGlobal QaO QU QdP.
Import QaXM Q6m Qa7i QbX QaXO QaXN QaXP Qmw QaXQ Qml QbX5 QbWw.
 
Definition YgQZ {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=YcrS s tx/\forall p n,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->YgQ2 s p(w2n n)P.
Lemma YgQa {F}(s:state 64 F)tx p n j:YcrS s tx ->Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->j<w2n n ->exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp/\
w2n tx+384<=w2n(Ygr p(n2w j)24) /\w2n(Ygr p(n2w j)24)+8<=w2n hp.
Proof.
intros(p' &n' &ws&B&Count&_&_&_& (hp&fp&sp&Ptr&Ok&_&Region) &Above)P N J.
rewrite P in B;injection B as<-;rewrite N in Count;injection Count as<-.
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Above _ Jw)as A;pose proof(Region _ Jw)as R.
pose proof(YgQX p(n2w j)ltac:(clear -A;lia))as RS.
exists hp,fp,sp;split;[exact Ptr|split;[exact Ok|split;lia]].
Qed.
Lemma YgQb {F}(s t:state 64 F)tx P:Yy t=Yy s ->YgQZ s tx P ->YgQZ t tx P.
Proof.
intros MG(L&K);split;[exact(YcrT s t tx MG L)|].
unfold YgQ2,Yj in*;rewrite(f_equal fst MG:memory t=memory s);exact K.
Qed.
End QbX6.
Module QbX7.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaa Qah Qbr QaM.
Import QtE QFx Qai ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu QbIi QuX QxK Qvg QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb Qaf QAA QzG Qb0y Qbz Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QZ QbIj QbIk QvC Qgg Qiw Qa4 Qfw Qae Qbp Qdg QbIm Qrx Qc6 QbIl QbIn QqZ QbIo Qc5 Qb2k QbWm QN3 Qkg.
Definition YgQc(p:prog 64):=match p with Seq(Call _ f _)_=>bool_decide(f=strlit "increment_nonce")|_=>false end.
Definition YgQd f:=bool_decide(f=strlit "calculate_blob_gas_price").
End QbX7.
Module QbX8.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaf Qaa Qah Qbr QaM.
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg QZ QbWp QFg QEA QOb Qa0.
Definition YgQe(p:prog 64):=match p with|DecCall k _ f[] (Seq(Store _(Var Local n))_)=>bool_decide(k=strlit "te" /\f=strlit "te_new" /\n=strlit "sender")
|_=>false end.
Example environment_after_block:forallb(cut_entry Yh2 YgQe Yvc)(functions guestAst)=true/\
Yfc Yh2 YgQe Yvc QG.entry_call=true/\
Yfc Yh2 YgQe Yvc Yeb=false/\
forallb(YaG YgQe QcG.writer_family)(functions guestAst)=true/\
excludes_site YgQe QcG.writer_family YtE=true/\
forallb(YaG YgQe YOx)(functions guestAst)=true/\excludes_site YgQe YOx Yp7=true/\
YgQe Yas=false/\YgQe(Seq Yp7 Ysj)=false/\YgQe Yeb=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbX8.
Module QbX9.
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
Import QG QJ Qaf Qab QQ Qaw QN QT QU Qbp Qdg Qb2k QN3 QaN Qkg QbWm Qfw Qvg Qag Qgo Qaa QZ Qb2i QFg Q0N QaC Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YgQf:=match record_store_prefix 6(strlit "te")200 YOj YbxB with Some q=>q|None=>Skip end.
Example environment_count_cut:record_store_prefix 6(strlit "te")200 YOj YbxB=Some YgQf/\
first_before(Yfd "al_addrs")YOj YgQf=Some Yno/\
normal_prefix_effects(Yfd "al_addrs")(returning_tree(fun _=>false)8)YgQf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbX9.
Module QbXA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import QG QJ QnD Qaa QU Qam Qvh QSq QN3 Qkg QaN QaX Qd9 QCH QqZ QbWt QhQ Qan QaM Qai Qau QaXP QbWw QbX6 Qg5 QQ QN QT Qav QY Q6m Qaj Qab Qae QZ QPL QpH.
Open Scope N_scope.
Local Opaque guestAst Yh.
 
Definition YgQg {F}(s:state 64 F)(tx:word 64)(P:word 64->Prop):=forall p n,Yj s tx 208=panSem.Word p ->Yj s tx 216=panSem.Word n ->YgQ2 s p(w2n n)P.
 
 
End QbXA.
Module QbXB.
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
Import Qax Qbj Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ Qbw Qad QbI Qay QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qah Qbr QaM.
Import QtE QFx Qai ProtectedGlobal.
Import QEH Qbv Qcz QdI Qbi Q6l Qmd QcG Qc4 Qdx Qeu QuX QxK QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb QAA QzG Qb0y Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QbIj QbIk QvC Qgg Qiw Qa4 Qae QbIm Qrx Qc6 QbIl QbIn QqZ QbIo.
Import QbWn QbWo Qaai Qbm Qac QbWq QbWr.
Import Qc5 QbIi QaX Qbz QbWp QEA QOb Qa0 Qab QQ Qaw Qdg Qb2k QN3 QaN Qkg QbWm Qfw Qvg Qag Qgo Qaa QZ Qb2i QFg Q0N Qam QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Import QN3 Qb1q QQ QZ Qa0 QaN Qaa.
Import Base.
Import QfI Qah QcD QJ QT QN Qaf Qfw Qew Qax QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG Qac.
Import finite_map alist.
Import QN QT Qax Qao Qcl Qb4 QaK QdM QG Qam QcP QgE QgP QaT Qfe Qc5 QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qhi QoL Qak Qbb QQ QoV Qbr QbB QmT QiY QdU QaL Qae QaAD Qnh QaY QaG Qdr Qad QLV QeK Qem Qgh Qiv QfU Qdn Qgj QaH QcC Qxx QaQ Qly Qdi QZ Qdy Qlh QaRH QaN Qbp QJ Qah Qfw Qvg Qag QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ QnD Qaa QU Qam Qvh QSq QaN QaX Qd9 QCH QqZ QbWt QhQ Qan QaM Qai Qau QaXP QbWw QbX6 Qg5 QQ QN QT Qav QY Q6m Qaj Qab Qae QZ QPL QpH QbX7 QbWp QbWr QbX8 QbX9 QbIo Qb2k Qb2i Qbm QEA Qcf QbWm QbXA QFg Q0N QRv QN3 Qkg.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YDl:=Yfd "al_addrs".
Example array_cut_shapes:first_before YgQc YDl Yflb=Some Qc5.launch_tail/\
first_before(YgPo true)YDl(YgPr false)=Some(YgPq true) /\
record_store_prefix 6(strlit "te")200 YDl YbxB=Some YgQf/\
first_before YDl YDl YgQf=Some Yno/\
YDl YfS=false/\YDl YflZ=false/\YDl Yno=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example after_edit_shape:YgPr true=Seq Skip Yeb/\
Yeb=DecCall(strlit "te")One(strlit "te_new")[]YbxB.
Proof. split;reflexivity. Qed.
Local Abbreviation lookup:=(Yi guestFn_get_account).
Example price_array_shapes:YsR=Seq Skip YflY/\
YflY=DecCall(strlit "tx_blob_gas_used")One(strlit "calculate_total_blob_gas")[Var Local(strlit "tx")]YflZ/\
YflZ=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]Yflb/\
YDl YflY=false/\YDl Yeb=false/\
Qc5.launch_tail=YgPq false.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
End QbXB.
Module QbXC.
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
Import Qax Qbj Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ Qbw Qad QbI Qay QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qah Qbr QaM.
Import QtE QFx Qai ProtectedGlobal.
Import QEH Qbv Qcz QdI Qbi Q6l Qmd QcG Qc4 Qdx Qeu QuX QxK QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb QAA QzG Qb0y Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QbIj QbIk QvC Qgg Qiw Qa4 Qae QbIm Qrx Qc6 QbIl QbIn QqZ QbIo.
Import QbWn QbWo Qaai Qbm Qac QbWq QbWr.
Import Qc5 QbIi QaX Qbz QbWp QEA QOb Qa0 Qab QQ Qaw Qdg Qb2k QN3 QaN Qkg QbWm Qfw Qvg Qag Qgo Qaa QZ Qb2i QFg Q0N Qam QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Import QN3 Qb1q QQ QZ Qa0 QaN Qaa.
Import Base.
Import QfI Qah QcD QJ QT QN Qaf Qfw Qew Qax QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG Qac.
Import finite_map alist.
Import QN QT Qax Qao Qcl Qb4 QaK QdM QG Qam QcP QgE QgP QaT Qfe Qc5 QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qhi QoL Qak Qbb QQ QoV Qbr QbB QmT QiY QdU QaL Qae QaAD Qnh QaY QaG Qdr Qad QLV QeK Qem Qgh Qiv QfU Qdn Qgj QaH QcC Qxx QaQ Qly Qdi QZ Qdy Qlh QaRH QaN Qbp QJ Qah Qfw Qvg Qag QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ QnD Qaa QU Qam Qvh QSq QaN QaX Qd9 QCH QqZ QbWt QhQ Qan QaM Qai Qau QaXP QbWw QbX6 Qg5 QQ QN QT Qav QY Q6m Qaj Qab Qae QZ QPL QpH QbX7 QbWp QbWr QbX8 QbX9 QbIo Qb2k Qb2i Qbm QEA Qcf QbWm QbXA QFg Q0N QRv QN3 Qkg QbXB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YgQh {F}(s:state 64 F)(tx top:word 64):=w2n tx+400<=w2n top/\
forall q n,Yj s tx 208=panSem.Word q ->Yj s tx 216=panSem.Word n ->forall j,j<w2n n ->w2n(Ygr q(n2w j)24)+8<=w2n top.
Example environment_tx_slot:spine_slot YDl(strlit "tx")Yeb=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YgQi {F}(start e u:state 64 F)a hp:mapped start ->reached QG.entry_call start Yeb e ->caller_path YDl Yno u Yeb e ->Yo e hp ->w2n a+8<=w2n hp ->w2n hp<=w2n Yz ->memory u a=memory e a.
Proof.
intros M R9 P9 H9 Lo9 Hi9.
destruct array_cut_shapes as(_&_&Rs&Fn3&_&_&N3).
destruct price_array_shapes as(_&_&_&_&N5&_).
destruct after_edit_shape as(_&E10).
pose proof(YP _ _(proj1 M)_ _ R9)as Cp.
rewrite E10 in P9,R9;rewrite E10 in N5.
destruct(YPw _ _ _ _ _ _ _ _ _ N5 P9)as(pc9&ls9&rt9&v9&z9&Ent9&Run9&Edge9&P10).
pose proof Ent9 as(vs9&_&L9&_).
assert(Fn9:FLOOKUP Yh(strlit "te_new")=Some([],(Yi guestFn_te_new,One)))by(vm_compute;reflexivity).
pose proof(Yaj e _ _ _ _ _ _ _ _ Cp Fn9 L9)as ->.
destruct(new_environment_heap_prefix(set_locals ls9(dec_clock e))z9 v9 Cp Run9)as(ptr&Pp& -> &Older).
change(Yo e ptr)in Pp;unfold Yo in Pp,H9;rewrite H9 in Pp;injection Pp as<-.
assert(K9:memory z9 a=memory e a)by(apply Older;[change(w2n hp+200<=18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia|lia]).
pose proof(reached_child _ _ _ _ _ _ R9 Edge9)as R10.
lazymatch type of P10 with caller_path _ _ _ _ ?st=>set(b10:=st)in*end.
assert(Te:Ya b10(strlit "te")hp)by(unfold b10,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfJ _ _ _ _ _ P10)as(t11&Ev11&MG).
assert(Lt:w2n a<w2n hp)by lia.
assert(Fit:w2n hp+200<dimword 64)by(change(w2n hp+200<18446744073709551616);change(w2n hp<=2952790016)in Hi9;lia).
destruct(Yenj _ _ _ _ _ _ Rs b10 t11 hp a(path_mapped _ _ _ _ M R10)Te Lt Fit Ev11)as(mid&Visit&Tail&_&_&Words).
destruct environment_count_cut as(_&_&Check12).
destruct(Yenk _ _ _ _ Fn3 mid t11 Tail)as(u12&last&Path12&Rem&Mem&_).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ R10 Visit))as C11.
assert(No12:YbkD YgQf mid a(fun _=>false))by(intros f vs pc ls rt Bad;discriminate Bad).
pose proof(YgPe _ _ _ mid a _ _ _ _ C11(YcSu _ _ mid a C11 No12 8)Path12(reached_root _ _)Check12)as K12.
assert(Last:last=u12).
{ assert(Bm:before_mark YDl Yno=Skip)by(destruct Yno;cbn[before_mark];rewrite N3;reflexivity).
rewrite Bm,evaluate_eqn in Rem;cbn[evaluate_body]in Rem;injection Rem as<-;reflexivity. }
subst last.
transitivity(memory t11 a);[exact(f_equal(fun mm=>mm a)(eq_sym(f_equal fst MG)))|].
rewrite Mem,K12,Words;exact K9.
Qed.
Theorem YgQj {F}(start e u:state 64 F)tx top P:mapped start ->reached QG.entry_call start Yeb e ->caller_path YDl Yno u Yeb e ->Ya e(strlit "tx")tx ->YgQg e tx P ->YgQh e tx top ->
(exists hp,Yo e hp/\w2n top<=w2n hp/\w2n hp<=w2n Yz) ->Ya u(strlit "tx")tx/\YgQg u tx P.
Proof.
intros M R Pa Tx K(Top&Band)(hp&H&Th&Hl).
assert(Kept:forall a,w2n a+8<=w2n top ->memory u a=memory e a).
{ intros a A;exact(YgQi start e u a hp M R Pa H ltac:(lia)Hl). }
split;[unfold Ya in*;rewrite(YxA _ _ _ _ _ _ Pa environment_tx_slot);exact Tx|].
assert(Hd:forall d,d<=216 ->Yj u tx d=Yj e tx d).
{ intros d Dd;unfold Yj;apply Kept;rewrite Yq by(pose proof(w2n_lt top);lia);lia. }
intros q n Bq Bn;rewrite Hd in Bq,Bn by lia.
intros j J;destruct(K q n Bq Bn j J)as(kk&Mk&Pk);exists kk;split;[|exact Pk].
assert(Jw:w2n(n2w j:word 64)<w2n n)by(rewrite w2n_n2w,N.mod_small;[exact J|pose proof(w2n_lt n);lia]).
pose proof(Band q n Bq Bn(w2n(n2w j:word 64))Jw)as Bj;rewrite n2w_w2n in Bj.
rewrite(Kept _ Bj);exact Mk.
Qed.
End QbXC.
Module QbXD.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaa Qah Qbr QaM.
Import QtE QFx Qai ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu QbIi QuX QxK Qvg QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb Qaf QAA QzG Qb0y Qbz Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QZ QbIj QbIk QvC Qgg Qiw Qa4 Qfw Qae Qbp Qdg QbIm Qrx Qc6 QbIl QeH QaD QagY QbWn Qaai Qaaj QaxF QIu QtH QgU Qaae QbWq Qac.
Theorem YW0 {F}(start c:state 64 F)lower bo:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YfS c ->lower<=clock c ->FLOOKUP(globals c)(strlit "bo")=Some(ValWord bo) ->exists key log,w2n key+64<=w2n log/\w2n log+YJ<=w2n bo/\
forall p u,reached YfS c p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)) /\FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M B Prior Saved Root Time Name.
destruct(YSy _ _ start c lower admission_after_record M B Prior Saved Root Time)as(b&init&Bo&At&Heap&Path).
rewrite Name in Bo;injection Bo as<-.
destruct(YczA start init bo M B At Heap)as(key&log&L&H&Stable).
exists key,log;split;[exact L|split;[exact H|]];intros p u U;exact(Stable _ _(Yn _ _ _ _ _ _ Path U)).
Qed.
End QbXD.
Module QbXE.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc Qbm QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo QbT Qdq QL6 Qaa Qag.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst Ybf.
 
Import QeH Qagj QkR QmS Qbm Qcw Qau QcG QbT QZ QPH Qagk QtE Qmr.
Import SourceSemantics.
Definition YgQk(p:prog 64):=match p with panLang.Call _ f[Const w]=>bool_decide(f=strlit "track_ancestor_access" /\w=n2w 1)|_=>false end.
Example ancestor_after_block_record:forallb(cut_entry Yh2 YgQk Yvc)(functions guestAst)=true/\
Yfc Yh2 YgQk Yvc QG.entry_call=true/\
Yfc Yh2 YgQk Yvc Ys8=false/\
forallb(YaG YgQk QcG.writer_family)(functions guestAst)=true/\
excludes_site YgQk QcG.writer_family YtE=true/\
forallb(YaG YgQk YOx)(functions guestAst)=true/\excludes_site YgQk YOx Yp7=true/\
YgQk Yas=false/\YgQk(Seq Yp7 Ysj)=false/\YgQk Ys8=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgQl input ctxt s0 k s t lower bo off:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ys8 s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off+8<=88 ->evaluate(Ys8,s)=(None,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros D start M B Prior Saved At Time Bo Small Run.
destruct(YSy YgQk Ys8 start s lower ancestor_after_block_record M B Prior Saved At Time)as(b&initial&G&Located&Alloc&Path);rewrite Bo in G;injection G as<-.
destruct(YdXM input ctxt s0 k initial bo D M Located Alloc)as(bs&Older&Keep).
destruct(YdKD YgQk Ys8 start s lower ancestor_after_block_record M B Prior Saved At Time)as(b&h&G&Hp&Room);rewrite Bo in G;injection G as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yc5 s t None _ _ Run)as(body&ls&sh&v&z& (vs&Args&Look&Tick) &Exec&Frame&Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yi guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory(Yl t)(bo+n2w off)%w=memory s(bo+n2w off)%w);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(YcwI en z bs(n2w 1) (bo+n2w off)%w v(Keep _ _ Path)eq_refl
ltac:(rewrite Yq by(pose proof(w2n_lt h);lia);lia)Exec))end.
Qed.
End QbXE.
Module QbXF.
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
Import Qax Qbj Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ Qbw Qad QbI Qay QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qah Qbr QaM.
Import QtE QFx Qai ProtectedGlobal.
Import QEH Qbv Qcz QdI Qbi Q6l Qmd QcG Qc4 Qdx Qeu QuX QxK QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb QAA QzG Qb0y Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QbIj QbIk QvC Qgg Qiw Qa4 Qae QbIm Qrx Qc6 QbIl QbIn QqZ QbIo.
Import QbWn QbWo Qaai Qbm Qac QbWq QbWr.
Import Qc5 QbIi QaX Qbz QbWp QEA QOb Qa0 Qab QQ Qaw Qdg Qb2k QN3 QaN Qkg QbWm Qfw Qvg Qag Qgo Qaa QZ Qb2i QFg Q0N Qam QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Import QN3 Qb1q QQ QZ Qa0 QaN Qaa.
Import Base.
Import QfI Qah QcD QJ QT QN Qaf Qfw Qew Qax QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG Qac.
Import finite_map alist.
Import QN QT Qax Qao Qcl Qb4 QaK QdM QG Qam QcP QgE QgP QaT Qfe Qc5 QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qhi QoL Qak Qbb QQ QoV Qbr QbB QmT QiY QdU QaL Qae QaAD Qnh QaY QaG Qdr Qad QLV QeK Qem Qgh Qiv QfU Qdn Qgj QaH QcC Qxx QaQ Qly Qdi QZ Qdy Qlh QaRH QaN Qbp QJ Qah Qfw Qvg Qag QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG Qaa QU Qam Qvh QSq QCH QqZ QaM Qai QaXP QbWw QbX6 Qg5 QQ QN QT QY Q6m Qab Qae QZ QpH QbX7 QbWp QbWr QbX8 QbX9 QbIo Qb2k Qb2i Qbm QEA Qcf QbWm QbXA QFg QbXB QbXC QbWt Q7Q Q4y Qfl Qrh Qvu QjC Qaj Qav QhQ Qan Qco QbL.
Import QPL QnD Qc2 Qsv Qcw QbXD QbIi Qdg Qd9 QaX QJ Qgo QcG Qag QRv QN3 Qkg QaN Q0N Qaai Qau Qix QfR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition allocation_route:=spine_route YDl Yai.
 
End QbXF.
Module QbXG.
Import Qac Qbp QaN.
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
Import Parameters SourceSemantics.
Import Qbz Qxt QbXE Qb2M Qd9 Qag QoO Qqt QbW QaX QG QQ QN QT QJ QaM Qai Qab Qgo Qaa Qah Qa4.
Import alignment.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo Qdq QL6 Qaa Qag QtE QeH Qagj QkR QmS Qbm Qcw Qau QcG QbT QZ.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo Qdq QL6 Qaa Qag QeH Qagj QkR QmS Qbm Qcw Qau QcG QbT QZ QPH Qagk QtE Qmr.
Import SourceSemantics.
Import Qb2M QbXE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgQm {F}(start s t:state 64 F)lower bo x:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yemy s ->lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->evaluate(Yemy,s)=(None,t) ->memory t x=memory s x.
Proof.
intros M B Prior Saved At Time Bo Small Run.
destruct(YdKD Yemx Yemy start s lower fresh_after_block_record M B Prior Saved At Time)as(b&h&G&Hp&Room);rewrite Bo in G;injection G as<-.
assert(A:Y8 s).
{ eapply(YkO Yemx start s Yemy lower);try eassumption;try reflexivity;try solve[vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
destruct A as(hp&fp&sp&Ptr&Ord);rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yc5 s t None _ _ Run)as(body&ls&sh&v&z& (vs&Args&Look&Tick) &Exec&Frame&Loc).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "state_fresh_tx")=Some([],(Yi guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory(Yl t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>destruct(YbDL en z v x Ms Exec hp fp sp Ptr Ord ltac:(lia))as(next&P&O&Grow&Keep);exact Keep end.
Qed.
Theorem YgQn input ctxt s0 k s t lower x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ys8 s ->lower<=clock s ->
(forall bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->evaluate(Ys8,s)=(None,t) ->memory t x=memory s x.
Proof.
intros D start M B Prior Saved At Time Small Run.
destruct(YSy YgQk Ys8 start s lower ancestor_after_block_record M B Prior Saved At Time)as(b&initial&G&Located&Alloc&Path).
destruct(YdXM input ctxt s0 k initial b D M Located Alloc)as(bs&Older&Keep).
pose proof(Small bs(Keep _ _ Path))as Bx.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yc5 s t None _ _ Run)as(body&ls&sh&v&z& (vs&Args&Look&Tick) &Exec&Frame&Loc).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yi guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory(Yl t)x=memory s x);rewrite Frame.
lazymatch type of Exec with evaluate(_,?en)=_=>exact(proj2(YcwI en z bs(n2w 1)x v(Keep _ _ Path)eq_refl Bx Exec))end.
Qed.
 
Theorem YgQo input ctxt s0 k initial lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start(Seq Yek Yfu)initial ->lower<=clock initial ->exists b,reached QG.entry_call start YkM b/\
follows_route Yexm YkM b(Seq Yek Yfu)initial/\
forall x bo,(forall p u v,Yexp p=true ->reached YkM b p u ->reached QG.entry_call start p u ->evaluate(p,u)=(None,v) ->lower<=clock v ->memory v x=memory u x) ->
(forall s bs,reached YkM b Ys8 s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n x) ->FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo) ->w2n x+8<=w2n bo ->memory initial x=memory b x.
Proof.
intros D start M B U P Site Time.
destruct(YLt start initial M Site)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YtK _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)C Path)as Way.
exists b;split;[exact At|split;[exact Path|]].
intros x bo Sys Anc Bo Small.
assert(Same:forall(s t:state 64 HostMemory.HostMemory),Yy s=Yy t ->memory s x=memory b x ->memory t x=memory b x).
{ intros s t E Old;rewrite<-(f_equal fst E:memory s=memory t);exact Old. }
refine(proj2(Yexs _ b initial _ _ _(fun s=>memory s x=memory b x)Same _ Way(proj2 system_effects_checked)C(reached_root _ _))eq_refl).
intros p s t Mark R Step ClockBound Old;rewrite<-Old.
assert(Name:FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yal _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yny YkM=true)R));exact Bo).
pose proof(Yn _ _ _ _ _ _ At R)as Visit;pose proof(evaluate_clock _ _ _ _ Step)as T.
destruct(Yexr p Mark)as[->|[->|Early]].
- eapply YgQm;[exact M|exact B|exact U|exact P|exact Visit|lia|exact Name|exact Small|exact Step].
- exact(YgQn input ctxt s0 k s t lower x D M B U P Visit ltac:(lia) (fun bs H=>Anc s bs R H)Step).
- exact(Sys p s t Early R Visit Step ltac:(lia)).
Qed.
End QbXG.
Module QbXH.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad QbI Qay Qab.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qaf Qaa Qah Qbr QaM.
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg Q0N QZw QZ Qb1r QaC Qb2k Qkg QuT QbI Qbc.
Example address_allocation_after_record:forallb(cut_entry Yh2(Yfd "al_addrs")Yvc)(functions guestAst)=true/\
Yfc Yh2(Yfd "al_addrs")Yvc QG.entry_call=true/\
Yfc Yh2(Yfd "al_addrs")Yvc Yno=false/\
forallb(YaG(Yfd "al_addrs")QcG.writer_family)(functions guestAst)=true/\
excludes_site(Yfd "al_addrs")QcG.writer_family YtE=true/\
forallb(YaG(Yfd "al_addrs")YOx)(functions guestAst)=true/\excludes_site(Yfd "al_addrs")YOx Yp7=true/\
(Yfd "al_addrs")Yas=false/\(Yfd "al_addrs")(Seq Yp7 Ysj)=false/\(Yfd "al_addrs")Yno=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbXH.
Module QbXI.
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
Import Qax Qbj Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ Qbw Qad QbI Qay QaZ QdK QjC QdD QbT Qsv QaS QfE Qao QbL Qaj Qav Qah Qbr QaM.
Import QtE QFx Qai ProtectedGlobal.
Import QEH Qbv Qcz QdI Qbi Q6l Qmd QcG Qc4 Qdx Qeu QuX QxK QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb QAA QzG Qb0y Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QbIj QbIk QvC Qgg Qiw Qa4 Qae QbIm Qrx Qc6 QbIl QbIn QqZ QbIo.
Import QbWn QbWo Qaai Qbm Qac QbWq QbWr.
Import Qc5 QbIi QaX Qbz QbWp QEA QOb Qa0 Qab QQ Qaw Qdg Qb2k QN3 QaN Qkg QbWm Qfw Qvg Qag Qgo Qaa QZ Qb2i QFg Q0N Qam QJ QG QN QT Qaf Qbp QaC QU.
Import alignment.
Import QN3 Qb1q QQ QZ Qa0 QaN Qaa.
Import Base.
Import QfI Qah QcD QJ QT QN Qaf Qfw Qew Qax QaE1 Ql1 QdR Qiw Qao Qcl QGn QU QPf QaX QbC QG Qac.
Import finite_map alist.
Import QN QT Qax Qao Qcl Qb4 QaK QdM QG Qam QcP QgE QgP QaT Qfe Qc5 QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qhi QoL Qak Qbb QQ QoV Qbr QbB QmT QiY QdU QaL Qae QaAD Qnh QaY QaG Qdr Qad QLV QeK Qem Qgh Qiv QfU Qdn Qgj QaH QcC Qxx QaQ Qly Qdi QZ Qdy Qlh QaRH QaN Qbp QJ Qah Qfw Qvg Qag QU Qaf.
Import words alignment.
Import SourceSemantics Parameters.
Import QG Qaa QU Qam Qvh QSq QCH QqZ QaM Qai QaXP QbWw QbX6 Qg5 QQ QN QT QY Q6m Qab Qae QZ QpH QbX7 QbWp QbWr QbX8 QbX9 QbIo Qb2k Qb2i Qbm QEA Qcf QbWm QbXA QFg QbXB QbXC QbWt Q7Q Q4y Qfl Qrh Qvu QjC Qaj Qav QhQ Qan Qco QbL.
Import QPL QnD Qc2 Qsv Qcw QbXD QbIi Qdg Qd9 QaX QJ Qgo QcG Qag QRv QN3 Qkg QaN Q0N Qaai Qau Qix QfR.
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
Import QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam Qaa QG.
Import alignment.
Import Qb62 QtE Qagk.
Import SourceSemantics.
Import QU.
Import QoO QWI QaM Qbf QJP QVE QaX QbC Qmw QahJ QT QN QJ QEU QbW QaE Qat Qah Qgo Qax Qab QQ Qau Qcw Qai QcG QbT QZ Qbi Qam QG Qb62 QtE Qagk Qa1 Qa7 Qag QWS QaYe QnJ Qaa QaV Qsh Qb7 Qb63 Qac Qbp QaN.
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
Import Parameters SourceSemantics.
Import Qbz Qxt QbXE Qb2M Qd9 Qag QoO Qqt QbW QaX QG QQ QN QT QJ QaM Qai Qab Qgo Qaa Qah Qa4.
Import alignment.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo Qdq QL6 Qaa Qag QtE QeH Qagj QkR QmS Qbm Qcw Qau QcG QbT QZ.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import QfY Qbe Qah Qbu QA0 QdN Qbn Qbt QbX Qwa Qfl Qmd QaS QgM QcP QQ8 Qlk QagK QbB QSm QRb QagL QL6 QcX Qak QVg QCm QQS QagN QSt QaU QagS QagR QiA QagT QagX Qbv Qagf QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ QU Qbb QaP QgO QDq QbG QDw Qya Qai QbE QyF QfZ Qvr QEf QvE Qa4 Qau Q1V QaN Qbp Qcw Qab Qeu QaeN Qc1 QaMn Qagg QED QagV Q3z QagY QagU QaeL Qew Qad Qvu Qcf QbC QAd.
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Import words alignment.
Import QT QN QJ Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ QU QaP QgO QbC QDr QagU Qkc Qdx Qc4 QcG QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qkj Qbr Qam Qe6 QiT QaeN QAd Qdq QdJ Qab QL6 QtX Qgo Qbi Qa7 QeL QaT Qbv Qag QdI Qbb Qaf.
Import alist.
Import option.
Import QaB QT Qaai QagQ QaP QQ Qab Qaf QJ Qac Qfc QN Qae Qam Qad QagV QED Qagg QagX QagR QAt Qagi QEH Qii Qa7 Qgo Qdq QL6 Qaa Qag QeH Qagj QkR QmS Qbm Qcw Qau QcG QbT QZ QPH Qagk QtE Qmr.
Import SourceSemantics.
Import Qb2M QbXE.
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
Import Qpk ProtectedGlobal Qmx Qfz.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw Qc8 Qch Qam Qml Qae QmO QbW Qab QDX QaL QU Qak QY Qc5.
Import Qah5 QaXH QQJ Qhi Qay Qbw Qa2 QaG QaX Qau QbT QMC.
Import alignment.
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
Import Qpk ProtectedGlobal Qmx Qfz.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU QbE Qcw Qc8 Qch Qam Qml Qae QbT QmO QbW QaXH Qab QaX Qbw QDX QaG QaL QU Qak Qa2 QY Qc5 Qhi QMC Qqt Qah7 QOt QaXz QaP QaS Qdd Qd9 Qbp Qag Qgo Qbc Qa0 QZ Qdg Qah5 Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Import extra.
Import Qao Qcl Qax QbW QaXF QcP Qc5 QaB QMC QaX QmO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QwB.
Import lemmas.
Import QWI QJP QVE QbW Qbf QmO QbC QdP QaM Qa1 QDX Qdf Qmw QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QaX QbT QdS QcX.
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
Import Qc1 Qeu QcG Qbr QbT Qbi QaT Qgo Qcw Qai Qkr QjL QaXH Qau Qad QQ Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj Qix QfR Qzm Qf7 Qaw QU Qae.
Import lemmas.
Import panProps.
Import Parameters.
Import QTd QmO QDX QcV QaG QY Qak QaO Qag Qbc QJy QaXz QaS Qaa QaB Qdd QZ QaL Qah7 Qdm Qah Qay QaC Qlk Qah8 QaXI QaXJ QaP Qqt Qcw.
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
Import QG QJ Qax Qbj QQ Qqs Qan Qkc Qcd QcU Qj1 QmV QCH Qvh QFJ QaX Qbw QU QN QT Qaw Qad Qay Qab QaZ QdK QjC QdD QbT QfE Qao QbL Qaj Qav Qaf Qaa Qah Qbr QaM.
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qbi Q6l Qam Qmd QcG Qc4 Qdx Qeu Qbp Qdg Q0N QZw QZ Qb1r QaC Qb2k Qkg QuT QbI Qbc QbXF QGe QbXG QbWe QbXH QPL Qxt QaXI Qsv Qag Qgo QhQ QaS.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
 
Definition YgQp {F}(start:state 64 F)lower:=forall p u v be,Yexp p=true ->reached QG.entry_call start p u ->FLOOKUP(globals u)(strlit "be")=Some(ValWord be) ->evaluate(p,u)=(None,v) ->lower<=clock v ->memory v(be+n2w 32)%w=memory u(be+n2w 32)%w.
End QbXI.
Module QbXJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qah Qbz QcA Qax Qeq Qc8 QdK QjC QgX QgY Qht Qafa Qafe Qafc Qafd QaZ4 Qafh QafD QafC Qafg QbWg QbWh QeC QbWk QbWf Qbj QfB QaO Qao Qf8 Qaa QaGK Qaj Qav Qan Qaff Qfj Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QWI QJP QVE QbW Qbf QmO QbC QdP QaM Qa1 QDX Qdf Qmw QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QaX QbT QdS QcX QaB QaXH Qhi QQJ QcJ Qdd Qcf Qbp Qd9 QaL Qa0 Qai QbWl QbXI QaGJ QhQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Definition heads:=match Ycr3 with Seq a(Seq b(Seq c(Seq d(Seq e _))))=>[a;b;c;d;e] |_=>[]end.
Local Definition head_value i:exp 64:=match List.nth i heads panLang.Skip with panLang.Store _ e=>e|_=>panLang.Const(n2w 0)end.
Local Example prefix_shape:Ycr3=Seq(panLang.Store(be_address 0)(head_value 0))(Seq(panLang.Store(be_address 8)(head_value 1))
(Seq(panLang.Store(be_address 16)(head_value 2))(Seq(panLang.Store(be_address 24)(head_value 3))(Seq YbxE YbxG)))).
Proof. vm_compute. reflexivity. Qed.
Local Lemma environment_route:YdT6 YcrB Yow Yzb.
Proof. unfold YcrB;repeat first[apply YdT9|apply YdT7;[reflexivity|vm_compute;reflexivity|]]. Qed.
 
Theorem YgQq {F}(s t:state 64 F)hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(before_mark(YkG "execute_block")Yow,s)=(None,t) ->FLOOKUP(globals t)(strlit "be")=Some(ValWord hp) /\Yo t(Yab hp(n2w 120)) /\w2n hp+120<=w2n(Yab hp(n2w 120)).
Proof.
intros M P O Run.
change(evaluate(Seq panLang.Skip(Seq Yaum(Seq Ycqz Ycr3)),s)=(None,t))in Run.
destruct(Ya3 _ _ _ _ Run)as(i&S&R);rewrite evaluate_eqn in S;injection S as<-.
destruct(Ya3 _ _ _ _ R)as(b&Alloc&Rest).
destruct(Ya3 _ _ _ _ Rest)as(c&Clear&Writes).
destruct(Ycqy s b hp fp sp M P O Alloc)as(B&Pb&_&Fit&_).
assert(Mb:=YQ _ _ _ _ Alloc M).
assert(Room:w2n hp+120<dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 120)));lia).
pose proof(YQ _ _ _ _ Clear Mb)as Mc.
destruct(YbE _ _ _ _ _ Clear Logic.I)as(vs&pc&ls&sh&val&mid&Args&Look&Body&_& ->).
cbn[OPT_MMAP eval]in Args;rewrite B in Args;injection Args as<-.
destruct(Y48 b mid 120 hp pc ls sh val ltac:(vm_compute;reflexivity)eq_refl(proj1 Mb)Look(proj1(proj2(proj2(proj2(proj2(proj2 O))))))ltac:(lia)Body)as(G&_).
assert(Gc:globals(set_locals(locals b)mid)=globals b)by exact G.
assert(Bc:FLOOKUP(globals(set_locals(locals b)mid))(strlit "be")=Some(ValWord hp))by(rewrite Gc;exact B).
rewrite prefix_shape in Writes.
destruct(YgPb _ _ 0 _ _ hp ltac:(lia)Mc Bc Room Writes)as(d1&W1&M1&L1&G1&_).
destruct(YgPb _ _ 8 _ _ hp ltac:(lia)M1 ltac:(rewrite G1;exact Bc)Room W1)as(d2&W2&M2&L2&G2&_).
destruct(YgPb _ _ 16 _ _ hp ltac:(lia)M2 ltac:(rewrite G2,G1;exact Bc)Room W2)as(d3&W3&M3&L3&G3&_).
destruct(YgPb _ _ 24 _ _ hp ltac:(lia)M3 ltac:(rewrite G3,G2,G1;exact Bc)Room W3)as(d4&W4&M4&L4&G4&_).
destruct(Ya3 _ _ _ _ W4)as(u&Put&Tail).
pose proof(proj2(Ybl _ _ _ _ Put))as Gu.
assert(Bu:FLOOKUP(globals u)(strlit "be")=Some(ValWord hp))by(rewrite Gu,G4,G3,G2,G1;exact Bc).
destruct(YbxL F u t hp(YQ _ _ _ _ Put M4)Bu Room Tail)as(Gt&_).
assert(All:globals t=globals b)by(rewrite Gt,Gu,G4,G3,G2,G1;exact Gc).
split;[rewrite All;exact B|split;[unfold Yo;rewrite All;exact(proj1 Pb)|exact Fit]].
Qed.
 
End QbXJ.
Module QJi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import option.
Import asm.
Import Qaf Qah Qbz QcA Qax Qeq Qc8 QdK QjC QgX QgY Qht Qafa Qafe Qafc Qafd QaZ4 Qafh QafD QafC Qafg QbWg QbWh QeC QbWk QbWf Qbj QfB QaO Qao Qf8 Qaa QaGK Qaj Qav Qan Qaff Qfj Qak QY Qae QN QT QU QQ Qab QG QJ Qml Qam Qay QaY Qau QkR QPL QWI QJP QVE QbW Qbf QmO QbC QdP QaM Qa1 QDX Qdf Qmw QoO Qdg Qbw QaXG QMC Qch QaP QaS QZ QwB Qad QaX QbT QdS QcX QaB QaXH Qhi QQJ QcJ Qdd Qcf Qbp Qd9 QaL Qa0 Qai QbWl QbXI QaGJ QhQ.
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
Import QT QN Qae Qad Qcd QaB QQ QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD Qcz Qdq Qbr Qc1 Qdx Qc4 Qaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qan Qc9 QcE Qyl QjC QdK Qdl QaT QeL QbC QaB QxM Qxj Qp3 QqW Qrh Qfy Qbi Qm2 QQK Qcz Qjg Qii Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbT QT Qag QaT Qa7 QaD Qbi QQ Qaf QJ QfC QaS QbE QaZI QbC Qaa QN QG QAR Qbv Qc1 Qda Qae Qam Qay Qad.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG QgM QfZ Qck Qaa QlG QmD QmE Qjf Qdy QcQ Qdi QdO Qae QlI Qiw Qjm Qac Qdn Qgj QiU QaS QhS QfU QfF.
Import alignment.
Import QmC Qdk Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qaq Qgh QdB Qef Qb3 Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QcC Qol Qqh QnH QmF Qws Qbm QlD QvQ Qlh QbQ QaH QaQ QaB Qak Qd4 Qag QA3 QfS Quo QcK QDH Qip Qbd Qsb QY QDY QDZ Qab QD8 Qbp Qcf QDy Qe8 QaN Qcd Qau QbH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfj QaX5 QaO6 Qhk Qbi Qa7 Qf3 Qaa QJ Qaf Qao Qax QaT QG QfB QaO QcD Qah QT QN QU QcX Qbj Qqo QY QcV Qc9 QaX QaZ1.
Import SourceSemantics.
Import QaX4 Qdl QcE Qan Qae Qad QeV QgD QgL QaX6 Qaj Qhf QbXJ Qii Qb7 QeH QeB QaD QaZ1 Qcf Qah Qd9 Qag QdK Qbv Qcz Qjg Qa7 Qmd QcG QdD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YgQr input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yeo st ->exists bs stop,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\Yo st stop/\w2n bs+80<=w2n stop.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Yko _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yeo<>Call(Some(None,None))(strlit "state_init")YGK)by(vm_compute;discriminate);congruence. }
destruct(YbE _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yh)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yh(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yi guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0)by exact(YkH _ _ _ _ Returned).
assert(E:reached QG.entry_call start(Yi guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
destruct(YcRz _ _ _(path_mapped _ _ _ _ M E) (YbL0 input ctxt s0 k D _ E)Run)as(base&stop&B&_&H&_&Lo&_).
exists base,stop;split;[exact B|split;[exact H|exact(proj1 Lo)]].
Qed.
Example header_observer_checked:List.forallb(YaG YcyQ YGR)(functions guestAst)=true/\
List.forallb(YaG YcyQ QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YgQs {F} a b(s u:state 64 F):code s=Yh ->YcyQ(Seq a b)=false ->excludes_site YcyQ YGR a=true ->reached(Seq a b)s YxO u ->exists t,evaluate(a,s)=(None,t) /\reached b t YxO u.
Proof.
intros C Off Clean Path;assert(Mark:YcyQ YxO=true)by(vm_compute;reflexivity).
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 header_observer_checked)_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
 
Theorem YgQt {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YxO u ->Yo u base ->exists buf,w2n buf+64<=w2n base/\forall p st,reached YxO u p st ->FLOOKUP(globals st)YaH=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry YxO u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YgQs Yf3 _ entry u(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YgQs Ymr _ a u(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YgQs YmX _ b u(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YgQs mpt_ssz_start _ c u(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YgQs YCX _ d u(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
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
assert(Within:keeps_key YaH Ys1 YxO=true)by(vm_compute;reflexivity).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YjJ(Yky(w2n buf+64))u).
{ refine(Ynf YEQ e(w2n buf+64)Ce _ YcyQ(proj2 header_observer_checked)Marks Writes Floor YxO u T5 eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct End as(q&Q&Fit);unfold Yo in Hp;rewrite Hp in Q;injection Q as<-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yal _ _ Closed _ _ _ _(YP _ _(proj1 M)_ _ Path)Within Visit)).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.
Example location_keys_checked:forallb(Qag.entry_ok sk_key Ydm)(functions guestAst)=true/\
forallb(Qag.entry_ok(strlit "journal")Ydm)(functions guestAst)=true/\
forallb(Qag.entry_ok(strlit "bs")Ydm)(functions guestAst)=true/\
forallb(Qag.entry_ok YaH Ys1)(functions guestAst)=true/\
forallb(Qag.entry_ok Yhy YKp)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma environment_route:YdT6 YcrB Yow Yzb.
Proof. unfold YcrB;repeat first[apply YdT9|apply YdT7;[reflexivity|vm_compute;reflexivity|]]. Qed.
 
Definition YgQu {F}(before:state 64 F)(a:word 64):=w2n YG<=w2n a/\
(forall ws,FLOOKUP(globals before)Yhy=Some(ValWord ws) ->w2n ws+640<=w2n a) /\
(forall buf,FLOOKUP(globals before)YaH=Some(ValWord buf) ->w2n buf+64<=w2n a) /\
(forall key,FLOOKUP(globals before)sk_key=Some(ValWord key) ->w2n key+64<=w2n a) /\
(forall log,FLOOKUP(globals before)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n a) /\
(forall bs,FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n a).
Theorem YXN input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall before,reached QG.entry_call start Yoc before ->lower<=clock before ->exists be hp,FLOOKUP(globals before)(strlit "be")=Some(ValWord be) /\Yo before hp/\w2n(be+n2w 32)%w+8<=w2n hp/\
YhA start(be+n2w 32)%w/\YgQu before(be+n2w 32)%w.
Proof.
intros D start Prior Saved before A Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YdTQ start before(proj1 M)A)as(h&en&ret&fin&H&En&Whole&Resume&To&SiCall).
set(resumed:=set_var(strlit "hdr")ret(set_locals(locals h)fin))in*.
destruct(YdSN start en(proj1 M)En)as(h2&bindings&rt&To2&Act&Eq).
destruct(YdSK input ctxt s0 k h2 D To2)as(hdr&si&pl&arr&n&Ptr&Cap&Table&Si&Obj&Low&Room&Arr&Count&Bound&Ord&Size&Values).
destruct(YdTN input ctxt s0 k h2 si pl D To2 Si Obj)as(SiFront&Gap&SiDigit&Keys).
assert(Fn:FLOOKUP Yh(strlit "payload_header")=Some([(strlit "si",One)],(Yf6,One)))by(vm_compute;reflexivity).
assert(Ar:extra.OPT_MMAP(eval h2)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(Yo3 h2 _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To2)Fn Act Ar)as(_&Bd);subst en;subst bindings.
match type of En with reached _ _ _ ?e=>assert(SiE:Ya e(strlit "si")si)end.
{ unfold Ya;cbn;first[reflexivity|vm_compute;reflexivity]. }
destruct(YgPP input ctxt s0 k _ fin hdr si pl arr n ret lower D En Ptr Cap Table SiE Obj Low Room Arr Count Bound Ord Size Values Keys Gap Prior Saved Whole ltac:(pose proof(YaE _ _ _ _ To)as T;change(clock before<=clock fin)in T;lia))as(-> &st&raw&Rst&Raw&Hst&W&Fl).
destruct(YgOy start st(proj1 M)Rst)as(en3&si3&pl3&raw3&En3&Si3&P3&R3&Raw3).
unfold Ya in Raw3;rewrite Raw in Raw3;injection Raw3 as E3;subst raw3.
destruct(YdSN start en3(proj1 M)En3)as(h3&ls3&rt3&To3&Act3&Eq3).
pose proof(YgPT start h3 h2(proj1 M)To3 To2)as ->.
destruct(Yo3 h2 _ _ _ _ _ _ _ _[ValWord si] (YP _ _(proj1 M)_ _ To2)Fn Act3 Ar)as(_&Bd3);subst en3;subst ls3.
unfold Ya in Si3,SiE;rewrite SiE in Si3;injection Si3 as E3;subst si3.
unfold Yj in P3,R3;rewrite(proj1 WORD_ADD_0)in P3,R3.
change(memory h2 si=Word pl3)in P3;rewrite Obj in P3;injection P3 as E3;subst pl3.
change(memory h2 pl=Word raw)in R3.
destruct(YgPU input ctxt s0 k h2 D To2 si pl Si Obj)as(raw' &R' &FrontRaw&G').
rewrite R' in R3;injection R3 as ->.
assert(RawBound:w2n(raw+n2w 32)%w+27<=w2n hdr)by lia.
assert(Top:w2n(hdr+n2w 40)%w=w2n hdr+40)by(apply Yq;change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Slot:w2n(hdr+n2w 24)%w=w2n hdr+24)by(apply Yq;change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:YaJ(w2n(hdr+n2w 40)%w)(globals resumed))by(rewrite Top;exact Fl).
destruct(YdTE start resumed before(hdr+n2w 40)%w lower M Base Prior Saved Cut Resume To Heap)as(v&Root&_&Next&Arenas&Floor&Earlier).
destruct(YcyX start v Yna M Base(YGW _ _ D)eq_refl Root)as(ws&HpW&Wv).
assert(WsLow:w2n ws+640<=w2n(hdr+n2w 24)%w)by(pose proof(SiDigit ws HpW);lia).
destruct(YdTG input ctxt s0 k v before(hdr+n2w 40)%w(w2n(hdr+n2w 24)%w)D Root Next Arenas Floor(ex_intro _ ws(conj Wv WsLow)))as(env&E&Rest&Ae&Words).
destruct(YdTK start env before(hdr+n2w 40)%w lower M Base Prior Saved Cut E Rest Ae)as(Ab&_).
rewrite Top in Ab.
assert(Kenv:memory env(hdr+n2w 24)%w=Word(raw+n2w 32)%w).
{ rewrite(Words(hdr+n2w 24)%w(N.le_refl _)ltac:(lia)ltac:(lia)),(Earlier(hdr+n2w 24)%w ltac:(lia)ltac:(lia));exact W. }
pose proof(path_mapped _ _ _ _ M E)as Me.
destruct(Ycuq start env lower M Base Prior Saved E ltac:(pose proof(YaE _ _ _ _ Rest);lia))as(hp&fp&sp&P&O).
destruct Ae as(ptr&Pp&Lo&_);rewrite(proj1 P)in Pp;injection Pp as<-.
destruct(environment_route _ env before(proj1 Me)Rest)as(t&Path&Tail).
pose proof(YdJ _ _ _ _ _ Path)as At.
pose proof(YdTI t before(YP _ _(proj1 Me)_ _ At)Tail)as ->.
destruct execute_from_setup as(_&U&Ch&_).
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ _ _ U Ch(proj1 Me)Path))as(last&Run&Mg).
destruct(YgQq env last hp fp sp Me P O Run)as(Be&Ht&Grow).
unfold Yo in Ht;rewrite(f_equal snd Mg:globals last=globals before)in Be,Ht.
assert(HpLim:w2n hp<=scratchStart)by exact(proj1(proj2 O)).
assert(Off:w2n(hp+n2w 32)%w=w2n hp+32)by(apply Yq;change scratchStart with 2952790016 in HpLim;change(dimword 64)with 18446744073709551616;lia).
 
pose proof(YP _ _(proj1 M)_ _ To2)as C2.
destruct(YeG _ _ _ _ _ _(proj1 header_scan_checked) (proj1 M)To2)as(sti&Reach&Route).
pose proof(YP _ _(proj1 M)_ _ Reach)as Cst.
destruct(YfJ _ _ _ _ _(YtK _ _ _ _ _ sti h2(proj1 header_scan_checked) (proj1(proj2 header_scan_checked))Cst Route))as(mid&RunB&MgB).
pose proof(Yf7 _(@Yhb _)_(proj2(proj2 header_scan_checked))_ _ _ Cst RunB)as MgS.
assert(Gh:globals h2=globals sti)by(change(snd(Yy h2)=snd(Yy sti));rewrite<-MgB,MgS;reflexivity).
destruct(YAU start sti M Base Reach)as(buf&log&stop& (Sk&J&_&Ps) &Gbl&Glog&_).
destruct(YgQr input ctxt s0 k sti D Reach)as(bs&stop' &Bs&Ps' &Gbs).
unfold Yo in Ptr,Ps';rewrite Gh in Ptr;rewrite Ptr in Ps,Ps';injection Ps as<-;injection Ps' as<-.
destruct(YgQt start h2 hdr M Base To2 ltac:(unfold Yo;rewrite Gh;exact Ptr))as(nib&Gnib&Nk).
pose proof(Nk _ _(reached_root _ _))as N2.
destruct location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
 
assert(Carry:forall key allowed val,forallb(Qag.entry_ok key allowed)(functions guestAst)=true ->keeps_key key allowed Yf6=true ->keeps_key key allowed Qf8.constructor_tail=true ->FLOOKUP(globals h2)key=Some val ->FLOOKUP(globals before)key=Some val).
{ intros key allowed val Cl K1 K2 V.
rewrite(proj2(Yal _ _ Cl _ _ _ _(YP _ _(proj1 M)_ _ Resume)K2 To)).
change(FLOOKUP(globals fin)key=Some val).
rewrite(Yar _ _ Cl(Yf6,_) (YP _ _(proj1 M)_ _ En)K1 _ _ Whole);exact V. }
assert(SkB:FLOOKUP(globals before)sk_key=Some(ValWord buf))by(apply(Carry _ _ _ CSk);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Sk]).
assert(JB:FLOOKUP(globals before)(strlit "journal")=Some(ValWord log))by(apply(Carry _ _ _ CJ);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact J]).
assert(BsB:FLOOKUP(globals before)(strlit "bs")=Some(ValWord bs))by(apply(Carry _ _ _ CBs);[vm_compute;reflexivity|vm_compute;reflexivity|rewrite Gh;exact Bs]).
assert(NB:FLOOKUP(globals before)YaH=Some(ValWord nib))by(apply(Carry _ _ _ CNib);[vm_compute;reflexivity|vm_compute;reflexivity|exact N2]).
assert(WB:FLOOKUP(globals before)Yhy=Some(ValWord ws)).
{ rewrite(proj2(Yal _ _ CWs _ _ _ _(YP _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yhy YKp Yna=true)Next));exact Wv. }
 
clear - Be Ht Off Grow SiDigit SiFront Gap Low Room WsLow Slot Top Lo Gnib Gbl Glog Gbs WB NB SkB JB BsB.
exists hp,(Yab hp(n2w 120));split;[exact Be|split;[exact Ht|split;[rewrite Off;lia|split]]].
{ intros w Hw;pose proof(SiDigit w Hw);rewrite Off;lia. }
unfold YgQu;rewrite !Off;split;[lia|split;[intros w Hw;rewrite WB in Hw;injection Hw as<-;lia|split;[intros w Hw;rewrite NB in Hw;injection Hw as<-;lia|split;[intros w Hw;rewrite SkB in Hw;injection Hw as<-;lia|split;[intros w Hw;rewrite JB in Hw;injection Hw as<-;lia|intros w Hw;rewrite BsB in Hw;injection Hw as<-;lia]]]]].
Qed.
End QJi.
Module QbXK.
Import QaM Qab QbWe QJi Qca Qaj Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbF Qar Qai QbT Qe9 QaK QU Qaa Qac QN QT Qaf QJ QQ QG Qag Qaz Qb7 Qa7 Qbv Qb2 QaB QTK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YgQv args sys input ctxt s0 k b lower bo arr pl rows n bs cell be:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->lower<=clock b ->YbR b bo arr pl rows n bs cell ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->YyB args b sys ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->w2n(YE bs)+64<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
destruct(YXx start b lower M(Yae _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(YaE _ _ _ _ ToB)as Tbb.
destruct(YXN input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env&hpE&Be&Hp&Room&_&Loc).
rewrite BeB,Be in Name;injection Name as<-.
intros(vs&fn&ls&rt&_&_&Es)Root.
destruct(YmG input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
destruct location_keys_checked as(CSk&_).
rewrite(proj2(Yal _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key Ydm Yoc=true)ToB))in Sk.
exact(proj1(proj2(proj2(proj2 Loc)))_ Sk).
Qed.
End QbXK.
Module QbXL.
Import Qaz QmA Qaq.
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
Import QbMY QDN QbNW QY QT Qag QUe QRq QGZ QayV QayU QAS QGc Qxq Qr8 QaJ QZ Qap QayX Qwo QaD Qaww QQ Qbk Qab Qai Qcr Qce Qaf Qc2 QJ Qah Qaa Q8D QN QG QaQ Qea Qayz QbN2 QbN1.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Definition YgQw(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder fence first:Prop:=exists kb,FLOOKUP(globals(Y5I start))Yef=Some(ValWord kb) /\
w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\
(forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory s a).
Theorem YgQx input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya5 s ev rec ->
(forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab) ->Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t/\YgQw start s t bs pl rows n bo arr tx log builder fence first/\(forall a,YB tx 72 a \/YB fence(w2n first-w2n fence)a ->memory t a=memory s a) /\Ya5 t ev rec.
Proof.
intros D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeYF input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YKh input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s y/\forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->memory y a=memory s a).
assert(KeepTx:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords(Pair&Old);split.
- refine(YfyF s x y bs pl rows n bo arr tx log builder msg fence first Pair _).
destruct Frame as[Eq|(Mx&Dm&Byte&Keys&Idx)].
+exact(YfyG x y bs pl rows n bo arr tx log builder msg fence first Eq).
+exact(YfyE x y bs pl rows n bo arr tx log builder msg fence first Mx Before After Dm Byte Keys Idx LowWords).
- intros i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Offset as(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YB in Cell.
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ destruct Result as(Rt& (Pt&Same) &StackT).
split;[exact Rt|split;[exact Pt|]].
split;[exists kb;exact(conj Init(conj(proj1 Order)(conj KeyGap Same)))|split;[|exact StackT]].
intros a W;apply Same;exact(Yfzt bs pl rows n bo arr tx log builder fence first kb a ltac:(lia)Before KeyGap After TF W). }
refine(Y8e Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(Yh7 s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yfzu start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Py&Fields&St).
split;[exact Ry|split;[|exact St]].
split;[exact(YfyF s h y bs pl rows n bo arr tx log builder msg fence first(YfyG s h bs pl rows n bo arr tx log builder msg fence first Eq)Py)|].
intros i Offset;rewrite Fields by exact Offset;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s).
Qed.
Theorem YgQy input ctxt s0 k sys s t bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->Ycl s ->Yb1 s tx ->Yby s msg ->YjM s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->YjM t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t/\YgQw start s t bs pl rows n bo arr tx log builder fence first/\Ycl t/\Yb1 t tx/\Yby t msg.
Proof.
intros D start main M Base Sys Path Time U P After(ev&rec&Fr&Lim&Gap&Stack)Fields Warm(prior& (rn&L&Facts) &Bound)Fetch Run.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot.
pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(YgQx input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower floor kbuf address lo L
D M Base Sys Path Time U P After Fr Gap Lim Stack Floor(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Fetch Run)as((next& (c&Post) &End) &Pair&Saved&Same&Final).
split.
2:{ split;[exact Pair|split;[exact Saved|]].
split;[exists ev,rec;exact(conj Fr(conj Lim(conj Gap Final)))|].
pose proof Post as(_&_&_&_& (hp&_&_&_&_&_&_&_&TF&FM&MF&FH&_) &_).
pose proof(w2n_lt hp).
split.
- apply(YhK s t tx Fields);intros spec In;apply Same;left.
pose proof(YNg spec In);unfold YB;rewrite Yq by lia;lia.
- refine(Yrv s t msg ltac:(lia)_ Warm).
intros a In;apply Same;right;unfold YB in*;lia. }
exists next;split;[exists c,L;exact Post|exact End].
Qed.
End QbXL.
Module QbXM.
Import Ast.
Import SourceSemantics.
Import Qb86 Qb87 QG QJ QT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import HostMemory.
Import Q62 QbXL QbNW QB0 Qb4n QfJ QaD Qaz QZ.
Open Scope N_scope.
Theorem YgQz input ctxt s0 k p(sys:state 64 HostMemory.HostMemory)head s t bs pl rows n bo arr tx log builder fence first cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys p head ->YLV start pl ->Y8i sys bo arr pl rows n bs cell ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
(forall a,Yf2A head bs pl bo a ->memory s a=memory head a) ->YgQw start s t bs pl rows n bo arr tx log builder fence first ->forall a,Yf2A head bs pl bo a ->memory t a=memory head a.
Proof.
intros D start Sys At Low((_&_&PL&_) & (idx&hp&key&j&hdr&tab&_&_&J&_&_&_&End&BA&_) &_)Journal Earlier(kb&Init&Bs&Key&Saved).
rewrite Journal in J;injection J as<-.
specialize(Low kb Init).
pose proof(w2n_lt arr).
intros a E;rewrite<-(Earlier a E);apply Saved.
destruct(Yf2B head bs pl rows n log bo arr builder tx a ltac:(lia)ltac:(lia)E)as(b&len&R&W).
assert(Away:w2n kb+32<=w2n a/\(w2n a+8<=w2n bs \/w2n bo<=w2n a)).
{ destruct E as[E|(_&Below&_&Work&_)].
- destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- pose proof(proj2(proj1(Yf28 input ctxt s0 k sys p head a D Sys At)Work)kb Init);lia. }
split;[right;lia|split;[lia|split;[lia|]]].
exists b,len;split;[left;left;exact R|exact W].
Qed.
End QbXM.
Module QbXN.
Import panLang.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QbRA Qhr QU QwM Qcv QhU QmY Qde QcW FrameIterationWork Qba Qa1 QQ Qcg Qab QaC QJ Qac QN.
Open Scope N_scope.
Local Opaque Yh evaluate.
 
Definition YgR0 {F}(x y:state 64 F):Prop:=exists mid fin ep en z,reached YU x Ybu mid/\Yl mid=Yl x/\
Ya mid(strlit "done")(n2w 1) /\evaluate(Ybu,mid)=(None,fin) /\
~Ya fin(strlit "go")(n2w 0) /\y=YcQ x fin(strlit "done") /\
evaluate(epilogue_call,mid)=(None,ep) /\eval ep YkZ=Some(ValWord(n2w 0)) /\
reached Ybu mid YfN ep/\evaluate(YfN,ep)=(None,fin) /\
Yl en=Yl ep/\reached YfN ep Qcv.finish_body en/\
((exists rv,evaluate(Qcv.finish_body,en)=(Some(panSem.Return rv),z) /\Yl fin=Yl z) \/
(exists exn,evaluate(Qcv.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\
exists h u,Yl h=Yl z/\evaluate(YwS,h)=(None,u) /\Yl fin=Yl u)).
Theorem continuing_cleanup {F}(x y:state 64 F)j:mapped x ->evaluate(YU,x)=(None,y) ->Yam Yap y=true ->YbP x y j ->YgR0 x y.
Proof.
intros M Run Next(mid&fin&work&Sel&Done&Same&End&_).
assert(At:reached YU x Ybu mid).
{ change YU with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfX Ybu)).
eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Sel)]. }
assert(Eq:y=YcQ x fin(strlit "done")).
{ change(evaluate(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YfX Ybu),x)=(None,y))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(YfX,?st)]=>change(evaluate(YfX,st)=(None,mid))in Sel end.
rewrite Sel,End in Run;rewrite(proj2(bool_decide_spec _)eq_refl)in Run;now injection Run. }
assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Eq in Next;destruct(YeL _ Next)as(w&Guard&Pos&_).
pose proof(YcI x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity. }
destruct(Yevr mid fin Done End)as(ep&_&Epi& [(Stop&_)|(Test&Arm&Eval)]);[contradiction|].
destruct(YgAl ep fin(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Arm)Eval)as(en&z&Frame&Visit&Exit).
exists mid,fin,ep,en,z;do 12(split;[assumption|]);exact Exit.
Qed.
End QbXN.
Module QbXO.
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
Import QY QT Qag QU QRo Qe5 Qd2 Qcc QaJ QZ QbD Qap QaF QaU QQ Qbk QaE Qce QJ Qac Qil QN QGf QbEw Qat Qgx.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
 
Lemma YgR1 {F} (op:N) (Kind:List.In op Yfb7)main(start a out:state 64 F)ev rec watch:Ya5 a ev rec ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YeF ev rec watch ->let Q:=fun y:state 64 F=>memory y watch=memory a watch/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y in(forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl a ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->memory y watch=memory a watch) ->evaluate(YA,a)=(None,out) ->YF out ev/\memory out watch=memory a watch.
Proof.
intros Live Site Fetch M Fe Gap Hand Q Body Call.
set(en:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[now rewrite(f_equal(@memory 64 _)SF:memory y=memory x)|].
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl a ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yh)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yi(YuI op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yar _ _ Table(Yi(YuI op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(conj Ez Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YnS entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ez|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Words watch Hand);exact Qz.
Qed.
Definition Y5n(ev x:word 64):=x=(ev+n2w 112)%w \/w2n ev+280<=w2n x.
Lemma YgR2 {F} main(start s t:state 64 F)ev rec:Ya5 s ev rec ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start(Yi guestFn_op_selfdestruct)h ->Yl h=Yl s ->evaluate(Yi guestFn_op_selfdestruct,h)=(r,y) ->Yaf r ->forall x,Y5n ev x ->memory y x=memory s x) ->evaluate(YA,s)=(None,t) ->YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros St Site Fetch M Fr Gap Body Run.
assert(Watch:forall x,Y5n ev x ->YF t ev/\memory t x=memory s x).
2:{ destruct(Watch _(or_introl eq_refl))as(A&W);exact(conj A(conj W(fun x H=>proj2(Watch x(or_intror H))))). }
intros x Where.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold Y5n in Where;destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:YeF ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
exact(YgR1 255(or_intror(or_introl eq_refl))main start s t ev rec x St Site Fetch M Fr Gap Hd(fun h y r Hit Eq Eval Good=>Body h y r Hit Eq Eval Good x Where)Run).
Qed.
End QbXO.
Module QbXP.
Import Base Classical.
Import words.
Import panSem panProps.
Import HostMemory.
Import QbW5 QbWU QbWV QY QaF Qm5 Qbx Qcg Qba FrameIterationWork QaK Qa1.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YvC(s:S)msg bs:Prop:=forall ev,YF s ev ->Yyi s ev msg bs.
Lemma YgR3(head:S)msg bs dst:
(forall ev,YF head ev ->Yj head ev 112=panSem.Word msg) ->Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->YvC head msg bs.
Proof.
intros Slot To End.
intros ev A;refine(YgOX head head ev msg bs dst To End _ A).
intros[(child&Act&Bad)|Bad];[exact(Bad(Slot child Act))|exact(Bad eq_refl)].
Qed.
 
Definition YgR4(head:S)msg bs(Filter:S->S->Prop)cut(C G:S->Prop):Prop:=exists x y ev,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
cut<=clock y/\clock y<clock x/\C x/\G x/\C y/\G y/\
YvC(dec_clock x)msg bs/\YF y ev/\~Yyi y ev msg bs/\
Filter(dec_clock x)y/\
(~YF x ev \/Yj y ev 112<>Yj x ev 112 \/exists pm,Yj x ev 112=panSem.Word pm/\Yj y pm 32<>Yj x pm 32).
End QbXP.
Module QbXQ.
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
Import QIx QbXO QbWa QbXP QbP QY Qhr Qag Qe5 Qd2 Qf5 QZ QbD QaF QQ Qcr Qce Qac Qah QoF QN Qdv Qgx Qae Qay.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgR5(s t:S)tx msg hp bs:Yo t hp ->w2n hp<=scratchStart ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->mapped s ->Ycl t ->evaluate(YwS,s)=(None,t) ->Yfx s t tx msg/\ (YvC s msg bs ->YvC t msg bs).
Proof.
intros Hp Cap Msg Tx Ms Stack Run.
destruct(YbE _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "frame_exception")=Some([(strlit "err",One)],(YmF,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yar k allow _(YmF,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:Ybh en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(YtI en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
assert(H:Yo s hp).
{ unfold Yo in Hp;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Hp.
rewrite Keys in Hp;[exact Hp|unfold YiF,Yl2;cbn;tauto]. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
assert(Keep:Yfx s(set_locals(locals s)u)tx msg).
{ refine(YgOg s _ tx msg hp hp H Hp(N.le_refl _)D Byte _).
intros p Cell;apply Words;pose proof(YgOf s tx msg hp H Msg Tx p Cell);lia. }
split;[exact Keep|].
intros Loc e Active;unfold YF in Active;change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord e))in Active.
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Ev in Active;injection Active as<-.
destruct(Loc ev A)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr.
destruct(YnS en u ev rec err rv[]eq_refl Ms E A C Fr Gap eq_refl Body)as(_&High).
assert(W:forall x,Y5n ev x ->memory u x=memory s x).
{ intros x Where.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(unfold Y5n in Where;destruct Where as[->|Above];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
assert(Hd:YeF ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro Eq;apply(f_equal w2n)in Eq;lia]).
exact(High x Hd). }
split;[unfold Yj;cbn[set_locals memory];rewrite W by(now left);exact Slot|].
split;[|exact(conj Key Place)].
destruct Place as[->|Top];[rewrite(proj1 Keep);exact Field|].
unfold Yj;cbn[set_locals memory];rewrite W by(now right);exact Field.
Qed.
Lemma YgR6(z t:S)tx msg bs:mapped z ->Ycl t ->
(exists hp,Yo t hp/\w2n hp<=scratchStart/\w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp) ->
(Yl t=Yl z \/exists h u,Yl h=Yl z/\evaluate(YwS,h)=(None,u) /\Yl t=Yl u) ->Yfx z t tx msg/\ (YvC z msg bs ->YvC t msg bs).
Proof.
intros M Stack(hp&Hp&Cap&Msg&Tx)Cases.
assert(F:forall a b:S,Yl b=Yl a ->YvC a msg bs ->YvC b msg bs).
{ intros a b Eq;change(YvC(Yl a)msg bs ->YvC(Yl b)msg bs);now rewrite Eq. }
destruct Cases as[Eq|(h&u&H&Catch&U)].
- exact(conj(Ygw z t tx msg Eq)(F z t Eq)).
- assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(Hu:Yo u hp)by(unfold Yo in*;now rewrite<-(f_equal globals U:globals t=globals u)).
assert(St:Ycl u).
{ destruct Stack as(ev&rec&Fr&Lo&Gap&St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(Yh7 t u ev rec);[|exact St].
change(Yy(Yl u)=Yy(Yl t));now rewrite U. }
destruct(YgR5 h u tx msg hp bs Hu Cap Msg Tx Mh St Catch)as(K&L).
split.
+exact(YgG z h t tx msg(Ygw z h tx msg H)
(YgG h u t tx msg K(Ygw u t tx msg U))).
+intro Loc;exact(F u t U(L(F z h H Loc))).
Qed.
End QbXQ.
Module QbXR.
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
Import QbWa QHf QZ Qap QfQ Qzg Qb9 QeN QaR Qaq QaQ Qae Qbq QaW.
Open Scope N_scope.
Definition YgR7 {F}(s:state 64 F)ev tx msg:=YiY s ev(fun p=>record_word s tx msg p \/p=(ev+n2w 88)%w).
Lemma YgR8 {F}(s:state 64 F)bs tx msg fence first owns data size:Y7 s bs tx msg fence first owns ->owns data size ->w2n msg+176<=w2n data ->forall p,record_word s tx msg p ->w2n p+8<=w2n data \/w2n data+size<=w2n p.
Proof.
intros R O Above p Word.
destruct(YfIc s bs tx msg fence first owns data size R O Above)as(hp&old&fresh&warm&Ptr&_&Tx&_&Ready&Apart).
destruct R as(h&_&_&_&_&_&_&_&TF&FM&MF&FH&_).
apply Apart.
destruct Word as[->|(spec&Kind& [->|(top&r&base&len&_&Slot&Tr&Seg&Cell)])].
- right;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya8 s top hp r q(proj1 Tr) (Ready q I)Same)as Id;subst q.
right;right;right;exists r,base,len;auto.
Qed.
Lemma YgR9 {F}(s:state 64 F)ev rec bs tx msg fence first hp:YH ev ->Ycu s ev rec ->YjO s bs tx msg fence first ev ->Yo s hp ->w2n hp<=scratchStart ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YgR7 s ev tx msg.
Proof.
intros(Pf&Roof&_) (tab&keys&nodes&ord&max&size&stride&_&_&_&
(l&data&n&cap&Slot&Vec&Low&Gap&Pos&Fit&End&_) &_)Res H Hi Msg Tx.
exists l,data,n,cap;refine(conj Slot(conj Vec(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))))).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i).
{ intros i In;apply Yq;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia. }
intros p[Watch| ->].
- pose proof(YgOf s tx msg hp H Msg Tx p Watch)as Bound.
intros[(i&In& ->)|Span];[rewrite Off in Bound by exact In;lia|].
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Res l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small ltac:(lia))as(Above&owns&Rt&O).
destruct(YgR8 s bs tx msg fence first owns data _ Rt O Above p Watch);lia.
- assert(Top:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros[(i&In&E)|Span];[apply(f_equal w2n)in E;rewrite Off in E by exact In;cbn in In;intuition lia|lia].
Qed.
End QbXR.
Module QbXS.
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
Import QbXR QbWa Qty QY Qsq Qf7 Qb9 QaQ Qae QlH QeQ Qcp.
Open Scope N_scope.
 
Lemma YgRA {F}(s t:state 64 F)tx msg hp:Yf9 s tx ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall p,record_word s tx msg p ->memory t p=memory s p) ->forall p,record_word t tx msg p ->record_word s tx msg p.
Proof.
intros(St&Cr)H Dom Byte Keep p[A|(spec&Kind& [Slot|(h&r&base&len&_&Field&Tr&Seg&Cell)])].
- now left.
- right;exists spec;auto.
- assert(Link:Yf1 s tx spec)by(destruct Kind as[->| ->];assumption).
destruct Link as(h0&q&H0&Old&Live).
pose proof(Yc3 s hp h0 H H0)as Eq;subst h0.
assert(Same:Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ apply Keep;right;exists spec;auto. }
rewrite Same,Old in Field;injection Field as Addr.
assert(New:YaP t hp q).
{ apply(Yeq s t hp q Live Dom Byte).
intros b n a Sg C;apply Keep;right;exists spec;split;[exact Kind|right].
exists hp,q,b,n;auto 6. }
pose proof(Ya8 t hp h q r(proj1 New)(proj1 Tr)Addr)as Id;subst r.
right;exists spec;split;[exact Kind|right];exists hp,q,base,len;auto 6.
Qed.
Definition YgRB {F}(s t:state 64 F)ev:Prop:=Yj t ev 88=Yj s ev 88/\
forall l,Yj s ev 88=Word l ->forall i,List.In i[0;8;16] ->Yj t l i=Yj s l i.
Import QfQ QZ Qap.
 
Definition YgRC {F}(s t:state 64 F)tx msg(hp:word 64):Prop:=forall p,record_word t tx msg p ->record_word s tx msg p \/w2n hp<=w2n p<scratchStart.
Lemma YgRD {F}(s t:state 64 F)ev tx msg hp rec:YH ev ->Ycu s ev rec ->Yo s hp ->YgR7 s ev tx msg ->YgRB s t ev ->YgRC s t tx msg hp ->YgR7 t ev tx msg.
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&max&size&stride&_&_&_&_&_&_&Safe)Ptr(l&data&n&cap&Slot& (Data&Len&Size) &Low&Gap&Pos&Fit&End&Clear) (Pub&Header)Back.
exists l,data,n,cap;rewrite Pub;split;[exact Slot|split].
- unfold Yfg;rewrite !Header by(first[exact Slot|cbn;auto]);auto.
- refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
intros p[W|R];[|apply Clear;auto].
destruct(Back p W)as[Old|Fresh];[apply Clear;auto|].
change scratchEnd with 2965299200 in Roof.
intros[(i&In& ->)|Span].
+rewrite Yq in Fresh.
*lia.
*change(dimword 64)with 18446744073709551616;cbn in In;intuition lia.
+assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(proj2(Safe l data cap Slot Data Size Small)ltac:(lia) (cap-1)ltac:(lia))as((h&H&Bound) &_).
unfold Yo in Ptr;rewrite Ptr in H;injection H as Eq;subst h;lia.
Qed.
End QbXS.
Module QbXT.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QjS QT QU QZ QaH QQ QgH Qoy Qbh QaI QJ1 Qb34 QN Qaq Qas QaQ QuY Qae Qa3 QlH QaW QeQ Qcp Qad.
Open Scope N_scope.
Import QbXS QbWa Qty Qsq Qp2 Qb9 QbLg.
Import Parameters.
Local Opaque evaluate Yh.
Lemma YgRE {F}(s t u:state 64 F)tx msg hp top:YgRC s t tx msg hp ->YgRC t u tx msg top ->w2n hp<=w2n top ->YgRC s u tx msg hp.
Proof.
intros A B Le p W;destruct(B p W)as[Mid|Fresh];[exact(A p Mid)|right;lia].
Qed.
Lemma YgRF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yf9 s tx ->YgRC s t tx msg hp.
Proof.
intros Layout Member Slot Linked Ptr Align Limit Key Map T K V Run(St&Cr).
destruct(Yfug s t bs pl rows n bo arr tx log builder msg fence first
hp spec r key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as((stop&old&fresh&warm&Stop&_&Hi&_) &Cells&_).
intros p[A|(peer&Kind& [Addr|(h&q&b&len&H&Field&Tr&Seg&Cell)])].
- left;now left.
- left;right;exists peer;auto.
- assert(Fit:record_offset peer+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite Cells in Field by exact Fit.
destruct(classic(peer=spec))as[->|Ne].
+rewrite Slot in Field;injection Field as Eq.
destruct(YdGH s t hp r key(Word value)ret Linked Ptr Align Limit Key Map T K V Run)as[Same|(ns&ord&top&Pt&_&New)].
*pose proof(Ya8 t hp h r q(proj1 Same)(proj1 Tr)Eq)as Id;subst q.
left;right;exists spec;split;[exact Kind|right];exists hp,r,b,len;auto 6.
*pose proof(Ya8 t top h _ q(proj1 New)(proj1 Tr)Eq)as Id;subst q.
pose proof(Yc3 t stop top Stop Pt)as Id;subst top.
pose proof New as((Base&_&Str&Rep) &_).
destruct(Ycw t stop _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
destruct Rep as(_&_&_&_&_&pos&next&live&slots& ((Hdr&NR&OR) &KL&KN&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
{ left;right;exists spec;split;[exact Kind|right];exists hp,r,(Yx r),88.
refine(conj Ptr(conj Slot(conj Linked(conj(or_introl(conj eq_refl eq_refl))Cell)))). }
all:right;unfold YB in Cell;change(w2n Yz)with scratchStart in Hi;cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR,Cell,End;lia.
+assert(Link:Yf1 s tx peer)by(destruct Kind as[->| ->];assumption).
destruct Link as(h0&other&Heap&Other&Row).
pose proof(Yc3 s hp h0 Ptr Heap)as Id;subst h0.
rewrite Other in Field;injection Field as Eq.
assert(InPeer:List.In peer tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Yeob s bs pl rows n bo arr tx log builder msg fence first
hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Ne)Slot(proj1 Linked)Other(proj1 Row))as Apart.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(New:YaP t hp other).
{ apply(Yeq s t hp other Row Domain Byte).
intros c n0 a Sg C.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Wide c n0 Sg)as(Low&Len&Top).
exact(Ykr s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run
c n0 a Low Len Top((proj1(Yfk _ _))Apart c n0 Sg)C). }
pose proof(Ya8 t hp h other q(proj1 New)(proj1 Tr)Eq)as Id;subst q.
left;right;exists peer;split;[exact Kind|right];exists hp,other,b,len;auto 6.
Qed.
End QbXT.
Module QbXU.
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
Import QIx QbWa QY Qb8r Qsq QZ Qac Qb9 Qbh QaI Qaq Qas QaQ Qae Qbq QaW QeQ Qcp.
Open Scope N_scope.
Definition YgRG {F}(s t:state 64 F)tx msg:Prop:=forall p,record_word s tx msg p ->memory t p=memory s p/\record_word t tx msg p.
Lemma YgRH {F}(s u t:state 64 F)tx msg:YgRG s u tx msg ->YgRG u t tx msg ->YgRG s t tx msg.
Proof.
intros A B p W;destruct(A p W)as(E&V);destruct(B p V)as(Ft&Post);exact(conj(eq_trans Ft E)Post).
Qed.
Lemma YgRI {F}(s t:state 64 F)tx msg:Yl t=Yl s ->YgRG s t tx msg.
Proof.
intros E p W;pose proof(f_equal(@memory 64 _)E:memory t=memory s)as Mem.
split;[now rewrite Mem|].
destruct W as[A|(spec&Kind& [Slot|(hp&r&base&len&H&Slot&Tr&Seg&Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right];exists hp,r,base,len.
refine(conj _(conj _(conj(YhF s t hp r Mem(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)Tr)(conj Seg Cell)))).
+change(Yo(Yl t)hp);rewrite E;exact H.
+unfold Yj;rewrite Mem;exact Slot.
Qed.
Lemma YgRJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yao t bs pl rows n bo arr tx log builder msg fence first ->memaddrs t=memaddrs s ->be t=be s ->Yj t msg 32=Yj s msg 32 ->
(forall spec,call_mark spec ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
(forall spec,call_mark spec ->forall hp r,Yo s hp ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a) ->YgRG s t tx msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)Dom Byte Field Slots Keep.
intros p[->|(spec&Kind& [->|(h&r&b&len&H&Slot&Tr&Seg&Cell)])].
- split;[exact Field|now left].
- split;[exact(Slots spec Kind)|right;exists spec;auto].
- split;[exact(Keep spec Kind h r H Slot Tr b len p Seg Cell)|].
right;exists spec;split;[exact Kind|right].
pose proof(Yeq s t h r Tr Dom Byte(Keep spec Kind h r H Slot Tr))as Post.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite(Slots spec Kind),Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Group q I))as Ready.
pose proof(Ya8 t h top r q(proj1 Post)Ready Same)as Id;subst q.
exists top,r,b,len;rewrite Slots by assumption.
exact(conj Ptr(conj Slot(conj(conj Ready(proj2 Post))(conj Seg Cell)))).
Qed.
Lemma YgRK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YgRG s t tx msg.
Proof.
intros(h&old&fresh&warm&H&_&_&BT&TF&FM&Top&Fit&_&_&_&Tx&_&G&_)R Ptr Dom Byte Keep.
pose proof(Yc3 s hp h Ptr H)as Eq;subst h.
refine(YgRJ s t bs pl rows n bo arr tx log builder msg fence first R Dom Byte _ _ _).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
pose proof(Yc3 s hp h Ptr Ph)as Eq;subst h.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya8 s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as Id;subst q.
pose proof(Yf4Q s bs pl rows n bo arr tx log builder fence first hp _ r b len G I Seg)as Low.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YB in Cell;apply Keep;lia.
Qed.
End QbXU.
Module QbXV.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbXS QbXT QbXU Qty QY QT QU Qsq QQ QgH Qah QaI QJ1 QN Qas QaQ QuY Qae Qa3 QaW Qcp Qad.
Open Scope N_scope.
Import Parameters.
Local Opaque evaluate Yh.
Import finite_map.
Definition covered_step {F}(s t:state 64 F)tx msg:Prop:=forall hp,Yo s hp ->exists stop,Yo t stop/\
w2n hp<=w2n stop/\YgRC s t tx msg hp.
Lemma YGa {F}(s t u:state 64 F)tx msg:covered_step s t tx msg ->covered_step t u tx msg ->covered_step s u tx msg.
Proof.
intros A B hp H;destruct(A hp H)as(top&Pt&Le&X).
destruct(B top Pt)as(stop&Ps&Le2&Y).
exists stop;exact(conj Ps(conj(N.le_trans _ _ _ Le Le2)(YgRE s t u tx msg hp top X Y Le))).
Qed.
Lemma YMv {F}(s t:state 64 F)tx msg:Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->covered_step s t tx msg.
Proof.
intros Data Dom Byte hp H.
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(M:memory t=memory s)by exact(f_equal fst Data).
exists hp;split;[unfold Yo;now rewrite G|split;[lia|]].
intros p W;left.
destruct W as[A|(spec&Kind& [Slot|(h&r&base&len&Ph&Slot&Tr&Seg&Cell)])].
- now left.
- right;exists spec;auto.
- right;exists spec;split;[exact Kind|right];exists h,r,base,len.
refine(conj _(conj _(conj(YhF t s h r(eq_sym M)(eq_sym Dom)(eq_sym Byte)Tr)(conj Seg Cell)))).
+unfold Yo in Ph;now rewrite G in Ph.
+unfold Yj in Slot;now rewrite M in Slot.
Qed.
Lemma Y5e {F}(s t:state 64 F)tx msg hp stop:Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yf9 s tx ->YgRG s t tx msg ->covered_step s t tx msg.
Proof.
intros H P Le Dom Byte L Fr h Ph.
pose proof(Yc3 s hp h H Ph)as Eq;subst h.
exists stop;refine(conj P(conj Le _)).
intros p W;left;exact(YgRA s t tx msg hp L H Dom Byte(fun a U=>proj1(Fr a U))p W).
Qed.
Lemma YgRL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YJX(Yx r)(array_order(table_arrays_at r))(YcX(table_arrays_at r))key hp(Yau r) ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yf9 s tx ->covered_step s t tx msg.
Proof.
intros Layout Member Slot Linked Ptr Align Limit Key Map T K V Run Links h Ph.
pose proof(Yc3 s hp h Ptr Ph)as Eq;subst h.
destruct(YeYb s t bs pl rows n bo arr tx log builder msg fence first
transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit(or_introl Key)Map T K V Run)as(stop&target&Stop&Span&_).
exists stop;exact(conj Stop(conj(proj1 Span)
(YgRF s t bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret
Layout Member Slot Linked Ptr Align Limit Key Map T K V Run Links))).
Qed.
End QbXV.
Module QbXW.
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
Import Qeb QaA QbXU Qbd QY QT QU QnK QGl QZ QaH Qd6 QQ Qac Qb9 Qoy Qb8E Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YgRM {F}(s t en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret:Ygq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yao t bs pl rows n bo arr tx log builder msg fence first ->
(List.In item old \/List.In item warm \/exists spec,List.In spec tx_rows/\(record_offset spec<>24/\record_offset spec<>56) /\
List.In item fresh/\Yan s tx(record_offset spec)(Yx item)) ->mapped s ->Yl en=Yl s ->Yl t=Yl fin ->Ya en(strlit "t")(Yx item) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->YgRG s t tx msg.
Proof.
intros(H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Post Where M Entry Exit T K V Body.
assert(In:List.In item((old++fresh)++warm)).
{ destruct Where as[O|[W|(spec&_&_&I&_)]];apply in_or_app;[left;apply in_or_app;auto|auto|left;apply in_or_app;auto]. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Re:Ybd en hp item).
{ pose proof(YkI s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(Ykr en fin hp item key value ret Re Ptr Lim Me T K V Body)as Keep.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfk _ _)(proj2(proj1 Group item In))b len Ob)Cell). }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(YgRJ s t bs pl rows n bo arr tx log builder msg fence first Post _ _ _ _ _).
- change(memaddrs(Yl t)=memaddrs(Yl s));rewrite Exit,<-Entry;exact D.
- change(be(Yl t)=be(Yl s));rewrite Exit,<-Entry;exact B.
- unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya8 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yx item<>Yx q).
{ destruct Where as[Old|[W|(sp&Sp&Off&It&Sl)]].
- rewrite map_app in ND;exact(Yf2W old fresh item q(proj1(YMR _ _ ND))Old Iq).
- intro E;apply(Yf2W(old++fresh)warm q item ND(in_or_app _ _ _(or_intror Iq))W);symmetry;exact E.
- rewrite map_app in ND;pose proof(proj1(YMR _ _ ND))as Dist;rewrite map_app in Dist.
refine(Yf59 s tx _ _ Tx(proj2(YMR _ _ Dist))sp spec _ _ Sp Member _ Sl(proj1 Binding)).
destruct Kind as[->| ->];cbn;lia. }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Keep b len a Low Size End(proj1(Yfk _ _)Peer b len Seg)Cell).
Qed.
Lemma YgRN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec name key:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->(record_offset spec=8 \/record_offset spec=40) ->mapped s ->Ya s(strlit name)key ->evaluate(YdZ(record_offset spec)name,s)=(None,t) ->YgRG s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post Member Off M A Run.
pose proof Lay as(_&_&_&_&_&_&_&_&_&TG&_&Tx&_).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(Ylk s t _ name tx(Yx item)key(proj1 M)TG Slot A Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
refine(YgRM s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ ret
Lay Post _ M Entry Exit T K V Body).
right;right;exists spec;refine(conj Member(conj _(conj _ Slot)));[lia|]. rewrite Eq;apply in_elt.
Qed.
Lemma YgRO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YgRG s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post M Run.
pose proof Lay as(_&_&_&_&_&_&_&_&BG&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&rest&Eq& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
refine(YgRM s t en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key _ rv
Lay Post _ M Entry Exit T K V Body).
left;rewrite Eq;apply in_elt.
Qed.
End QbXW.
Module QbXX.
Import Base.
Import words.
Import panSem.
Import QaA QY QjS QZ QaH Qb9 Qbh QaI QTW Qaq Qas QaQ Qae QlH QaW QeQ Qcp.
Import QbXU QbXW QIx QbWa Qsq QQ QU QT Qbq Qac QN.
Import extra.
Import string.
Import mlstring.
Import Ast.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Lemma YgRP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp base bytes:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->YS bs pl rows n bo arr tx log builder fence first base bytes ->w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->memory t a=memory s a) ->YgRG s t tx msg.
Proof.
intros Tables Post Ptr Owned Before Domain Byte Keep.
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&_&TxFence&Fence&Msg&First&_).
pose proof(Yc3 s hp cap Ptr Heap)as Eq;subst cap.
refine(YgRJ s t bs pl rows n bo arr tx log builder msg fence first Post Domain Byte _ _ _).
- unfold Yj;apply Keep;[|right];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply Keep;[|right];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind cap row H Slot Linked b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Yc3 s hp cap Ptr H)as Eq;subst cap.
destruct(YyY s bs pl rows n bo arr tx log builder msg fence first
spec(Yx row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Ya8 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Low Wide b len Seg)as(_&_&Top).
specialize(Apart base bytes b len Owned Seg).
unfold YV in Apart;unfold YB in Cell;apply Keep;lia.
Qed.
Lemma YgRQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key value ret:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yao t bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->record_offset spec<>24 ->record_offset spec<>56 ->Yj s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YgRG s t tx msg.
Proof.
intros(hp&old&fresh&warm&Lay)Post Member A B Cell M T K V Run.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_).
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&item&rest&Eq& (Slot&_)).
pose proof(proj2 Slot)as Read;rewrite Cell in Read;injection Read as ->.
refine(YgRM s t s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item key value ret
Lay Post _ M eq_refl eq_refl T K V Run).
right;right;exists spec;refine(conj Member(conj(conj A B)(conj _ Slot)));rewrite Eq;apply in_elt.
Qed.
End QbXX.
Module QEG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb QaA QgJ Qbe QaB QkL QT Q2P QU Qbc QbHO QdI Qbg QMS QaD Qr1 QQ QcH Qaw Qxn QSw Qab QbB Qah Q5O Q0O QaI QaR QN Qaz QaQ Qae Qam QaW Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Lemma YSB {F}(s t:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Y7 t bs tx msg fence first owns.
Proof.
intros R Data D B.
pose proof R as(hp&_&_&_&P&A&Max&_).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(Ytw s t bs tx msg fence first owns hp hp R _).
constructor;[exact P|unfold Yo;rewrite G;exact P|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.
Theorem YgRR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YJ<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YeT s t bs tx msg fence first.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run owns Rt.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt Prefix).
exists O;split;[|intros q len I;now left].
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YN7 _(YbV 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YSB s t _ _ _ _ _ _ RO Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSB s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:YfR en tx buf)by(apply(Yxf s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Yfh val(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQh entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjw entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YfgT entry z bs tx msg fence first O(Yhg en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfR entry tx buf)by(exact(Yxf en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbp entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdZ 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydq _(YbV 8)YIy(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfR u tx buf)by(exact(Yxf z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf5g u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(Yhg z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(YSB mid t _ _ _ _ _ _ Imid All D B).
Qed.
End QEG.
Module QCu.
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
Import QEG Qsq Qxn Qac Qah QaR Qaq Qbo.
Open Scope N_scope.
 
Definition YrT {F}(x y:state 64 F)bs tx msg fence first:=forall owns,Y7 x bs tx msg fence first owns ->Y7 y bs tx msg fence first owns/\
forall b len,owns b len ->w2n msg+176<=w2n b ->forall p,YB b len p ->memory y p=memory x p.
Lemma YgRS {F}(x y:state 64 F)bs tx msg fence first:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->YrT x y bs tx msg fence first.
Proof.
intros D A B owns R;split;[exact(YSB x y bs tx msg fence first owns R D A B)|].
now rewrite(f_equal fst D:memory y=memory x).
Qed.
Lemma YvM {F}(x y:state 64 F)bs tx msg fence first:Yl y=Yl x ->YrT x y bs tx msg fence first.
Proof.
intro E;exact(YgRS x y bs tx msg fence first(f_equal(@Yy _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)).
Qed.
Lemma Yqg {F}(s x y:state 64 F)bs tx msg fence first:YrT s x bs tx msg fence first ->YrT x y bs tx msg fence first ->YrT s y bs tx msg fence first.
Proof.
intros A B owns R;destruct(A owns R)as(Rx&X);destruct(B owns Rx)as(Ry&Y).
split;[exact Ry|intros b len I L p W;exact(eq_trans(Y b len I L p W)(X b len I L p W))].
Qed.
Lemma Yxy {F}(s t:state 64 F)bs tx msg fence first hp stop:table_heap_frame s t hp stop ->YrT s t bs tx msg fence first.
Proof.
intros Frame owns R;split;[exact(Ytw s t bs tx msg fence first owns hp stop R Frame)|].
intros b len I L p W.
destruct Frame as[Ptr _ _ _ _ _ _ _ Keep].
destruct R as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound).
pose proof(Yc3 s hp h Ptr H)as Eq;subst h.
destruct(Bound b len I)as(_&_&End);unfold YB in W;apply Keep;lia.
Qed.
End QCu.
