From Candidate Require Import ProofBatch0086 ProofBatch0040 ProofBatch0035 ProofBatch0011 ProofBatch0003 ProofBatch0073 ProofBatch0059 ProofBatch0000 ProofBatch0013 ProofBatch0012 ProofBatch0007 ProofBatch0025 ProofBatch0084 ProofBatch0023 ProofBatch0034 ProofBatch0064 ProofBatch0075 ProofBatch0024 ProofBatch0001 ProofBatch0054 ProofBatch0067 ProofBatch0047 ProofBatch0051 ProofBatch0002 ProofBatch0044 ProofBatch0006 ProofBatch0045 ProofBatch0046 ProofBatch0071 ProofBatch0069 ProofBatch0068 ProofBatch0057 ProofBatch0070 ProofBatch0055 ProofBatch0028 ProofBatch0074 ProofBatch0077 ProofBatch0036 ProofBatch0056 ProofBatch0026 ProofBatch0021 ProofBatch0076 ProofBatch0038 ProofBatch0014 ProofBatch0062 ProofBatch0010 ProofBatch0065 ProofBatch0039 ProofBatch0072 ProofBatch0022 ProofBatch0004 ProofBatch0009 ProofBatch0043 ProofBatch0008 ProofBatch0005 ProofBatch0037 ProofBatch0058 ProofBatch0063 ProofBatch0078 ProofBatch0042 ProofBatch0060 ProofBatch0079 ProofBatch0041 ProofBatch0032 ProofBatch0020 ProofBatch0029 ProofBatch0061 ProofBatch0018 ProofBatch0052 ProofBatch0053 ProofBatch0082 ProofBatch0050 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0083 ProofBatch0049 ProofBatch0085 ProofBatch0081.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
Module QbI6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfjb(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "msg") &&
(w2n off=?32) &&(w2n v=?1)
|_=>false end.
Example recipient_scope:forallb(YaG Yfjb YfjS)(functions guestAst)=true/\
excludes_site Yfjb YfjS YfjY=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfjc input ctxt s0 k en site s xs b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->reached Yct en site s ->Yfjb site=true ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->exists hp r,YLr(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct recipient_scope as(Closed&Tail).
destruct(YfjU input ctxt s0 k en site s xs D Root(YfjT Yfjb en s site Closed(proj1 Me)Visit Mark)Here)as(gate&tab&stop&Base&Written&New&P&R).
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[At|(z&Run1&P2&R2)]];[discriminate Mark| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> &_)|(? & ? &L&_)];[discriminate Mark|inversion L]. }
destruct(YfiH _ _ _ _ _ Mg Written New Run1)as(_&Loc&Ptr&Owned&_).
pose proof New as(_&Al&Size&_).
pose proof(YfiP z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YQ _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[discriminate Mark|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(YbV 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yo cond stop)by(unfold Yo;rewrite Gl;exact Ptr).
assert(Sc:YfiO cond tab).
{ apply(YfjZ z cond tab State Base Dom Byte).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> &_)|[At|(u&_&P4&R4)]];[discriminate Mark| |].
2:{ pose proof(YaU Yfjb YfjS Closed _ _ _ _(Yc2 _ _ _ _(proj1 Me)P4)Tail(Yac _ _ _ _ R4));congruence. }
unfold YfjX in At.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> &_)|(w&_&_&In)];[discriminate Mark|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? &L&_)];try solve[inversion L|discriminate Mark].
destruct Here as[_<-];eapply YfjI;[exact Ms|exact Base|exact Wc|exact Sc|exact Enter].
Qed.
End QbI6.
Module QbI7.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QawD QawF Qaw9 QWo QU3 QfJ Qbh QaEo QbQ Qaw8 Qn0 Qag QfS Qfh Qac.
Import Parameters SourceSemantics.
Import QaP QbHh QawI QeJ Qn1 QfG.
Import QbHj QwG Qkx Qjz Qao Q7g QtK QbB Qkr.
Import asm.
Import panLang.
Import Qa4 QVw QbHi QqJ Qap Qgh Qfp QaB.
Import extra.
Import QGM QbI4 Qjn Qdy Qbf Qbg Q6O QzP Qbe.
Local Opaque evaluate Yh.
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example zero_safe:evm_safe_callee 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfjd {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y6X=Some(ValWord msg) ->YrP s msg bs ->reached root start Yct s ->evaluate(Yct,s)=(Ydy raised ret,t) ->exists tab gate last te ben,Yo s tab/\YfiO gate tab/\scan gate/\YRL s gate tab/\
reached root start YfjY gate/\evaluate(YfjY,gate)=(Ydy raised ret,last) /\Yl t=Yl last/\
Yj s msg 8=Word te/\Yj s msg 0=Word ben/\
Ya gate(strlit "written")tab/\Ya gate(strlit "msg")msg/\Ya gate(strlit "te")te/\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd(ptr&Lower&Upper&_&Recipient)Root Run.
destruct(YfjQ root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)as(tab&stop&gate&outer&te&ben&H&Hp&Al&Size&W&Ready&Sg&Visit&Tail&Frame&Names&Tv&Bv&Lm&Lt&Lb&Keep).
pose proof(proj1(proj1 Gr))as(base&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(C:code gate=Yh)by(rewrite(Ylt _ _ _ _ Visit),<-(Ylt _ _ _ _ Root);exact(proj1 M)).
assert(D:memaddrs gate=memaddrs s)by(rewrite(YbD _ _ _ _ Visit),(YbD _ _ _ _ Root);reflexivity).
assert(B:be gate=be s)by(rewrite(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(YfiP gate tab stop Hp Al(proj2 Size)ltac:(lia)Ready)as State.
rewrite recipient_prefix_shape in Visit,Tail.
destruct(Yd82 raised root start gate outer(strlit "vz")One _ _ _ ret C(Ynd 2 _ zero_safe)Visit Tail)as(vs&p&ls&rt&val&mid&last&Args&Look&Call&E&Next&RunIf&Finish).
set(v:=set_var(strlit "vz")val(set_locals(locals gate)mid))in*.
rewrite C in Look.
pose proof(YbV 2 _ zero_reader vs p ls rt Look(set_locals ls(dec_clock gate))mid _ C E)as Data.
assert(Mem:memory v=memory gate)by(exact(f_equal fst Data)).
assert(Gl:globals v=globals gate)by(exact(f_equal snd Data)).
destruct(evaluate_invariants _ _ _ _ E)as(Dv&_&Bv' &_).
assert(Mv:mapped v)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|change(memaddrs mid=ordinaryDomain);rewrite Dv;change(memaddrs gate=ordinaryDomain);rewrite D;exact(proj2 M)]).
assert(Hv:Yo v stop)by(unfold Yo;rewrite Gl;exact Hp).
assert(Sv:YfiO v tab).
{ apply(YfjZ gate v tab State ltac:(lia)Dv Bv').
intros h Hh;unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
exists stop;split;[exact Hv|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Loc:forall k,k<>strlit "vz" ->FLOOKUP(locals v)k=FLOOKUP(locals gate)k).
{ intros k Ne;unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Msg:Ya v(strlit "msg")msg)by(unfold Ya;rewrite Loc by discriminate;exact Lm).
assert(Wv:Ya v(strlit "written")tab)by(unfold Ya;rewrite Loc by discriminate;exact W).
assert(Rv:forall z,eval v YfjW=Some z ->z=ValWord ptr).
{ change(forall z,eval v(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some z ->z=ValWord ptr).
intros z E0;change(match eval v(increment(strlit "msg")(n2w 32))with|Some(Val(Word a))=>mem_load One a(memaddrs v)(memory v)(structs v)|_=>None end=Some z)in E0.
rewrite(Ybe _ _ _ _ Msg)in E0;cbn[mem_load mem_load_f]in E0.
cbn[ValWord]in E0;destruct(classical_dec _)in E0;try discriminate E0.
unfold Yj in Recipient;rewrite Mem,Keep in E0 by(left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia).
rewrite Recipient in E0;injection E0 as<-;reflexivity. }
destruct(Yfja root start v last raised ret tab ptr Mv Sv Wv Rv Lower ltac:(lia)Next RunIf)as(z&At&End&Lz&Sz&Gz&Dz&Bz& (hv&hz&Pv&Pz&Growth) &Kept).
unfold Yo in Hv,Pv;rewrite Hv in Pv;injection Pv as<-.
pose proof Sz as(h&ar&Ph&Az&Hz&_);unfold Yo in Ph,Pz;rewrite Pz in Ph;injection Ph as<-.
assert(Old:forall a,w2n a+8<=w2n tab \/w2n Yz<=w2n a ->memory z a=memory s a).
{ intros a Out;rewrite Kept by exact Out;rewrite Mem;apply Keep;lia. }
assert(G:YfiM s z)by(intros k I;rewrite(Gz k I),Gl;exact(Names k I)).
assert(Dend:memaddrs z=memaddrs s)by(exact(eq_trans Dz(eq_trans Dv D))).
assert(Bend:be z=be s)by(exact(eq_trans Bz(eq_trans Bv' B))).
assert(Scan:scan z).
{ refine(Yep1 s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab hz 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H Pz Az ltac:(lia)G Dend Bend _);intros;apply Old;tauto. }
exists tab,z,last,te,ben;split;[exact H|split;[exact Sz|split;[exact Scan|split]]].
- split;[exact G|split;[exact Dend|split;[exact Bend|split;[exists tab,hz;split;[exact H|split;[exact Pz|lia]]|exact Old]]]].
- split;[exact At|split;[exact End|split;[exact(eq_trans Frame Finish)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in*;rewrite Lz;repeat split;rewrite Loc by discriminate;assumption.
Qed.
End QbI7.
Module QbI8.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QawD QawF Qaw9 QWo QU3 QfJ Qbh QaEo QbQ Qaw8 Qn0 Qag QfS Qfh Qac.
Import Parameters SourceSemantics.
Import QaP QbHh QawI QeJ Qn1 QfG.
Import QbHj QwG Qkx Qjz Qao Q7g QtK QbB Qkr.
Import asm.
Import panLang.
Import Qa4 QVw QbHi QqJ Qap Qgh Qfp QaB.
Import extra.
Import QGM QbI4 Qjn Qdy Qbf Qbg Q6O QzP Qbe QbI7.
Local Opaque evaluate Yh.
Definition Yjz:=match YfjY with DecCall _ _ _ _ q=>q|_=>Skip end.
Example second_binding_shape:YfjY=DecCall(strlit "set_for")One(strlit "htab_new")YfiJ Yjz.
Proof. reflexivity. Qed.
Local Opaque Yjz.
Theorem Yfje {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y6X=Some(ValWord msg) ->YrP s msg bs ->reached root start Yct s ->evaluate(Yct,s)=(Ydy raised ret,t) ->exists written second stop gate last te ben,Yo s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\
YAG gate Yml written 20 24 second/\YxJ gate second stop 20 24/\scan gate/\YRL s gate written/\
reached root start Yjz gate/\evaluate(Yjz,gate)=(Ydy raised ret,last) /\Yl t=Yl last/\
Yj s msg 8=Word te/\Yj s msg 0=Word ben/\
Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\
Ya gate(strlit "msg")msg/\Ya gate(strlit "te")te/\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd Rec Root Run.
destruct(Yfjd root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec Root Run)as(tab&gate&outer&te&ben&H&State&Sg& (Names&D&B&Grow&Keep) &At&Tail&Frame&Tv&Bv&W&Lm&Lt&Lb).
assert(Mg:mapped gate).
{ split;[rewrite(Ylt _ _ _ _ At),<-(Ylt _ _ _ _ Root);exact(proj1 M)|rewrite D;exact(proj2 M)]. }
pose proof(proj1(proj1 Gr))as(base&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Rec as(ptr&Lower&Upper&_).
assert(Base:sourceBase<=w2n tab)by lia.
rewrite second_binding_shape in At,Tail.
destruct(YfiN root start gate outer(strlit "set_for")Yjz raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
Mg Sg Own At Tail)as(second&stop&z&last&Hp&Sf&New&Sz&Atz&End&Fz&Nz&Loc&Kept).
pose proof New as(Pz&Az&Size&_).
pose proof(Yeku gate Yml tab 20 24 second State Base ltac:(lia)Hp)as Within.
assert(Dz:memaddrs z=memaddrs gate)by(rewrite(YbD _ _ _ _ Atz),(YbD _ _ _ _ At);reflexivity).
assert(Bz:be z=be gate)by(rewrite(reached_byte_order _ _ _ _ Atz),(reached_byte_order _ _ _ _ At);reflexivity).
assert(Ret:YAG z Yml tab 20 24 second).
{ refine(Yekv gate z _ _ _ _ 3 second Within Base ltac:(lia) (YbbH _(or_introl eq_refl))eq_refl Dz Bz _ _).
- intros h Hh;unfold Yo in Hp,Hh;rewrite Hp in Hh;injection Hh as<-;exists stop;split;[exact Pz|split;[exact Az|lia]].
- intros c _ Fit;apply Kept;now left. }
assert(Order:w2n tab+88<=w2n second).
{ destruct Within as(h&ar&_&_&_&Ct&_&Bound).
exact(Bound tab 88(or_introl(conj eq_refl eq_refl))). }
exists tab,second,stop,z,last,te,ben;split;[exact H|split;[exact Base|split;[exact Order|split;[exact Ret|split;[exact New|split;[exact Sz|split]]]]]].
- split;[intros k I;rewrite(Nz k I);exact(Names k I)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|split]]].
+exists tab,stop;split;[exact H|split;[exact Pz|lia]].
+intros a Out;rewrite Kept;[now apply Keep|destruct Out;[left|right];lia].
- split;[exact Atz|split;[exact End|split;[exact(eq_trans Frame Fz)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in*;repeat split;try exact Sf;rewrite Loc by discriminate;assumption.
Qed.
End QbI8.
Module QbI9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw Qcs QdA Qi3 Qj1 QfR QcU Qbj Qav Qaj Qax QG QQ QN QT QJ Qaf Qao QbHj QbQ Qa3 Qfh Qas QaI Qjn QmI QbI2 Qnq QU Qd0 Qab Qci Qdy.
Open Scope N_scope.
Local Opaque evaluate.
Import QbI3 QCc QGM Q6O QbI8 QaEo Qac Qae.
Theorem Yfjf input ctxt s0 k s b ls rt rv fin written:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfjY s ->YfiO s written ->sourceBase<=w2n written ->Ya s(strlit "written")written ->QJ.entry_call s(strlit "htab_new")YfiJ b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->let gate:=set_var(strlit "set_for")rv(set_locals(locals s)fin)in
exists second,rv=ValWord second/\w2n written+88<=w2n second/\Yip gate written second/\
Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second.
Proof.
intros D start At State Base Named Enter Run gate.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite second_binding_shape in At;destruct constructor_heap_checks as(W&I&B).
destruct(Ydct start s YfjG(DecCall(strlit "set_for")One(strlit "htab_new")YfiJ Yjz)M(Yae _ _ _ D)W I eq_refl eq_refl B eq_refl At)as(second&Ptr&Base2&High&Align).
destruct(YfiK s b ls rt(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y2j(set_locals ls(dec_clock s))fin second 20 24 4 rv Ms Ptr Base2 High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(-> &stop&New).
pose proof New as(End&Al&Size&_).
pose proof(Yeku s Yml written 20 24 second State Base ltac:(lia)Ptr)as Within.
assert(Order:w2n written+88<=w2n second).
{ destruct Within as(h&ar&_&_&_&_&_&Bound);exact(Bound written 88(or_introl(conj eq_refl eq_refl))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Old:YAG gate Yml written 20 24 second).
{ refine(Yekv s gate _ _ _ _ 3 second Within Base ltac:(lia) (YbbH _(or_introl eq_refl))eq_refl Dom Byte _ _).
- intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;exists stop;split;[exact End|split;[exact Al|lia]].
- intros cell _ Low;exact(YbnA(set_locals ls(dec_clock s))fin second _ Ms Ptr High Run cell Low). }
exists second;split;[reflexivity|split;[exact Order|split;[exact(Y9n gate written second stop Base Order Old New)|]]].
unfold gate,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Named|reflexivity].
Qed.
End QbI9.
Module QbIA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8.
Definition Yfjg {F}(en:state 64 F):=forall u tab value,lreach Yct en(Seq YfjX YfjY)u ->Ya u(strlit "written")tab ->eval u YfjW=Some value ->exists ptr,value=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab.
Lemma Yfjh {F}(s t:state 64 F)tab:mapped s ->YfiO s tab ->Ya s(strlit "written")tab ->
(forall v,eval s YfjW=Some v ->exists ptr,v=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab) ->evaluate(YfjX,s)=(None,t) ->Ya t(strlit "written")tab/\YfiO t tab.
Proof.
intros M State W Keys Opt;unfold YfjX in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(Qay.YbE _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YfjW;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YfjW)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr& -> &Lo&Hi).
destruct(YfiQ s t tab ptr _ M W R Lo Hi State Opt)as(Sv&_&Names&_).
split;[unfold Ya;rewrite Names;exact W|exact Sv].
- rewrite evaluate_eqn in Opt;injection Opt as<-;auto.
Qed.
Theorem Yfji input ctxt s0 k en site s xs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->lreach Yct en site s ->YN site(strlit "htab_set")xs ->YfjR site=false ->Yfjb site=false ->Yfjg en ->exists gate written second,lreach Yct en Yjz gate/\lreach Yjz gate site s/\
w2n written+88<=w2n second/\Yip gate written second/\
Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second.
Proof.
intros D start Root Lex Here Sender Recipient Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
destruct(YfjU input ctxt s0 k en site s xs D Root
Lex Here)as(gate&tab&stop&Base&Written&New&P&R).
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[At|(z&Run1&P2&R2)]];[notsite Here| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> &_)|(? & ? &L&_)];[discriminate Sender|inversion L]. }
destruct(YfiH _ _ _ _ _ Mg Written New Run1)as(_&Loc&Ptr&Owned&_).
pose proof New as(_&Al&Size&_).
pose proof(YfiP z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YQ _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[notsite Here|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(YbV 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yo cond stop)by(unfold Yo;rewrite Gl;exact Ptr).
assert(Sc:YfiO cond tab).
{ apply(YfjZ z cond tab State Base Dom Byte).
intros h H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> &_)|[At|(u&Opt&P4&R4)]];[notsite Here| |].
{ unfold YfjX in At;destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> &_)|(w&_&_&In)];[notsite Here|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? &L&_)];try solve[inversion L|discriminate Recipient|notsite Here]. }
pose proof(path_mapped _ _ _ _ Me(Yac _ _ _ _ P3))as Mc.
destruct(Yfjh cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(Wu&Su).
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> &_)|(body&ls&rt&bound_value&fin&Enter&Run&_&P5&R5)];[notsite Here|].
destruct(Yfjf input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second&Id&Order&Pair&First&Second).
eexists;exists tab,second;exact(conj P5(conj R5(conj Order(conj Pair(conj First Second))))).
Qed.
End QbIA.
Module QbIB.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgA QaB QbI Qae QNw Qcs Qad QdA QU QT QN QJ Qao Qaf Qa0M QaY QaC QaL QG Qaw.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbE1 QZ QNJ QbX QbG Qvu Qaj Qam QcR.
Local Opaque guestAst Yh.
Import lemmas.
Import QbEC Qais QbED QbEA QaCv Qaa SiteTracker Qci Qj0 Qjq QtW QAf.
Import QbEE QYa QZs Q94 Qvr QNZ Qbv QwY Qzv Qab QbU Qav QKd QtK QQ.
Import QbEF QbEI QbEB.
Import QbEJ QvR Qd0 QBu.
Import QA1 QIu QtH QgU QaZX Qaae QzJ QaD.
Local Opaque evaluate Yh guestAst.
Import QbEK Qi6 QaxC Qbc QdI QaN Qbe QbB Qaaj QaxF.
Definition Yfjj del:=Dec(strlit "klen")One Yd4Q(Yd0V(YfXo del)).
Lemma Yfjk {F}(en u:state 64 F)del hp log count tab x y addr de dv dst v:code en=Yh ->Yo en hp ->w2n hp<=w2n Yz ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->w2n count<YbH ->w2n log+YJ<=w2n addr ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(Yfjj del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J N Room Fit T Old L Dest Value.
apply YlZ in L;destruct L as[[Eq _]|(vv&Read&Sh&L)];[discriminate Eq|].
destruct(YeSX vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in*.
apply YgU in L;destruct L as[[Eq _]|(pc&ls&rt&val&z&Entry&Alloc&Sh1&Got&L)];[discriminate Eq|].
destruct Entry as(vs&Av&Look&Tick).
assert(Klen:Ya e(strlit "klen")bytes)by apply YaS.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as<-.
change(code e=Yh)in C;unfold lookup_code in Look;rewrite C,Yew in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C eq_refl Alloc)as(base&Ptr&Bound&Limit& -> &Mem&G)end.
change(Yo en base)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in*.
apply YeD in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
assert(K:Ya a(strlit "kc")hp)by apply YaS.
assert(B:Ya a(strlit "klen")bytes)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
destruct(QgA.copy_call_range a after(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)Ca K ltac:(rewrite n2w_w2n;exact B)ltac:(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yab hp bytes));lia)Copy)as(Loc&_).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ YAP Yd0U eq_refl a after _ Ca Copy).
change(globals a=globals en|+(strlit "heap_ptr",ValWord(Yab hp bytes)))in G.
apply(YfXp after u del log count tab hp x y addr de dv dst v);try assumption.
- rewrite Gl,G,FLOOKUP_UPDATE;exact J.
- rewrite Gl,G,FLOOKUP_UPDATE;exact N.
- unfold Ya;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold Ya;rewrite Loc;exact K.
- rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old.
Qed.
End QbIB.
Module Qts.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QeH QT Qag Qax QaT Qi3 Qa7 QaD Qbi Qbj QcU QQ QfR Qaf QJ QN QNw QG Qj1 Qae Qad.
Open Scope N_scope.
Local Definition Y1D(p:prog 64):bool:=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false
end.
Local Definition Yfjl allowed:=filter(fun d=>cut_entry Yd4 Y1D(fun f=>existsb(fun e=>bool_decide(f=fst e))allowed)d)allowed.
Local Fixpoint before_journal_functions fuel allowed:=match fuel with O=>allowed|S n=>before_journal_functions n(Yfjl allowed)end.
Local Definition Yfjm:=Eval vm_compute in
List.map fst(before_journal_functions 12(filter(fun d=>YM8(fst d))(functions guestAst))).
Local Definition Yfjn f:=existsb(fun n=>bool_decide(f=n))Yfjm.
Local Example journal_entry_checks:forallb(YaG Y1D Qi3.writer_family)(functions guestAst)=true/\
forallb(YaG Y1D Yjn)(functions guestAst)=true/\
excludes_site Y1D Yjn Yf3=true/\
forallb(cut_entry Yd4 Y1D Yfjn)(functions guestAst)=true/\
Yfc Yd4 Y1D Yfjn QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_bodies_marked:Y1D(Yi guestFn_jset)=true/\
Y1D(Yi guestFn_jdel)=true/\
Yfc Yd4 Y1D Yfjn(Yi guestFn_jset)=false/\
Yfc Yd4 Y1D Yfjn(Yi guestFn_jdel)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh guestAst.
Theorem Yfjo {F}(start s:state 64 F)body:mapped start ->base_addr start=n2w sourceBase ->
(body=Yi guestFn_jset \/body=Yi guestFn_jdel) ->reached QG.entry_call start body s ->exists hp log,Yo s hp/\w2n hp<=w2n Yz/\
w2n log+YJ<=w2n Yz/\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)).
Proof.
intros Map Base Kind At.
destruct journal_bodies_marked as(SetMarked&DeleteMarked&SetCut&DeleteCut).
destruct journal_entry_checks as(Writers&Init&First&Closed&Good).
assert(Mark:Y1D body=true)by(destruct Kind as[->| ->];assumption).
assert(Bad:Yfc Yd4 Y1D Yfjn body=false)by(destruct Kind as[->| ->];assumption).
destruct(Ydct start s Y1D body Map Base Writers Init
eq_refl eq_refl First Mark At)as(hp&Heap&_&Hi&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 Map)Good Bad At)as(q&st&Q&Prefix&Suffix).
pose proof(Yc4 Yd4 _ _ _ _(proj1 Map)Prefix Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YAU start st Map Base Prefix)as(buf&log&stop& (_&J&Cap&_) &_&Bounds).
pose proof(YP _ _(proj1 Map)_ _ Prefix)as Code.
assert(Keep:forall key,Y5t key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yal _ _ All _ _ _ _ Code Stable Suffix)). }
destruct journal_globals_fixed as[J0 C0].
exists hp,log;rewrite(Keep _ J0),(Keep _ C0);repeat(first[assumption|split]);lia.
Qed.
End Qts.
Module QbIC.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgA QaB QbI Qae QNw Qcs Qad QdA QU QT QN QJ Qao Qaf Qa0M QaY QaC QaL QG Qaw.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbE1 QZ QNJ QbX QbG Qvu Qaj Qam QcR.
Local Opaque guestAst Yh.
Import lemmas.
Import QbEC Qais QbED QbEA QaCv Qaa SiteTracker Qci Qj0 Qjq QtW QAf.
Import QbEE QYa QZs Q94 Qvr QNZ Qbv QwY Qzv Qab QbU Qav QKd QtK QQ.
Import QbEF QbEI QbEB.
Import QbEJ QvR Qd0 QBu.
Import QA1 QIu QtH QgU QaZX Qaae QzJ QaD.
Local Opaque evaluate Yh guestAst.
Import QbEK Qi6 QaxC QaN Qbe QbB Qaaj QaxF.
Import QbIB Qts.
Definition YKY(del:bool):=Yi(if del then guestFn_jdel else guestFn_jset).
Definition Yfjp(del:bool):=if del then YeM8 else journal_guard.
Definition Yfjq del:=Seq(Yfjp del)(Yfjj del).
Definition Yfjr(del:bool):=if del then Seq YeMC(Yfjq true)else Yfjq false.
Lemma Yfjs {F}(en u:state 64 F)del hp log tab x y addr de dv dst v:code en=Yh ->Yo en hp ->w2n hp<=w2n Yz ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->w2n log+YJ<=w2n addr ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(Yfjq del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J Cap Fit T Old L Dest Value.
apply YeD in L;destruct L as[[Eq _]|[L|(after&Guard&L)]];[discriminate Eq|destruct del;sfree L|].
assert(Gr:after=en/\exists n,FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbH).
{ destruct del;[exact(YeM9 _ _ _ C Cap Guard)|exact(Yd4M _ _ _ C Cap Guard)]. }
destruct Gr as(-> &n&N&Room).
exact(Yfjk en u del hp log n tab x y addr de dv dst v C Hp Hi J N Room Fit T Old L Dest Value).
Qed.
Lemma Yfjt {F}(s t:state 64 F):evaluate(YeMC,s)=(None,t) ->t=s.
Proof.
intros G;rewrite evaluate_eqn in G;cbn[YeMC evaluate_body]in G;destruct(eval s YeMA)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;
[rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;discriminate G|rewrite evaluate_eqn in G;now injection G].
Qed.
Theorem Yfju input ctxt s0 k del en u tab addr de dv dst v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YKY del)en ->Ya en(strlit "t")tab ->scratchStart<=w2n addr ->lreach(YKY del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin T High L Dest Value.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D)).
pose proof(YP _ _(proj1 M)_ _ Origin)as C.
destruct(Yfjo start en(YKY del)M(Yae _ _ _ D)ltac:(destruct del;[right|left];reflexivity)Origin)as(hp&log&Hp&Hi&Log&J&Cap).
assert(Form:YKY del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](Yfjr del))by(destruct del;reflexivity).
rewrite Form in L;apply YgU in L;destruct L as[[Eq _]|(pc&ls&rt&val&z&Entry&Get&Sh&Got&L)];[discriminate Eq|].
destruct(YHR val Sh)as(x&y& ->).
destruct Entry as(vs&Av&Look&Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YbV 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in*.
assert(Lex:lreach(Yfjq del)a(Store de dv)u).
{ destruct del;[|exact L]. unfold Yfjr in L;apply YeD in L.
destruct L as[[Eq _]|[L|(st&Skip&L)]];[discriminate Eq|sfree L|rewrite(Yfjt _ _ Skip)in L;exact L]. }
apply(Yfjs a u del hp log tab x y addr de dv dst v);try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
- unfold Yo;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl;exact Hp.
- change(FLOOKUP(globals z)(strlit "journal")=Some(ValWord log));rewrite Gl;exact J.
- change(FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)));rewrite Gl;exact Cap.
- change(w2n log+YJ<=scratchStart)in Log;lia.
- unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbIC.
Module QbID.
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
Import QQ Qak QaH QcQ QYq Qaf QaY Qaw QZ Qah Qbe QfI QT QN QGA Qbc QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ QG Qaa QxG Qds Qbu Qac QaO Qay QaV QaZY Qbm QcJ QKN QaN Qda Qam QaB QaY QaX Qsb QaD QaP QZ Qad QaL.
Import QA1 QbEK QIu QtH QbIB QgU QbIC Qts SiteTracker Qjq Qci Qd0 Qeq QDC Qao.
 
Lemma Yfjv {F}(s u:state 64 F)fields tail slot site f args:
(forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot ->
(forall(v:state 64 F)off e,locals v=locals s ->List.In(off,e)fields ->exists w,eval v e=Some(Val w)) ->lreach(Yd4G fields tail)s site u ->YN site f args ->exists z,lreach tail z site u/\locals z=locals s/\globals z=globals s/\
memaddrs z=memaddrs s/\be z=be s/\YvQ(Yd4I slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e]fs IH];intros s Sizes Bound R Types Path Here.
- exists s;repeat split;try assumption;try reflexivity.
- cbn[Yd4G fold_right]in Path.
apply YeD in Path;destruct Path as[[->_]|[L|(v&Write&Tail)]];[contradiction| |].
{ pose proof(YfF _ _ _ _ _ _ L Here)as Bad;contradiction. }
destruct(Types s off e eq_refl(or_introl eq_refl))as(w&Scalar).
pose proof(Yd4J s slot off R)as Addr.
pose proof(Yblq _ _ _ _ _ _ Addr Scalar Write)as(_&_&Away).
assert(Same:locals v=locals s/\globals v=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as<-;auto|discriminate Write]. }
destruct Same as(L&G);destruct(evaluate_invariants _ _ _ _ Write)as(D&_&B&_).
destruct(IH v(fun k x H=>Sizes k x(or_intror H))Bound ltac:(unfold Ya;rewrite L;exact R)
(fun z k x Lv H=>Types z k x(eq_trans Lv L)(or_intror H))Tail Here)as(z&At&Lz&Gz&Dz&Bz&Wz).
exists z;split;[exact At|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold Yd4I;specialize(Sizes off e(or_introl eq_refl));rewrite Yq by lia;lia.
Qed.
Import Qut.
Definition publication(del:bool):=if del then YLd else YFK.
Definition Yfjw(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition Yfjx(del:bool):list(exp 64):=
[Var Local(strlit "t");Var Local(strlit "key")]++(if del then[]else[Var Local(strlit "value")]).
Lemma Yfjy {F}(s u:state 64 F)del site f args:lreach(publication del)s site u ->YN site f args ->f=Yfjw del/\args=Yfjx del/\memory u=memory s/\locals u=locals s/\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros Path Here.
change(lreach(Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(Yfjw del)(Yfjx del))(panLang.Return(Const(n2w 0)))))s site u)in Path|| (destruct del;cbn[publication YLd YFK]in Path).
all:apply YeD in Path;destruct Path as[[->_]|[L|(v&Step&Path)]];try contradiction;try solve[pose proof(YfF _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(YcLb _ _ _ _ Step)as(val&_& ->);apply YeD in Path;destruct Path as[[->_]|[L|(v&_&L)]];try contradiction;try solve[pose proof(YfF _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(? & ? &Edge&_)];[|inversion Edge];destruct Here as[<- <-];cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
Lemma Yfjz {F}(s u:state 64 F)del log n tab key x y site f args:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbH ->w2n log+YJ<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfXo del)s site u ->YN site f args ->f=Yfjw del/\args=Yfjx del/\Ya u(strlit "t")tab/\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\
YvQ(fun a=>w2n log<=w2n a<w2n log+YJ)(memory s)(memory u).
Proof.
intros J N Room Fit T K O Path Here.
destruct(Yx5 log n Room Fit)as(Pos&End).
set(slot:=Yg2 log n)in*.
set(fields:=if del then Ye4i else Yd4H).
assert(Form:YfXo del=Dec(strlit "r")One Yd4L(Yd4G fields(publication del)))by(destruct del;reflexivity).
rewrite Form in Path;apply YlZ in Path;destruct Path as[[->_]|(v&Read&_&Path)];[contradiction|].
rewrite(Yd4N s log n J N)in Read;injection Read as<-.
set(en:=set_var(strlit "r")(ValWord slot)s)in*.
assert(Sizes:forall off e,List.In(off,e)fields ->off+8<=32)by(unfold fields;destruct del;intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(z:state 64 F)off e,locals z=locals en ->List.In(off,e)fields ->exists w,eval z e=Some(Val w)).
{ unfold fields;destruct del;intros z i e L[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];cbn[eval];rewrite ?L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity]. }
destruct(Yfjv en u fields(publication del)slot site f args Sizes ltac:(lia)ltac:(apply YaS)Types Path Here)as(z&At&L&G&_&_&W).
destruct(Yfjy z u del site f args At Here)as(-> & -> &Mem&Loc&Hp).
split;[reflexivity|split;[reflexivity|split;[|split]]].
- unfold Ya;rewrite Loc,L;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- rewrite Hp,G;reflexivity.
- intros a Out;rewrite Mem;apply(W a);unfold Yd4I;lia.
Qed.
End QbID.
Module QbIE.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgA QaB QbI Qae QNw Qcs Qad QdA QU QT QN QJ Qao Qaf Qa0M QaY QaC QaL QG Qaw.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbE1 QZ QNJ QbX QbG Qvu Qaj Qam QcR.
Local Opaque guestAst Yh.
Import lemmas.
Import QbEC Qais QbED QbEA QaCv Qaa SiteTracker Qci Qj0 Qjq QtW QAf.
Import QbEE QYa QZs Q94 Qvr QNZ Qbv QwY Qzv Qab QbU Qav QKd QtK QQ.
Import QbEF QbEI QbEB.
Import QbEJ QvR Qd0 QBu.
Import QA1 QIu QtH QgU QaZX Qaae QzJ QaD.
Local Opaque evaluate Yh guestAst.
Import QbEK Qi6 QaxC Qbc QdI QaN Qbe QbB Qaaj QaxF QbID QbIB QbIC Qts Qd0 Qeq.
Definition Yfk0 {F}(en u:state 64 F)hp log tab del f args:=f=Yfjw del/\args=Yfjx del/\Ya u(strlit "t")tab/\
exists next,Yo u next/\w2n hp<=w2n next<=w2n Yz/\YQ4 en u hp next log.
Lemma Yfk1 {F}(en u:state 64 F)del hp log count tab x y site f args:code en=Yh ->Yo en hp ->w2n hp<=w2n Yz ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->w2n count<YbH ->w2n log+YJ<=dimword 64 ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(Yfjj del)en site u ->YN site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->Yfk0 en u hp log tab del f args.
Proof.
intros C Hp Hi J N Room Fit T Old L Here Kind.
apply YlZ in L;destruct L as[[->_]|(vv&Read&Sh&L)];[contradiction|].
destruct(YeSX vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in*.
apply YgU in L;destruct L as[[->_]|(pc&ls&rt&val&z&Entry&Alloc&Sh1&Got&L)];[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct Entry as(vs&Av&Look&Tick).
assert(Klen:Ya e(strlit "klen")bytes)by apply YaS.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as<-.
change(code e=Yh)in C;unfold lookup_code in Look;rewrite C,Yew in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C eq_refl Alloc)as(base&Ptr&Bound&Limit& -> &Mem&G)end.
change(Yo en base)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in*.
apply YeD in L;destruct L as[[->_]|[L|(after&Copy&L)]];[contradiction| |].
{ pose proof(YfF _ _ _ _ _ _ L Here)as Inv;destruct Kind as[->| ->];cbv in Inv;contradiction. }
assert(K:Ya a(strlit "kc")hp)by apply YaS.
assert(B:Ya a(strlit "klen")bytes)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
destruct(QgA.copy_call_range a after(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)Ca K ltac:(rewrite n2w_w2n;exact B)ltac:(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yab hp bytes));lia)Copy)as(Loc&CopyFrame).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ YAP Yd0U eq_refl a after _ Ca Copy).
change(globals a=globals en|+(strlit "heap_ptr",ValWord(Yab hp bytes)))in G.
assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G,FLOOKUP_UPDATE;exact J).
assert(Na:FLOOKUP(globals after)(strlit "journal_n")=Some(ValWord count))by(rewrite Gl,G,FLOOKUP_UPDATE;exact N).
assert(Ta:Ya after(strlit "t")tab)by(unfold Ya;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ka:Ya after(strlit "kc")hp)by(unfold Ya;rewrite Loc;exact K).
assert(Oa:FLOOKUP(locals after)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old).
destruct(Yfjz after u del log count tab hp x y site f args Ja Na Room Fit Ta Ka Oa L Here)as(-> & -> &Tu&Hu&W).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]].
exists(Yab hp bytes);split;[unfold Yo;rewrite Hu,Gl,G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
intros addr Outside Away;rewrite(W addr Away);rewrite(CopyFrame addr)by(destruct Outside;[left|right];lia).
change(memory z addr=memory en addr);now rewrite Mem.
Qed.
Import Q2B Qax Qbj.
Definition Yfk2(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")|_=>false end.
Definition Yfk3:=Eval vm_compute in fwd_iter 24(callees(YKY false)++callees(YKY true)).
Definition Yfk4 f:=existsb(fun k=>bool_decide(f=k))Yfk3.
Example journal_child_checks:forallb(YaG Yfk2 Yfk4)(functions guestAst)=true/\
forall del,forallb Yfk4(callees(YKY del))=true.
Proof. split;[vm_compute;reflexivity|destruct del;vm_compute;reflexivity]. Qed.
Theorem Yfk5 {F}(en u:state 64 F)del hp log tab site f args:code en=Yh ->Yo en hp ->w2n hp<=w2n Yz ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->w2n log+YJ<=dimword 64 ->Ya en(strlit "t")tab ->reached(YKY del)en site u ->YN site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->Yfk0 en u hp log tab del f args.
Proof.
intros C Hp Hi J Cap Fit T Visit Here Kind.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&st&g&xs&body&ls&rt&Lex&Call&Entry&Path)].
2:{ destruct journal_child_checks as(Closed&Children).
pose proof((proj1(forallb_forall _ _))(Children del)_(YKc _ _ _ _(lreach_sub _ _ _ _ Lex)Call))as Child.
pose proof(Yc2 _ _ _ _ C Lex)as Cs.
pose proof(YaU Yfk2 Yfk4 Closed body(set_locals ls(dec_clock st))_ _ Cs(Yer Yfk2 Yfk4 Closed _ _ _ _ _ _ Cs Entry Child)Path)as Off.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];change(bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=false)in Off;assert(On:bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=true)by(apply bool_decide_spec;exact Kind);congruence. }
assert(Form:YKY del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](Yfjr del))by(destruct del;reflexivity).
rewrite Form in L;apply YgU in L;destruct L as[[->_]|(pc&ls&rt&val&z&Entry&Get&Sh&Got&L)];
[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct(YHR val Sh)as(x&y& ->).
destruct Entry as(vs&Av&Look&Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YbV 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in*.
assert(Guard:lreach(Yfjq del)a site u).
{ destruct del;[|exact L]. unfold Yfjr in L;apply YeD in L.
destruct L as[[->_]|[L|(st&Skip&L)]];[contradiction| |rewrite(Yfjt _ _ Skip)in L;exact L].
pose proof(YfF _ _ _ _ _ _ L Here)as Bad;destruct Kind as[->| ->];cbv in Bad;contradiction. }
apply YeD in Guard;destruct Guard as[[->_]|[Cut|(st&Check&Cut)]];[contradiction| |].
{ pose proof(YfF _ _ _ _ _ _ Cut Here)as Bad;destruct Kind as[->| ->];destruct del;cbv in Bad;contradiction. }
assert(Ca:code a=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(CapA:FLOOKUP(globals a)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Cap).
assert(Gr:st=a/\exists n,FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbH).
{ destruct del;[exact(YeM9 _ _ _ Ca CapA Check)|exact(Yd4M _ _ _ Ca CapA Check)]. }
destruct Gr as(-> &n&N&Room).
assert(Ha:Yo a hp)by(unfold Yo;unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Hp).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact J).
assert(Ta:Ya a(strlit "t")tab)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yfk1 a u del hp log n tab x y site f args Ca Ha Hi Ja N Room Fit Ta
ltac:(unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Cut Here Kind)as(-> & -> &Tu&next&Ptr&Bound&Frame).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]];exists next;split;[exact Ptr|split;[exact Bound|]].
intros addr Outside Away;rewrite(Frame addr Outside Away);change(memory z addr=memory en addr);now rewrite Mem.
Qed.
End QbIE.
Module QbIF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qt4 QN QT QJ Qaf QG Qaa QbC Qax QaT Qvi Qi3 QfR Qiy Qbj Qad QQ Qao Qam QU Qaw Qag QbL Qcs QaEp QjC Qav Qaj QbE0 QbX Qab.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QoW SiteTracker Qd0 QbEB QNw Q94.
Import extra.
Local Opaque guestAst.
Import alist.
Import Qci QbDw QwQ QbX QbE0 Qae QbEF.
Import QLq QzJ QvR QmI QiF QuQ QaI Qfh Qa3 Qas Qby QZ QYa QbEE QtW QbEA QaCv.
Example delete_calls_read:forall p,forallb(fun f=>checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f)
(callees(Yi guestFn_htab_del))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem Yfk6 {F}(s:state 64 F)args b ls rt addr r:code s=Yh ->QJ.entry_call s(strlit "htab_del")args b ls rt ->YeX7(set_locals ls(dec_clock s))r ->scratchStart<=w2n addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High.
pose proof Enter as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C YeX9 Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
pose proof Ready as(_&T&h&_&_&_&Contents).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Head&Nodes&Ord) &_).
pose proof(QuQ.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply YbeE;intros q u Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&st&f&xs&body&loc&sh&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v Dest Value.
match type of L with lreach _ _(Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
*refine(YeVs s u(strlit "htab_del")args _ ls rt(Yx r)addr _ _ dst v
ltac:(right;left;reflexivity)C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n Yz)with scratchStart in Ord;lia.
-- pose proof(w2n_lt Yz);lia.
*destruct(YeX8 en u r _ _ dst Ready L Hdr Dest)as(Ar&Range).
apply YeVq;[exact(YeW4(fun d=>negb(hdr_de d))_ _ _ _ _ u v del_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
apply(YeX2(Yx r)_ _ _ addr dst Ar);[unfold YeWo;change(w2n Yz)with scratchStart in Ord;split;right;lia|exact Range].
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yi guestFn_htab_del))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(delete_calls_read p)f(YKc _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(YfXR(fun _=>false)(fun _ _=>true) (Yi guestFn_htab_del)en addr C
ltac:(intros;discriminate)12 p st f xs body loc sh(Yac _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbIF.
Module QbIG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qt4 QN QT QJ Qaf QG Qaa QbC Qax QaT Qvi Qi3 QfR Qiy Qbj Qad QQ Qao Qam QU Qaw Qag QbL Qcs QaEp QjC Qav Qaj QbE0 QbX Qab.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QoW SiteTracker Qd0 QbEB QNw Q94.
Import extra.
Local Opaque guestAst.
Import alist.
Import Qci QbDw QwQ QbX QbE0 Qae QbEF.
Import QLq QzJ QvR QmI QiF QuQ QaI Qfh Qa3 Qas Qby QZ QYa QbEE QtW QbEA QaCv QbI2.
Definition Yfk7 f:=bool_decide(f=strlit "htab_new_leaf" \/f=strlit "htab_new_internal").
Definition Yfk8 {F}(en:state 64 F)addr:=forall p st f xs b loc sh,lreach(Yi guestFn_htab_set)en p st ->YN p f xs ->Yfk7 f=true ->QJ.entry_call st f xs b loc sh ->Ye0 b(set_locals loc(dec_clock st))addr.
Example insert_calls_read:forall p,forallb(fun f=>Yfk7 f||checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f)
(callees(Yi guestFn_htab_set))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem Yfk9 {F}(s:state 64 F)args b ls rt addr hp r:code s=Yh ->QJ.entry_call s(strlit "htab_set")args b ls rt ->YLr(set_locals ls(dec_clock s))hp r ->scratchStart<=w2n addr ->Yfk8(set_locals ls(dec_clock s))addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High Alloc.
pose proof Enter as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C YfjF Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
pose proof Ready as(_&T&_&_&_&_&_&Contents).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Head&Nodes&Ord) &_).
pose proof(QuQ.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply YbeE;intros q u Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&st&f&xs&body&loc&sh&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v Dest Value.
match type of L with lreach _ _(Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
*refine(YeVs s u(strlit "htab_set")args _ ls rt(Yx r)addr _ _ dst v
ltac:(left;reflexivity)C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n Yz)with scratchStart in Ord;lia.
-- pose proof(w2n_lt Yz);lia.
*apply YeVq;[exact(YeW4(fun d=>negb(hdr_de d))_ _ _ _ _ u v set_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
refine(set_sites en u hp r addr _ _ dst Ready Shapes(or_intror High)_ L Hdr Dest).
unfold YeWo;change(w2n Yz)with scratchStart in Ord;split;right;lia.
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yi guestFn_htab_set))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(insert_calls_read p)f(YKc _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Read.
apply Bool.orb_true_iff in Read;destruct Read as[Writer|Read].
{ pose proof(Alloc _ _ _ _ _ _ _ Lex Here Writer Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)]. }
pose proof(YfXR(fun _=>false)(fun _ _=>true) (Yi guestFn_htab_set)en addr C
ltac:(intros;discriminate)12 p st f xs body loc sh(Yac _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbIG.
Module QbIH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YfkA(q:prog 64):bool:=match q with|Store de _=>hdr_de de|StoreByte _ _=>false|_=>true end.
Lemma YfkB {F}(s:state 64 F)f args b ls rt tab addr:In f hfams ->code s=Yh ->QJ.entry_call s f args b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "t")tab ->w2n tab+88<=scratchStart ->scratchStart<=w2n addr ->forallb YfkA(subs b)=true ->
(forall p st g xs body loc sh,lreach b(set_locals ls(dec_clock s))p st ->YN p g xs ->QJ.entry_call st g xs body loc sh ->Ye0 body(set_locals loc(dec_clock st))addr) ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros Family C Enter T Fit High Check Calls.
apply YbeE;intros q u Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&st&g&xs&body&loc&sh&Lex&Here&Entry&Path)].
- pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;refine(YeVs s u f args b ls rt tab addr _ _ dst v Family C Enter T
_ _ L Site Dest Value).
+right;lia.
+change scratchStart with(w2n Yz)in Fit;pose proof(w2n_lt Yz);lia.
- pose proof(Calls _ _ _ _ _ _ _ Lex Here Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Local Abbreviation YbUQ:=(Yi guestFn_htab_grow).
Example grow_writer_checks:forallb YfkA(subs YbUQ)=true/\
forall p,forallb(fun f=>bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)10 p f)
(callees YbUQ)=true.
Proof. split;[reflexivity|intro p;vm_compute;reflexivity]. Qed.
Theorem YfkC input ctxt s0 k s args b ls rt(tab keys nodes order:word 64)cap stride addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_grow")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->Ya en(strlit "t")tab ->Yj en tab 80=panSem.Word(n2w cap) ->Yj en tab 8=panSem.Word(n2w stride) ->Yl5 tab nodes order cap ->w2n keys+(cap+1)*stride<=w2n nodes ->scratchStart<=w2n addr ->Ye0 b en addr.
Proof.
intros D start Enter en At T Cap Stride(Head&Nodes&Ord)Keys High.
assert(C:code s=Yh)by exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ en At).
assert(Fn:FLOOKUP Yh(strlit "htab_grow")=Some([(strlit "t",One)],(YbUQ,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
change(w2n Yz)with scratchStart in Ord.
apply(YfkB s(strlit "htab_grow")args _ ls rt tab addr ltac:(cbn;tauto)C Enter T ltac:(lia)High(proj1 grow_writer_checks)).
intros p st g xs body loc sh Lex Here Entry.
pose proof((proj1(forallb_forall _ _))(proj2 grow_writer_checks p)g(YKc _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
apply Bool.orb_true_iff in Mark;destruct Mark as[Copy|Read].
- apply bool_decide_spec in Copy;subst g.
apply(YfXZ st xs body loc sh addr(Yc2 _ en _ st C Lex)Entry);[|exact High].
refine(YfXh en st p xs tab cap stride C T Cap Stride _ _ Lex Here).
+intros w[->|[->| ->]];lia.
+intros nm shape a tail u Alloc.
destruct(Ydcu input ctxt s0 k nm shape a tail u D(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Alloc)))as(hp&Ptr&_&Bound&_).
exists hp;auto.
- exact(YfXR(fun _=>false)(fun _ _=>true)YbUQ en addr C ltac:(intros;discriminate)10 p st g xs body loc sh(Yac _ _ _ _ Lex)Here Read Entry).
Qed.
End QbIH.
Module QbII.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdO Qd0 QT QU QnU Qdi Qor QQ Qao QJ Qeq SiteTracker QN Qaa QG QY Qae Qab Qc7 Qai Q6A QyG.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation node_body:=(Yi guestFn_htab_new_node).
Local Abbreviation YbUQ:=(Yi guestFn_htab_grow).
Lemma YfkD {F}(en caller:state 64 F)tab:Ya en(strlit "t")tab ->lreach node_body en Yuy caller ->Ya caller(strlit "t")tab/\memory caller=memory en.
Proof.
intros T At;rewrite YabY in At.
pose proof(YiR(strlit "t")node_body en Yuy caller eq_refl
ltac:(now rewrite YabY))as Same.
split;[unfold Ya;now rewrite Same|].
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad&_)|(v&_&Route)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad&_)|[Left|(m&Test&Next)]];[discriminate Bad| |].
{ pose proof(YfF _ _ _ _ _ _ Left(conj eq_refl eq_refl:YN Yuy(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(YdPW _ _ _ _ Test)as(w&_& [(_&Free)|(_& ->)]);[exfalso;eapply Yaba;exact Free|].
unfold YabX in Next;destruct(lreach_dec _ _ _ _ _ _ _ Next)as[(Bad&_)|(u&_&Route2)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route2)as[(Bad&_)|[Left|(z&_&Rest)]];[discriminate Bad| |].
2:{ pose proof(YfF _ _ _ _ _ _ Rest(conj eq_refl eq_refl:YN Yuy(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(YdOR _ _ _ _ _ _ Left)as[(Bad&_)|(flag&_&Branch)];[discriminate Bad|].
destruct(negb _)in Branch.
- apply YFC in Branch;destruct Branch as(_& ->);reflexivity.
- pose proof(YfF _ _ _ _ _ _ Branch(conj eq_refl eq_refl:YN Yuy(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I).
Qed.
End QbII.
Module QbIJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbIH QyG QbII QnU QLq QdO Qdi Qeq.
Local Abbreviation node_body:=(Yi guestFn_htab_new_node).
Definition YfkE(p:prog 64):=match p with Call _ _ _|DecCall _ _ _ _ _=>true|_=>false end.
Lemma YfkF p f xs:In p(subs node_body) ->YN p f xs ->p=Yuy/\f=strlit "htab_grow" /\xs=[Var Local(strlit "t")].
Proof.
intros Site Here;assert(H:YfkE p=true)by(destruct p;cbn[YN]in Here;try contradiction;reflexivity).
assert(I:In p(filter YfkE(subs node_body)))by(apply filter_In;auto).
change(In p[Yuy])in I;destruct I as[<-|[]];cbn[YN]in Here;destruct Here as[<- <-];auto.
Qed.
Theorem YfkG input ctxt s0 k s args b ls rt tab keys nodes order pos size stride cap free next heap addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_new_node")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->YeW2 en tab keys nodes order pos size stride cap free next heap ->scratchStart<=w2n addr ->Ye0 b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C&T& ((Head&NR&Ord) &_&Keys&_) &Header&_).
pose proof Enter as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C YeW9 Look)as ->.
change(w2n Yz)with scratchStart in Ord.
apply(YfkB s(strlit "htab_new_node")args _ ls rt tab addr ltac:(cbn;tauto)C Enter T ltac:(lia)High eq_refl).
intros p st g xs body loc sh Lex Here Entry.
destruct(YfkF p g xs(lreach_sub _ _ _ _ Lex)Here)as(-> & -> & ->).
destruct(YfkD en st tab T Lex)as(Tst&Same).
pose proof(Yc2 _ en _ st C Lex)as Cst.
pose proof(YeVw st(strlit "htab_grow")(strlit "t")[]body loc sh ltac:(cbn;tauto)Cst Entry)as Arg.
assert(Inside:reached QG.entry_call start body(set_locals loc(dec_clock st)))by
exact(YRW _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
apply(YfkC input ctxt s0 k st _ body loc sh tab keys nodes order cap stride addr D Entry Inside).
- unfold Ya in*;now rewrite Arg.
- change(Yj st tab 80=panSem.Word(n2w cap));unfold Yj;rewrite Same;exact(proj2(Header 80 _(or_intror(or_intror(or_introl eq_refl))))).
- change(Yj st tab 8=panSem.Word(n2w stride));unfold Yj;rewrite Same;exact(proj2(Header 8 _(or_intror(or_intror(or_intror eq_refl))))).
- exact(conj Head(conj NR Ord)).
- exact Keys.
- exact High.
Qed.
End QbIJ.
Module QbIK.
Import QDb.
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
Import QT QU QN Qaw Qat QaE Qxa QnU QeP QQ QbM Ql2 QgQ QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qg1 QZ Qad QaG QaL QaY Qay Qak QaC QN QT Qa5 Qa0 Qap QdI Qi6 Qbb Qmk Qgy QnU QlC QiO Qnl Qvk Qeo Qef QaH QxB Qy3 Qdi QOa QaZ Qec QaAi QLC Qph QgA Qos Qae QdO Qbc.
Import Parameters.
Import Qao QJ SiteTracker QbDw Q6A Qeq Qd0 QlP Qhv.
 
Theorem YfkH {F}(s u:state 64 F)q f args tab size stride pos:Ya s(strlit "t")tab ->
(forall b ls rt id z,QJ.entry_call s(strlit "htab_new_node")[Var Local(strlit "t")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return id),z) ->exists actual ks ns ord capacity,id=ValWord actual/\ YzI z tab actual size stride ks ns ord pos capacity) ->lreach(Yi guestFn_htab_new_leaf)s q u ->YN q f args ->bulk_f f=true ->YfWA u f args.
Proof.
intros T Post R Here Bf.
destruct(YfWm f Bf)as[->| ->];[exfalso;pose proof(YfF _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
unfold Yi in R;cbn[guestFn_htab_new_leaf body]in R.
 
destruct(Yl0 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&id&z&En&Node&Sh&R1)];[notsite Here|].
destruct(Post b ls rt id z En Node)as(actual&ks&ns&ord&capacity& -> &Layout).
set(pre:=set_var(strlit "n")(ValWord actual)(set_locals(locals s)z))in R1.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "n")actual)by exact(YaS _ _ _).
destruct Layout as(Ranges&Ix&Bound&KLow&Room&Small&Len&Str&Key&Nodes&Count&Ord).
 
destruct(QDb.tdecl _ _ _ _ _ _ _ _ _(SiteTracker.lr0 _ pre)R1)as[(-> &_)|(v1&E1&_&R2)];[notsite Here|].
change(eval pre(YeB 0)=Some v1)in E1;rewrite(Ydj _ _ _ _ Tp(proj1 Len)(proj2 Len))in E1;injection E1 as<-.
set(one:=set_var(strlit "klen")(ValWord(n2w size))pre)in R2.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact Tp]).
destruct(QDb.tdecl _ _ _ _ _ _ _ _ _(SiteTracker.lr0 _ one)R2)as[(-> &_)|(v2&E2&_&R3)];[notsite Here|].
change(eval one(YeB 8)=Some v2)in E2;rewrite(Ydj _ _ _ _ T1(proj1 Str)(proj2 Str))in E2;injection E2 as<-.
set(two:=set_var(strlit "stride")(ValWord(n2w stride))one)in R3.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")(n2w(w2n actual)))by(rewrite n2w_w2n;repeat(apply Yat;[discriminate|]);exact Ip).
assert(S2:Ya two(strlit "stride")(n2w stride))by exact(YaS _ _ _).
assert(K2:Ya two(strlit "klen")(n2w size))by(apply Yat;[discriminate|exact(YaS _ _ _)]).
 
destruct(lreach_seq _ _ _ _ _ R3)as[(-> &_)|[Rl|(w&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(YfF _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
apply YFC in Rl;destruct Rl as(-> & ->).
cbn[YN]in Here;destruct Here as[_<-].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1&_&A3).
cbn[eval]in A3;rewrite K2 in A3;injection A3 as<-.
assert(D:eval two YZN=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
{ unfold YZN;cbn[eval extra.OPT_MMAP];rewrite(Ydj _ _ _ _ T2(proj1 Key)(proj2 Key)),I2,S2.
change(Some(ValWord(ks+((n2w(w2n actual)*n2w stride)+n2w 0))%w)=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
change(eval two YZN=Some(ValWord d))in A1;rewrite D in A1;injection A1 as<-.
destruct Ranges as(NLow&NRoom&ORoom);change(w2n Yz)with 2952790016 in ORoom.
pose proof(w2n_lt ns)as Lns;change(dimword 64)with 18446744073709551616 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia.
Qed.
End QbIK.
Module QbIL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbIH QyG QbII QnU QdO Qdi Qeq.
Import QbIJ QbIK QbEG Q6A QbDw Qph QgA Qj0 QLq.
Definition alloc_name leaf:=if leaf:bool then strlit "htab_new_leaf" else strlit "htab_new_internal".
Definition Yg0 leaf:=Yi(if leaf:bool then guestFn_htab_new_leaf else guestFn_htab_new_internal).
Definition YfkI(q:prog 64):bool:=match q with|Store de _=>hdr_de de||bc_de de|StoreByte _ _=>false|_=>true end.
Lemma YfkJ leaf:forallb YfkI(subs(Yg0 leaf))=true/\
forall(p:prog 64),forallb(fun f=>bool_decide(f=strlit "htab_new_node") || (leaf&&bool_decide(f=strlit "memcpy")))
(callees(Yg0 leaf))=true.
Proof. destruct leaf;split;[reflexivity|intro;reflexivity|reflexivity|intro;reflexivity]. Qed.
Lemma YfkK {F} leaf(en st:state 64 F)p xs:lreach(Yg0 leaf)en p st ->YN p(strlit "htab_new_node")xs ->st=en/\xs=[Var Local(strlit "t")].
Proof.
intros Lex Here;destruct leaf;cbn[Yg0 Yi guestFn_htab_new_leaf guestFn_htab_new_internal body]in Lex;apply YgU in Lex;destruct Lex as[[-> ->]|(bd&ls&rt&val&z&_&_&_&_&Tail)];try solve[cbn[YN]in Here;destruct Here as[_<-];split;reflexivity];pose proof(YfF _ _ _ _ _ _ Tail Here)as Bad;vm_compute in Bad;contradiction.
Qed.
Theorem YfkL input ctxt s0 k leaf s args b ls rt tab keys nodes order pos size stride cap free next heap addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(alloc_name leaf)args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->YeW2 en tab keys nodes order pos size stride cap free next heap ->scratchStart<=w2n addr ->Ye0 b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C&T& ((Head&NR&Ord) &_) &_).
assert(Fam:In(alloc_name leaf)hfams)by(destruct leaf;cbn;tauto).
assert(B:b=Yg0 leaf).
{ destruct(YeWN(alloc_name leaf)ltac:(destruct leaf;[left|right];reflexivity))as(ps&rf&Fn).
pose proof Enter as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as Eq;rewrite Eq.
destruct leaf;reflexivity. } subst b.
pose proof(YeW8 en tab keys nodes order pos size stride cap free next heap addr Ready High)as Layout.
pose proof(QuQ.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply YbeE;intros q u Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&st&f&xs&bd&loc&sh&Lex&Here&Entry&Path)].
- pose proof((proj1(forallb_forall _ _))(proj1(YfkJ leaf))_(lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;apply Bool.orb_true_iff in Site as[Hdr|BC].
+refine(YeVs s u _ args _ ls rt tab addr _ _ dst v Fam C Enter T _ _ L Hdr Dest Value).
*right;change(w2n Yz)with scratchStart in Ord;lia.
*pose proof(w2n_lt Yz);lia.
+destruct leaf;[exact(YeWM en u addr _ _ dst v Layout Shapes L BC Dest Value)|exact(YeWF en u addr _ _ dst v Layout Shapes L BC Dest Value)].
- pose proof((proj1(forallb_forall _ _))(proj2(YfkJ leaf)p)f(YKc _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
assert(S:Ye0 bd(set_locals loc(dec_clock st))addr).
{ apply Bool.orb_true_iff in Mark;destruct Mark as[Node|Copy].
- apply bool_decide_spec in Node;subst f;destruct(YfkK leaf en st p xs Lex Here)as(-> & ->).
destruct(YeWA en _ _ _ _ _ _ _ _ _ _ _ bd loc sh Ready Entry)as(_&Child).
exact(YfkG input ctxt s0 k en _ bd loc sh tab keys nodes order pos size stride cap free next heap addr
D Entry(YRW _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))Here Entry _ _(reached_root _ _))Child High).
- apply Bool.andb_true_iff in Copy as[Lf Copy];subst leaf;apply bool_decide_spec in Copy;subst f.
apply(YfXZ st xs bd loc sh addr(Yc2 _ en _ st C Lex)Entry);[|exact High].
refine(YfkH en st p _ xs tab size stride pos T _ Lex Here eq_refl).
intros node env rt' id z E Run.
destruct(YeWA en _ _ _ _ _ _ _ _ _ _ _ node env rt' Ready E)as(-> &Child).
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Child Run)as(idx&ks&ns&ord&capacity&Ret&Lay&_).
exists idx,ks,ns,ord,capacity;auto. }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbIL.
Module QbIM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbIH QyG QbII QnU QdO Qdi Qeq.
Import QbIJ QbIK QbEG Q6A QbDw Qph QgA Qj0 QbIG QaI QZ QbIL QmI QbI2 QLq.
Theorem YfkM input ctxt s0 k s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
QJ.entry_call s(strlit "htab_set")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached QG.entry_call start b en ->scratchStart<=w2n addr ->
(exists hp r,YLr en hp r) ->Ye0 b en addr.
Proof.
intros D start Enter en At High(hp&r&Ready).
pose proof Ready as(M&T&_).
pose proof(proj1 M)as C.
pose proof Enter as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C YfjF Look)as ->.
pose proof(QuQ.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply(Yfk9 s args _ ls rt addr hp r C Enter Ready High).
intros p st f xs body loc sh Lex Here Writer Entry.
destruct(YeWe en hp r Ready)as(pos&next&live&slots&Rd&_).
pose proof Rd as(_&_& ((Head&NR&Ord) &_) &_&_&Floor&_).
apply bool_decide_spec in Writer.
destruct(YeWr en st hp r(n2w 0)p f xs body loc sh Ready Shapes
ltac:(change(w2n(n2w 0:word 64))with 0;lia)ltac:(unfold YeWo;change(w2n(n2w 0:word 64))with 0;split;left;lia)Lex Here Writer Entry)as(tab&keys&nodes&order&position&size&stride&capacity&free&n&heap&Child&_).
assert(Origin:reached QG.entry_call start body(set_locals loc(dec_clock st)))by
exact(YRW _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ At(Yac _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
destruct Writer as[->| ->];
[exact(YfkL input ctxt s0 k true st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)|exact(YfkL input ctxt s0 k false st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)].
Qed.
End QbIM.
Module QbIN.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgA QaB QbI Qae QNw Qcs Qad QdA QU QT QN QJ Qao Qaf Qa0M QaY QaC QaL QG Qaw.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbE1 QZ QNJ QbX QbG Qvu Qaj Qam QcR.
Local Opaque guestAst Yh.
Import lemmas.
Import QbEC Qais QbED QbEA QaCv Qaa SiteTracker Qci Qj0 Qjq QtW QAf.
Import QbEE QYa QZs Q94 Qvr QNZ Qbv QwY Qzv Qab QbU Qav QKd QtK QQ.
Import QbEF QbEI QbEB.
Import QbEJ QvR Qd0 QBu.
Import QA1 QIu QtH QgU QaZX Qaae QzJ QaD.
Local Opaque evaluate Yh guestAst.
Import QbEK Qi6 QaxC QaN Qbe QbB Qaaj QaxF.
Import QbIB Qts.
Import QbIC QbEG Qnq Qci QbDw.
Definition journal_name(del:bool):=if del then strlit "jdel" else strlit "jset".
Definition YfkN f:=bool_decide(f=strlit "htab_set" \/f=strlit "htab_del").
Definition YfkO {F} root(en:state 64 F)addr:=forall site s f args b ls rt,reached root en site s ->YN site f args ->YfkN f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Definition YfkP(del:bool):list(varname*shape):=
[(strlit "t",One);(strlit "key",One)]++ (if del then[]else[(strlit "value",One)]).
Example jname_declaration:forall del,FLOOKUP Yh(journal_name del)=Some(YfkP del,(YKY del,One)).
Proof. destruct del;vm_compute;reflexivity. Qed.
Example journal_sources:forall del,bodyof(journal_name del)=YKY del/\List.In(journal_name del)bulkF1.
Proof. destruct del;split;[vm_compute;reflexivity|repeat first[left;reflexivity|right]|vm_compute;reflexivity|repeat first[left;reflexivity|right]]. Qed.
Definition YfkQ f:=Ydx(map strlit["htab_get";"trap_with";"alloc"])f.
Example journal_read_checks:forall p,checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "htab_get")=true/\
checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "trap_with")=true/\
checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "alloc")=true.
Proof. intro p;vm_compute;repeat split;reflexivity. Qed.
Example journal_lexical_calls:forall del,forallb(fun f=>YfkQ f||YfkN f||bool_decide(f=strlit "memcpy"))(callees(YKY del))=true.
Proof. destruct del;vm_compute;reflexivity. Qed.
Theorem YfkR input ctxt s0 k del p s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p s ->YN p(journal_name del)args ->QJ.entry_call s(journal_name del)args b ls rt ->scratchStart<=w2n addr ->YfkO(YKY del)(set_locals ls(dec_clock s))addr ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Sites.
assert(C0:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C0 _ _ At)as C.
destruct args as[|a args].
{ exfalso;destruct Enter as(vs&Av&L&_);injection Av as<-.
unfold lookup_code in L;rewrite C,jname_declaration in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&Shapes);apply bool_decide_spec in Shapes;destruct del;inversion Shapes. }
destruct(Ydl s _ _ b ls rt _ _ _ 0%nat(strlit "t")a C Enter(jname_declaration del)eq_refl eq_refl)as(tab& -> &_&T).
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Origin.
set(en:=set_locals ls(dec_clock s))in*.
apply YbeE;intros q u Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(site&st&f&xs&body&loc&sh&Lex&Call&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v;exact(Yfju input ctxt s0 k del en u tab addr _ _ dst v D Origin T High L).
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(YKY del))=true)by(destruct del;reflexivity).
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(Yac _ _ _ _ Lex)as Site.
pose proof(YKc _ _ _ _(lreach_sub _ _ _ _ Lex)Call)as In.
pose proof((proj1(forallb_forall _ _))(journal_lexical_calls del)f In)as Class.
assert(S:Ye0 body(set_locals loc(dec_clock st))addr).
{ apply orb_true_iff in Class as[Class|Eq].
- apply orb_true_iff in Class as[Read|Table];[|exact(Sites _ _ _ _ _ _ _ Site Call Table Entry)].
refine(YfXR(fun _=>false)(fun _ _=>true) (YKY del)en addr C _ 12
site st f xs body loc sh Site Call _ Entry);[intros;discriminate|].
unfold YfkQ,Ydx in Read;apply existsb_exists in Read as(g&InG&Eq);apply bool_decide_spec in Eq;subst g.
destruct InG as[<-|[<-|[<-|[]]]];apply journal_read_checks.
- apply bool_decide_spec in Eq;subst f;destruct(journal_sources del)as(Bd&G).
exact(YfXa input ctxt s0 k(journal_name del)en site st xs body loc sh addr D G
ltac:(now rewrite Bd)ltac:(now rewrite Bd)Call Entry High). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Import QbIF QbIG QbIM QmI.
Definition YfkS {F} root(en:state 64 F):=forall site s f args b ls rt,reached root en site s ->YN site f args ->YfkN f=true ->QJ.entry_call s f args b ls rt ->if bool_decide(f=strlit "htab_del")then exists r,YeX7(set_locals ls(dec_clock s))r
else exists hp r,YLr(set_locals ls(dec_clock s))hp r.
Lemma YfkT input ctxt s0 k root en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root en ->scratchStart<=w2n addr ->YfkS root en ->YfkO root en addr.
Proof.
intros D start Origin High Tables site s f args b ls rt Visit Here Kind Enter.
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin)as C.
specialize(Tables site s f args b ls rt Visit Here Kind Enter).
destruct(bool_decide(f=strlit "htab_del"))eqn:Del in Tables.
2:{ unfold YfkN in Kind;apply bool_decide_spec in Kind;destruct Kind as[->|Eq].
- exact(YfkM input ctxt s0 k s args b ls rt addr D Enter(YbN _ _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Origin Visit)Here Enter)High Tables).
- subst f;discriminate Del. }
apply bool_decide_spec in Del;subst f;destruct Tables as(r&Ready).
exact(Yfk6 s args b ls rt addr r(YP _ _ C _ _ Visit)Enter Ready High).
Qed.
Theorem YfkU input ctxt s0 k root en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root en ->scratchStart<=w2n addr ->YfkS root en ->forall site s f args b ls rt,reached root en site s ->YN site f args ->YfXV f=true ->QJ.entry_call s f args b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin High Layouts;pose proof(YfkT input ctxt s0 k root en addr D Origin High Layouts)as Tables.
intros site s f args b ls rt Site Here Class Enter.
pose proof(Yn _ _ _ _ _ _ Origin Site)as At.
assert(J:forall del,f=journal_name del ->Ye0 b(set_locals ls(dec_clock s))addr).
{ intros del ->;apply(YfkR input ctxt s0 k del site s args b ls rt addr D At Here Enter High).
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof Enter as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)(jname_declaration del)Look)as ->.
pose proof(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)as Inside.
intros p u g xs body loc sh Visit Call Kind Entry;exact(Tables _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Inside Visit)Call Kind Entry). }
unfold YfXV,Ydx in Class;apply existsb_exists in Class as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct In as[<-|[<-|[<-|[]]]];[exact(Tables _ _ _ _ _ _ _ Site Here eq_refl Enter)|exact(J false eq_refl)|exact(J true eq_refl)].
Qed.
End QbIN.
Module QbIO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIE QbID QbIN QbIC Qts QaD QgU QG QQ QN QT Qab Qav Qaj QJ Qaf QaI Qbh Ql7 Qas Qaq Qae QmI QzJ QbI2 Qad QU Qnq Qbg.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfkV {F}(en:state 64 F):=exists hp log r,Yo en hp/\FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
Ya en(strlit "t")(Yx r) /\Ybd en hp r/\
forall base size,YZ r base size ->YV log YJ base size.
Theorem YfkW input ctxt s0 k del en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YKY del)en ->YfkV en ->YfkS(YKY del)en.
Proof.
intros D start Origin(hp&log&r&Hp&J&T&Row&Apart)site s f args b ls rt Visit Here Kind Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(Yfjo start en(YKY del)M(Yae _ _ _ D)ltac:(destruct del;[right|left];reflexivity)Origin)as(h&log' &H' &Hi&Log&J' &Cap).
unfold Yo in H',Hp;rewrite Hp in H';injection H' as<-;rewrite J in J';injection J' as<-.
unfold YfkN in Kind;apply bool_decide_spec in Kind.
destruct(Yfk5 en s del hp log(Yx r)site f args(proj1 Me)Hp Hi J Cap
ltac:(pose proof(w2n_lt Yz);lia)T Visit Here Kind)as(-> & -> &Named&next&Ptr&Bound&Frame).
set(entry:=set_locals ls(dec_clock s)).
assert(HereRow:Ybd entry next r).
{ destruct Row as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(YlA en entry hp next(Yx r)(Yau r)(table_stride r)(table_lanes r)
(table_arrays_at r)Contents(proj1 Bound)Width eq_refl(eq_trans(proj2 Ms)(eq_sym(proj2 Me)))
(reached_byte_order _ _ _ _ Visit)_).
intros base size a Seg Cell;destruct(Apart base size Seg)as[Low|High];pose proof(Ycw en hp _ _ _ _ Contents Base Wide base size Seg)as(_&_&End);change(memory s a=memory en a);apply Frame;unfold YB in Cell;[left;lia|lia|left;lia|lia]. }
assert(Name:Ya entry(strlit "t")(Yx r)).
{ destruct del;cbn[Yfjw Yfjx]in Enter;
[destruct(Ydl s _ _ b ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter YeX9 eq_refl eq_refl)as(w&_&V&N)|destruct(Ydl s _ _ b ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter YfjF eq_refl eq_refl)as(w&_&V&N)];change(FLOOKUP(locals s)(strlit "t")=Some(ValWord w))in V;rewrite Named in V;injection V as<-;exact N. }
destruct del.
- change(exists r,YeX7 entry r);exists r;split;[exact(proj1 Ms)|split;[exact Name|exists next;exact HereRow]].
- change(exists hp r,YLr entry hp r);exists next,r;split;[exact Ms|split;[exact Name|split;[exact Ptr|exact(conj(proj2 Bound)HereRow)]]].
Qed.
End QbIO.
Module QbIP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIO QbIN QbID QbI5 QbI6 QtK QbIC QcR Qm8 SiteEm SiteTracker Qci QJ Qao Qaf QG QQ QT QN Qab QmI Qd0.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfkX(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_del") ||match xs with|Var Local t::_=>bool_decide(f=strlit "htab_set") &&bool_decide(t=strlit "t")
|_=>false end|_=>false end.
Example delegation_update_scope:forallb(fun f=>memb f YPb)(callees Yct)=true/\
forallb(fun g=>forallb(fun f=>memb f YPb)(callees(bodyof g)))YPb=true/\
forallb(fun p=>negb(YfkX p))(subs Yct)=true/\
forallb(fun g=>bool_decide(g=journal_name false \/g=journal_name true) ||forallb(fun p=>negb(YfkX p))(subs(bodyof g)))YPb=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfkY {F}(en s:state 64 F)site:code en=Yh ->reached Yct en site s ->YfkX site=true ->exists del u,reached Yct en(YKY del)u/\ lreach(YKY del)u site s.
Proof.
intros C Visit Mark;destruct delegation_update_scope as(A&B&No&Class).
pose(YfkZ:=fun f I=>Yru f YPb(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>Yru f YPb(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YNo _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(YfkX site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YPb).
{ destruct(Ydjx Yct en YPb C YfkZ child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfkZ g(YKc _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YKc _ _ _ _ Ip Here)). }
pose proof(YbN _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YP _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;destruct K as[->| ->];[exists false|exists true];exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(YfkX site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbIP.
Module QbIQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIP QbIO QbIN QbI5 QbI6 QtK QbIC Qaa QJ Qao Qaf QG QzJ QbIF QmI Qd0 Qci SiteTracker QQ QN QT QbEF.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfka {F}(en:state 64 F):=
(forall del u,reached Yct en(YKY del)u ->YfkV u) /\
forall site s args b ls rt,reached Yct en site s ->YN site(strlit "htab_set")args ->YfkX site=false ->YfjR site=false ->Yfjb site=false ->QJ.entry_call s(strlit "htab_set")args b ls rt ->exists hp r,YLr(set_locals ls(dec_clock s))hp r.
Theorem Yfkb input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->Yfka en ->YfkS Yct en.
Proof.
intros D start Root(Journal&Other)site s f args b ls rt Visit Here Kind Enter.
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(YfkX site)eqn:Forward.
- destruct(YfkY en s site C Visit Forward)as(del&u&At&L).
exact(YfkW input ctxt s0 k del u D(Yn _ _ _ _ _ _ Root At)(Journal del u At)site s f args b ls rt(Yac _ _ _ _ L)Here Kind Enter).
- unfold YfkN in Kind;apply bool_decide_spec in Kind;destruct Kind as[->| ->].
+destruct(YfjR site)eqn:Sender.
*exact(YfjV input ctxt s0 k en site s args b ls rt D Root Visit Sender Here Enter).
*destruct(Yfjb site)eqn:Recipient;[|exact(Other _ _ _ _ _ _ Visit Here Forward Sender Recipient Enter)].
exact(Yfjc input ctxt s0 k en site s args b ls rt D Root Visit Recipient Here Enter).
+destruct site;try contradiction;destruct Here as[->_];discriminate Forward.
Qed.
End QbIQ.
Module QbIR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbIQ QbIP QbI5 QbI6 Qm8 SiteEm Qci SiteTracker QtK QJ Qao Qaf QQ QN QT Qak.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfkc(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>if bool_decide(f=strlit "htab_set") &&negb(YfkX p||YfjR p||Yfjb p)then[xs]else[]
|_=>[]end.
Definition Yfkd:=subs Yct++List.flat_map(fun g=>subs(bodyof g))YPb.
Definition Yfke:=Eval vm_compute in List.flat_map Yfkc Yfkd.
Definition Yfkf(x:exp 64):=x=Var Local(strlit "written") \/x=Var Local(strlit "set_for") \/x=Ya9(strlit "bs")72 \/x=Ya9(strlit "ts")8 \/x=Ya9(strlit "ts")24 \/x=Ya9(strlit "ts")40 \/x=Ya9(strlit "ev")168.
Example delegated_set_arguments_checked:List.Forall(fun xs=>exists x key value,xs=[x;key;value] /\Yfkf x)Yfke.
Proof.
repeat(apply List.Forall_cons;[eexists;eexists;eexists;split;[reflexivity|unfold Yfkf;repeat first[left;reflexivity|right];reflexivity]|]);apply List.Forall_nil.
Qed.
Lemma Yfkg {A B}(f:A->list B)l x y:List.In x l ->List.In y(f x) ->List.In y(List.flat_map f l).
Proof. intros I J;apply List.in_flat_map;exists x;exact(conj I J). Qed.
Theorem Yfkh {F}(en s:state 64 F)site xs:code en=Yh ->reached Yct en site s ->YN site(strlit "htab_set")xs ->YfkX site=false ->YfjR site=false ->Yfjb site=false ->exists x key value,xs=[x;key;value] /\Yfkf x.
Proof.
intros C Visit H Fw S R;destruct delegation_update_scope as(A&B&_).
assert(Node:List.In site Yfkd).
{ destruct(Ydjx Yct en YPb C(fun f I=>Yru f YPb(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>Yru f YPb(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig)f I))_ _ Visit)as[L|(g&Ig&Ip)];apply List.in_or_app.
- left;exact(lreach_sub _ _ _ _ L).
- right;exact(Yfkg(fun n=>subs(bodyof n))YPb g site Ig Ip). }
apply(proj1(List.Forall_forall _ _)delegated_set_arguments_checked).
change(List.In xs(List.flat_map Yfkc Yfkd));apply(Yfkg Yfkc Yfkd site xs Node).
unfold Yfkc;rewrite Fw,S,R;destruct site;try contradiction;destruct H as[-> ->];left;reflexivity.
Qed.
End QbIR.
Module QbIS.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbIP QbI5 QbIN QaxA QbIC QaxB Qm8 SiteEm SiteTracker Qci QtK QJ Qao Qaf QG QcR QQ QT QN Qab QmI Qd0 Qcl Qax Qam Qnq QU QaH Qaa.
Open Scope N_scope.
Local Opaque evaluate.
Import lemmas.
Definition Yfki(args:list(exp 64)):=match args with|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>bool_decide(g=strlit "ts") && ((w2n off=?16) || (w2n off=?48))
|_=>false end.
Lemma Yfkj x xs:Yfki(x::xs)=true ->x=YeLx 16 \/x=YeLx 48.
Proof.
cbn[Yfki];intros K.
repeat lazymatch type of K with(match ?q with _=>_ end=true)=>destruct q;try discriminate end.
apply andb_true_iff in K as[G O];apply bool_decide_spec in G;subst.
apply orb_true_iff in O as[O|O];apply N.eqb_eq in O;[left|right];match type of O with w2n ?off=_=>rewrite<-(n2w_w2n off),O end;reflexivity.
Qed.
Definition Yfkk(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>negb(bool_decide(f=strlit "jset")) ||Yfki xs|_=>true end.
Example delegation_jset_check:forallb Yfkk(subs Yct)=true/\
forallb(fun g=>forallb Yfkk(subs(bodyof g)))YPb=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfkl {F}(en u:state 64 F)tx:code en=Yh ->reached Yct en(YKY false)u ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->exists tab,Ya u(strlit "t")tab/\(Yan u tx 16 tab \/Yan u tx 48 tab).
Proof.
intros C Visit Ts;destruct journal_origin_checks as(Names&Parents&_).
destruct(Yf2 YeM0(fun _=>false)QaxA.journal_name Names Parents
Yct en u(YKY false)C eq_refl eq_refl Visit eq_refl)as(p&s&Prior&_& [Bad|(f&xs&ls&rt&N&Here&Enter& ->)]);[discriminate Bad|].
pose proof(YP _ _ C _ _ Prior)as Cs.
assert(Name:f=strlit "jset").
{ unfold QaxA.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[reflexivity|].
pose proof Enter as(vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs(jname_declaration true)Look)as Bad;discriminate Bad. }
subst f;destruct delegation_update_scope as(A&B&_);destruct delegation_jset_check as(R&All).
assert(Ok:Yfkk p=true).
{ destruct(Ydjx Yct en YPb C(fun f I=>Yru f YPb(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>Yru f YPb(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig)f I))_ _ Prior)as[L|(g&Ig&Ip)].
- exact(proj1(forallb_forall _ _)R _(lreach_sub _ _ _ _ L)).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)All _ Ig)_ Ip). }
assert(K:Yfki xs=true).
{ destruct p;try contradiction;destruct Here as[-> ->];exact Ok. }
destruct xs as[|x xs];[discriminate K|];apply Yfkj in K.
destruct(Ydl s _ _ _ ls rt _ _ _ 0%nat(strlit "t")x Cs Enter(jname_declaration false)eq_refl eq_refl)as(tab&_&V&T).
exists tab;split;[exact T|];destruct K as[->| ->];[left|right];apply(YeM2 s);assumption.
Qed.
End QbIS.
Module QbIT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbIS QbIO QbIC QJ Qaf QG QtK QaR Qax9 QaA QaI QaW Qad Qae Qao QaQ QU QgU QaD QaH QmI Qd0 QQ QT QN Qas Qaq.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Yfkm {F}(en:state 64 F)bs tx msg fence first owns tab:Y7 en bs tx msg fence first owns ->YeLu en bs tx msg tab ->exists hp r,Yo en hp/\w2n hp<=w2n Yz/\Yx r=tab/\Ybd en hp r/\Yaw owns r.
Proof.
intros(hp&old&fresh&warm&Ptr&_&Fit&_&_&_&_&_&_&_&B&T&W&Group&_)
(base&specs&spec&Which&Member&Slot).
assert(Row:exists r,List.In r((old++fresh)++warm) /\Yx r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(YeLv en bs _ _ spec tab B Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeLv en tx _ _ spec tab T Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeLv en msg _ _ spec tab W Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;auto|exact E]. }
destruct Row as(r&I&Address);destruct(proj1 Group r I)as(Ready&Apart).
exists hp,r;auto.
Qed.
Theorem Yfkn {F}(en:state 64 F)bs tx msg fence first owns log tab:Y7 en bs tx msg fence first owns ->owns log YJ ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "t")tab ->YeLu en bs tx msg tab ->YfkV en.
Proof.
intros Tables Log G T Slot;destruct(Yfkm en bs tx msg fence first owns tab Tables Slot)as(hp&r&Ptr&Fit& <- &Ready&Apart).
exists hp,log,r;exact(conj Ptr(conj G(conj T(conj Ready(fun b n S=>Apart _ _ _ _ Log S))))).
Qed.
Theorem Yfko {F}(en u:state 64 F)bs tx msg fence first owns log:code en=Yh ->reached Yct en(YKY false)u ->Y7 u bs tx msg fence first owns ->owns log YJ ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YfkV u.
Proof.
intros C Visit Tables O G.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yfkl en u tx C Visit Ts)as(tab&Named&Slots).
apply(Yfkn u bs tx msg fence first owns log tab Tables O G Named).
destruct Slots as[Slot|Slot];[exists tx,tx_rows,(Build_record_table 16 20 24 32)|exists tx,tx_rows,(Build_record_table 48 32 32 8)];split;[right;left;auto|split;[cbn;tauto|exact Slot]|right;left;auto|split;[cbn;tauto|exact Slot]].
Qed.
End QbIT.
Module QbIU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIR QbIT QbI3 QbI5 QbI6 QbIP QtK QmI Qd0 QQ QT QN QJ Qao Qaf QaR Qax9 QaA QaI QaW QaQ QU QaH QbI2 Qak QY Qc6 Qbd Qnq Qab Qjn QG.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfkp {F}(s e:state 64 F)(x:exp 64):=match x with|Var Local name=>exists tab lo,sourceBase<=w2n tab/\Ya s name tab/\YOi s lo tab 20 24|_=>exists bs tx msg fence first owns,Y7 e bs tx msg fence first owns/\
(x=Ya9(strlit "ev")168 ->forall tab,eval s x=Some(ValWord tab) ->Yan e msg 152 tab)end.
Lemma Yfkq {F}(s:state 64 F)g p off tab:FLOOKUP(globals s)g=Some(ValWord p) ->eval s(Ya9 g off)=Some(ValWord tab) ->Yan s p off tab.
Proof.
intros G Read;destruct(YcNg s g off _ Read)as(holder&w&Gl&Dom&Slot&E).
rewrite G in Gl;injection Gl as<-;injection E as<-;exact(conj Dom Slot).
Qed.
Theorem Yfkr {F}(en s:state 64 F)site xs b ls rt:mapped en ->reached Yct en site s ->YN site(strlit "htab_set")xs ->YfkX site=false ->YfjR site=false ->Yfjb site=false ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->
(forall x key value,xs=[x;key;value] ->Yfkp s(set_locals ls(dec_clock s))x) ->exists hp r,YLr(set_locals ls(dec_clock s))hp r.
Proof.
intros M Visit Here Fw S R Enter Input;pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Yfkh en s site xs(proj1 M)Visit Here Fw S R)as(x&key&value& -> &Cases).
specialize(Input x key value eq_refl).
destruct Cases as[->|[->|Fields]].
- destruct Input as(tab&lo&Base&T&St);exact(YfjI s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct Input as(tab&lo&Base&T&St);exact(YfjI s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct(Ydl s _ _ b ls rt _ _ _ 0%nat(strlit "t")x(proj1 Ms)Enter YfjF eq_refl eq_refl)as(tab&_&V&T).
set(e:=set_locals ls(dec_clock s))in*.
assert(Facts:exists bs tx msg fence first owns,Y7 e bs tx msg fence first owns/\YeLu e bs tx msg tab).
{ destruct Fields as[->|[->|[->|[->| ->]]]];destruct Input as(bs&tx&msg&fence&first&owns&Tables&Warm);exists bs,tx,msg,fence,first,owns;split;try exact Tables;pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
- exists bs,(block_rows++[YaF]),YaF;split;[auto|split;[apply List.in_or_app;right;now left|exact(Yfkq s _ bs 72 tab Bs V)]].
- exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(Yfkq s _ tx 8 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 24 52 56 32);split;[right;left;auto|split;[cbn;tauto|exact(Yfkq s _ tx 24 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(Yfkq s _ tx 40 tab Ts V)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Warm eq_refl tab V)]]. }
destruct Facts as(bs&tx&msg&fence&first&owns&Tables&Slot).
destruct(Yfkm e bs tx msg fence first owns tab Tables Slot)as(hp&r&Ptr&Fit& <- &Ready&Apart).
exists hp,r;exact(conj Ms(conj T(conj Ptr(conj Fit Ready)))).
Qed.
End QbIU.
Module QbIV.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdN Qbu Qds Qir QJ Qaf Qao Qbn Qah QN SiteTracker QfN QaU QDU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QhC QpQ Qm8 SiteEm Qci.
Section Prefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variables(leaf callee_mark:prog 64->bool)(callee:funname->bool).
Hypothesis same:forall x y,Yy y=Yy x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.QhC.YwE root start P p.
Hypothesis calls:forall p f xs,callee f=true ->YN p f xs ->Yhn root start P p f xs.
Hypothesis scope:forallb(fun p=>negb(leaf p) ||forallb(fun q=>negb(callee_mark q))(subs p))(subs root)=true.
Theorem Yfks q t:YeN leaf callee root=true ->P start ->lreach root start q t ->callee_mark q=true ->P t.
Proof.
intros Check Init At Mark.
assert(Both:forall p s,lreach root start p s ->lreach p s q t ->YeN leaf callee p=true/\ P s).
{ intros p s Path;induction Path as[|p s x v Path IH Edge];intros Tail;[auto|].
pose proof(Yp0 _ _ _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Edge)Tail)as From.
destruct(IH From)as(Q&Own).
assert(Off:leaf p=false).
{ pose proof(proj1(forallb_forall _ _)scope _(lreach_sub _ _ _ _ Path))as G.
apply orb_true_iff in G as[G|G];[exact(proj1(negb_true_iff _)G)|].
pose proof(proj1(forallb_forall _ _)G _(lreach_sub _ _ _ _ From))as Bad.
change(negb(callee_mark q)=true)in Bad;rewrite Mark in Bad;discriminate. }
clear IH From Tail;rename x into next.
destruct Edge;cbn[YeN]in Q;rewrite Off in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(YevR root start P same leaf callee leaves calls p A s None u(lrs _ _ _ _ _ _ Path(l_seql p q0 s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s(dec_clock s)eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[YeN];rewrite Off,Ord,B;reflexivity|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+exact(YevR root start P same leaf callee leaves calls p B(dec_clock s)None u(lrs _ _ _ _ _ _ Path(l_wbody g p s w H H0 H1))(same s(dec_clock s)eq_refl Own)H2 Logic.I).
+pose proof(YfT p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u(set_var key val(set_locals(locals s)u))eq_refl).
exact(calls(DecCall key sh f args _)f args Ready(conj eq_refl eq_refl)s body ls rt(Some(panSem.Return val))u Path Own H H0 Logic.I). }
exact(proj2(Both q t At(lr0 _ _))).
Qed.
End Prefix.
End QbIV.
Module QbIW.
Import Base.
Import panLang.
Import panSem panProps.
Import QhC QdN QJ Qaf Qah QQ Qaa QQw QN SiteTracker QiA Qao Qab.
Import QbIV Qm8 SiteEm Qci Qbn.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variables(leaf mark:prog 64->bool)(callee:funname->bool).
Theorem Yfkt q t:mapped start ->YeN leaf callee root=true ->forallb(fun p=>negb(leaf p) ||forallb(fun q=>negb(mark q))(subs p))(subs root)=true ->
(forall p,leaf p=true ->ProofBatch0063.QhC.YwE root start P p) ->
(forall p f args,callee f=true ->YN p f args ->Yhn root start P p f args) ->P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Check Scope Leaves Calls Init At Mark.
set(Q:=fun s:state 64 F=>forall u,Yy u=Yy s ->memaddrs u=memaddrs start ->be u=be start ->P u).
assert(Same:forall s t,Yy t=Yy s ->Q s ->Q t).
{ intros s v E Hold u Eu;rewrite E in Eu;exact(Hold u Eu). }
assert(Domain:forall p z,lreach root start p z ->memaddrs z=memaddrs start/\be z=be start).
{ intros p z R;pose proof(Yac _ _ _ _ R)as Path;split;[rewrite(proj2(path_mapped _ _ _ _ M Path));exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ Path)]. }
assert(Work:forall p f args,callee f=true ->YN p f args ->Yhn root start Q p f args).
{ intros p f args A H s body ls rt r z Site Inv Enter E Flow u Obs Dom Byte.
destruct(Domain _ _ Site)as(D&B).
pose proof(Calls p f args A H s body ls rt r z Site(Inv s eq_refl D B)Enter E Flow)as End.
destruct(evaluate_invariants _ _ _ _ E)as(Dz&_&Bz&_).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
assert(Leaf:forall p,leaf p=true ->ProofBatch0063.QhC.YwE root start Q p).
{ intros p On s o z Path Live Run Flow u Obs Dom Byte.
destruct(Domain _ _ Path)as(D&B).
pose proof(Leaves p On s o z Path(Live s eq_refl D B)Run Flow)as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz&_&Bz&_).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
pose proof(Yfks root start Q leaf mark callee Same Leaf Work Scope q t Check(fun u MG D B=>locality start u MG D B Init)At Mark)as Finish.
exact(Finish t eq_refl(proj1(Domain _ _ At))(proj2(Domain _ _ At))).
Qed.
End Heap.
End QbIW.
Module QbIX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Definition Yfku(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with Var Local n::_=>bool_decide(f=strlit "htab_set") &&(bool_decide(n=strlit "written")||bool_decide(n=strlit "set_for"))
|_=>false end|_=>false end.
Example pair_local_scope:forallb(YaG Yfku YfjS)(functions guestAst)=true/\
(keeps_local(strlit "written")Yjz&&nobind(strlit "written")Yjz=true) /\
(keeps_local(strlit "set_for")Yjz&&nobind(strlit "set_for")Yjz=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfkv {F}(s e:state 64 F)written second name tab:Yip s written second ->(tab=written \/tab=second) ->Ya s name tab ->Yfkp s e(Var Local name).
Proof.
intros(hp&a&b&Ptr&Al&Max&Gr)InTab Named.
assert(I:exists ar,List.In(auth_row tab ar)[auth_row written a;auth_row second b]).
{ destruct InTab as[->| ->];[exists a;now left|exists b;right;now left]. }
destruct I as(ar&Member);pose proof(proj1(proj1 Gr _ Member))as Ready.
pose proof Ready as(Base&_&_&Contents).
exists tab,tab;split;[exact Base|split;[exact Named|]].
exists hp,ar;split;[exact Ptr|split;[exact Al|split;[exact Max|split;[exact Contents|]]]].
assert(A:Yaw(YsS tab tab)(auth_row tab ar)).
{ intros d len c k(-> & ->)Seg;left;pose proof(proj1(Yde s hp _ c k Ready Seg))as Low;change(w2n tab<=w2n c)in Low;lia. }
exact(proj1(Yfk _ _)A tab(w2n tab-w2n tab)(conj eq_refl eq_refl)).
Qed.
Definition Yfkw {F}(en:state 64 F):=forall gate written second site s xs,lreach Yct en Yjz gate ->lreach Yjz gate site s ->Yfku site=true ->YN site(strlit "htab_set")xs ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yip gate written second ->Yip s written second.
Theorem Yfkx input ctxt s0 k en site s name key value e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->Yfjg en ->Yfkw en ->reached Yct en site s ->YN site(strlit "htab_set")[Var Local name;key;value] ->YfjR site=false ->Yfjb site=false ->(name=strlit "written" \/name=strlit "set_for") ->Yfkp s e(Var Local name).
Proof.
intros D start Root Keys Carry Visit Here S R Names.
assert(M:Yfku site=true)by(destruct site;try contradiction;destruct Here as[-> ->];destruct Names as[->| ->];reflexivity).
destruct pair_local_scope as(Closed&KW&KS).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
pose proof(YfjT Yfku en s site Closed C Visit M)as Lex.
destruct(Yfji input ctxt s0 k en site s _ D Root Lex Here S R Keys)as(gate&tab&second&P&Path&Order&Pair&First&Second).
pose proof(Carry gate tab second site s _ P Path M Here Order First Second Pair)as Live.
destruct Names as[->| ->].
- apply(Yfkv s e tab second _ tab Live(or_introl eq_refl));unfold Ya;rewrite(YiR _ _ _ _ _ KW Path);exact First.
- apply(Yfkv s e tab second _ second Live(or_intror eq_refl));unfold Ya;rewrite(YiR _ _ _ _ _ KS Path);exact Second.
Qed.
Lemma Yfky site x key value:YN site(strlit "htab_set")[x;key;value] ->Yfku site=true ->exists name,x=Var Local name/\(name=strlit "written" \/name=strlit "set_for").
Proof.
destruct site;cbn[YN];try contradiction;intros[-> ->];destruct x;try discriminate;match goal with|- context[Var ?sc _]=>destruct sc end;try discriminate;cbn[Yfku];intros P;apply andb_true_iff in P as(_&N);apply orb_true_iff in N;eexists;split;first[reflexivity|destruct N as[N|N];apply bool_decide_spec in N;auto].
Qed.
End QbIX.
Module QbIY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qt4 QN QT QJ Qaf QQ Qam Qab Qaa Qac Qaw Qbn QaU QdT Qb0I QaP Qao Qad Qae Qjn QbP Q2B QdI Qa0 Qag QU QZ QaN Qaj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QtK Qbg QQd Qo3 Qbm Qbb Qaby Qpm Qap.
Import SiteTracker.
Lemma Yfkz {F}(s t:state 64 F)r:mapped s ->evaluate(Ybol,s)=(r,t) ->YaX r ->exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "code")val(set_locals(locals s)z)in
lchild Ybol s first_tail mid/\
evaluate(first_tail,mid)=(r,last) /\Yl t=Yl last.
Proof.
intros M E Flow;unfold Ybol in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(first_tail,_))as[o last]eqn:Rest in E;injection E as<- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply l_cont;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as<- <-;destruct(YcD s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.
Lemma Yfl0 {F}(s t:state 64 F)r:mapped s ->evaluate(copy_tail,s)=(r,t) ->YaX r ->exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")copy_args b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yl mid=Yl z/\
evaluate(Yboi,s)=(None,mid) /\evaluate(YT6,mid)=(r,t).
Proof.
intros M E Flow;unfold copy_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yboi,s))as[o mid]eqn:C in E.
assert(Out:YaX o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
pose proof C as Run;unfold Yboi in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];injection Run as<- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as<- <-;destruct(YcD s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Lemma Yfl1 {F}(s t:state 64 F)dst i n tail r:mapped s ->Ya s YUZ dst ->i<3 ->w2n dst+23<=dimword 64 ->evaluate(Seq(prefix_byte i n)tail,s)=(r,t) ->YaX r ->exists u,evaluate(prefix_byte i n,s)=(None,u) /\evaluate(tail,u)=(r,t) /\
locals u=locals s/\globals u=globals s/\YdH s u(w2n dst)23.
Proof.
intros M D Off Fit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(prefix_byte i n,s))as[o u]eqn:B in E.
assert(Out:YaX o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
assert(Done:o=None).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QQd.Ydqq _ _ _ _ _ B).
- change(tag=strlit "EvmErr")in Out;subst tag;exfalso.
exact(Ykm _(YjV 0) (prefix_byte i n)eq_refl s u _(proj1 M)B). }
subst o.
assert(Addr:eval s(Yboh i)=Some(ValWord(dst+n2w i)%w)).
{ unfold Yboh;destruct(N.eqb_spec i 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact D|exact(Ybe _ _ _ _ D)]. }
exists u;split;[exact B|split;[exact E|]].
apply(YEV(Yboh i) (Const(n2w n))s u(dst+n2w i)%w(w2n dst)23 Addr);[rewrite Yq by lia;lia|exact B].
Qed.
Lemma Yfl2 {F}(s t:state 64 F)dst:mapped s ->Ya s YUZ dst ->w2n dst+23<=dimword 64 ->evaluate(Yboi,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)23.
Proof.
intros M D Room Run;destruct(Yc5 s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
change(extra.OPT_MMAP(eval s)[increment YUZ(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Ybe s _ dst _ D)in Args.
destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Addr:w2n(dst+n2w 3)%w=w2n dst+3)by(rewrite Yq by lia;reflexivity).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YXF en z(dst+n2w 3)%w 20 ret eq_refl eq_refl ltac:(reflexivity)ltac:(lia)Body)as Cells;pose proof(YNT en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[exact(eq_trans(f_equal(@globals _ _)Frame)Globals)|]].
intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;apply Cells;lia.
Qed.
Theorem Yfl3 {F}(s t:state 64 F)hp r:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Ybol,s)=(r,t) ->YaX r ->exists mid last,lreach Ybol s YT6 mid/\Ya mid YUZ hp/\
evaluate(YT6,mid)=(r,last) /\Yl t=Yl last/\
Yo mid(Yab hp(n2w 24)) /\w2n hp+24<=w2n(Yab hp(n2w 24))<=w2n Yz/\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s/\be mid=be s/\YdH s mid(w2n hp)23.
Proof.
intros M H Max Eval Flow.
destruct(Yfkz s t r M Eval Flow)as(b&ls&rt&val&z&last&En&Alloc&Edge&Tail&End).
destruct(Y9l s z _ b ls rt val(proj1 M)En Alloc)as(dst&nb&Hd&Arg& -> &Mem&Dom&Byte&Code&Keys&Top&Fit&Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as<-;injection Arg as N;subst nb.
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Room:w2n hp+23<=dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 24)));lia).
set(entry:=set_var YUZ(ValWord hp)(set_locals(locals s)z))in*.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Edge)as Lex.
pose proof(Yac _ _ _ _ Lex)as Path.
change(reached Ybol s first_tail entry)in Path.
assert(Dst:Ya entry YUZ hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yfl1 entry last hp 0 239 Ybok r(path_mapped _ _ _ _ M Path)Dst ltac:(lia)Room Tail Flow)as(u0&B0&R0&L0&G0&F0).
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ B0))as P0.
assert(D0:Ya u0 YUZ hp)by(unfold Ya;rewrite L0;exact Dst).
destruct(Yfl1 u0 last hp 1 1 Yboj r(path_mapped _ _ _ _ M P0)D0 ltac:(lia)Room R0 Flow)as(u1&B1&R1&L1&G1&F1).
pose proof(reached_child _ _ _ _ _ _ P0(seq_right_run _ _ _ _ B1))as P1.
assert(D1:Ya u1 YUZ hp)by(unfold Ya;rewrite L1;exact D0).
destruct(Yfl1 u1 last hp 2 0 copy_tail r(path_mapped _ _ _ _ M P1)D1 ltac:(lia)Room R1 Flow)as(u2&B2&R2&L2&G2&F2).
pose proof(reached_child _ _ _ _ _ _ P1(seq_right_run _ _ _ _ B2))as P2.
assert(D2:Ya u2 YUZ hp)by(unfold Ya;rewrite L2;exact D1).
pose proof(path_mapped _ _ _ _ M P2)as Mu.
destruct(Yfl0 u2 last r Mu R2 Flow)as(p&loc&sh&v&fin&mid&Call&Copy&Fr&Copied&Rest).
pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run _ _ _ _ Copied))as Reached.
destruct(Yfl2 u2 mid hp Mu D2 Room Copied)as(L&G&Fcopy).
assert(Named:Ya mid YUZ hp)by(unfold Ya;rewrite L;exact D2).
assert(Gl:globals mid=globals z)by(rewrite G,G2,G1,G0;reflexivity).
pose proof(reached_byte_order _ _ _ _ Reached)as Order.
exists mid,last;split;[exact(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Lex(l_seqr _ _ _ _ B0))(l_seqr _ _ _ _ B1))(l_seqr _ _ _ _ B2))(l_seqr _ _ _ _ Copied))|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yo;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[rewrite(proj2(path_mapped _ _ _ _ M Reached)),(proj2 M);reflexivity|split;[exact Order|]]].
intros a Away;rewrite(Fcopy a Away),(F2 a Away),(F1 a Away),(F0 a Away);exact(f_equal(fun m=>m a)Mem).
Qed.
Import Qn1 QeJ QfG.
Theorem Yfl4 {F}(s t:state 64 F)r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->evaluate(Ybol,s)=(r,t) ->YaX r ->exists hp mid last,Yo s hp/\lreach Ybol s YT6 mid/\
Ya mid YUZ hp/\evaluate(YT6,mid)=(r,last) /\Yl t=Yl last/\scan mid/\
Yo mid(Yab hp(n2w 24)) /\w2n hp+24<=w2n(Yab hp(n2w 24))<=w2n Yz/\
YdH s mid(w2n hp)23/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
Proof.
intros scan M Gr Own E Out;pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_).
destruct(Yfl3 s t hp r M Ptr Cap E Out)as(mid&last&At&Dst&Tail&Frame&Top&Size&Names&Dom&Byte&Mem).
exists hp,mid,last;split;[exact Ptr|split;[exact At|split;[exact Dst|split;[exact Tail|split;[exact Frame|]]]]].
split;[|exact(conj Top(conj Size(conj Mem Names)))].
refine(Yep1 s mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp _ 48
ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own Ptr Top(Ylx _ _)ltac:(lia)_ Dom Byte _).
- intros k InK;apply Names;destruct InK as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- intros a Fit _;exact(Mem a(or_introl Fit)).
Qed.
End QbIY.
Module QO0.
Import Qar.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QawD QawF Qaw9 QWo QU3 QfJ Qbh QaEo QbQ Qaw8 Qn0 Qag QfS Qfh Qac.
Import Parameters SourceSemantics.
Import QaP QbHh QawI QeJ Qn1 QfG.
Import QbHj QwG Qkx Qjz Qao Q7g QtK QbB Qkr.
Import asm.
Import panLang.
Import Qa4 QVw QbHi QqJ Qap Qgh Qfp QaB.
Import extra.
Import QGM QbI4 Qjn Qdy Qbf Qbg Q6O QzP Qbe QbI7 QbI8 Qbn QaV.
Local Opaque evaluate Yh.
Definition Ygk:prog 64:=match Yjz with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq loop _)))=>loop|_=>Skip end.
Definition Yfl5 n:exp 64:=panLang.Load One(increment(strlit "te")(n2w n)).
Example authorization_loop_shape:Yjz=Dec(strlit "auths")One(Yfl5 144)(Dec(strlit "n")One(Yfl5 152)(Dec(strlit "i")One(Const(n2w 0))
(Seq Ygk(panLang.Return(Const(n2w 0)))))).
Proof. reflexivity. Qed.
Local Opaque Ygk.
Theorem Yfl6 {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y6X=Some(ValWord msg) ->YrP s msg bs ->evaluate(Yct,s)=(Ydy raised ret,t) ->exists written second stop head last te ben auths count r,Yo s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\
YAG head Yml written 20 24 second/\YxJ head second stop 20 24/\scan head/\YRL s head written/\
reached Yct s Ygk head/\evaluate(Ygk,head)=(r,last) /\YaX r/\clock t<=clock last/\Yl t=Yl last/\
Yj s msg 8=Word te/\Yj s msg 0=Word ben/\Yj head te 144=Word auths/\Yj head te 152=Word count/\
Ya head(strlit "written")written/\Ya head(strlit "set_for")second/\
Ya head(strlit "msg")msg/\Ya head(strlit "te")te/\Ya head(strlit "benv")ben/\
Ya head(strlit "auths")auths/\Ya head(strlit "n")count/\Ya head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(Yfje Yct s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec(reached_root _ _)Run)as(tab&second&stop&gate&outer&te&ben&H&Base&Order&St&New&Sg&Fg&Site&Tail&Frame&Tv&Bv&W&Sf&Lm&Lt&Lb).
rewrite authorization_loop_shape in Site,Tail.
destruct(YfjM _ _ _ _ _ _ _ _ _ Site Tail)as(auths&u&ReadA&At1&R1&F1).
destruct(YfjM _ _ _ _ _ _ _ _ _ At1 R1)as(count&v&ReadN&At2&R2&F2).
destruct(YfjM _ _ _ _ _ _ _ _ _ At2 R2)as(i&last&I&At3&R3&F3).
injection I as<-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in*end.
assert(At:reached Yct s Ygk head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(Ygk,head))as[r z]eqn:E.
assert(Exit:YaX r/\Yl t=Yl z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first[reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_<=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _<-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow&Finish).
assert(Time:clock t<=clock z)by(pose proof(YaO _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(YIK _ _ _ _ ReadA)as(a&La&A);change(Ya gate(strlit "te")a)in La;unfold Ya in La,Lt;rewrite Lt in La;injection La as<-.
destruct(YIK _ _ _ _ ReadN)as(a&La&Nn);unfold Ya in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as<-.
assert(Sh:scan head)by(exact(Yyd gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Site)eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold Ya in*;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
End QO0.
Module Q9n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import QpQ SiteTracker.
Definition Yfl7(f:funname):bool:=existsb(fun g=>bool_decide(f=g))
(List.map strlit["recover_authority";"warm_address";"validate_authorization_checks";"account_exists";
"charge_state_gas";"charge_gas";"htab_set";"get_pre_state_account";"get_code";"set_code";"increment_nonce"]).
End Q9n.
Module QbIZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Local Opaque evaluate Yh guestAst.
Import QtK QO0.
Import QbC QbIY QZ.
Definition Yfl8:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "set_for");Var Local(strlit "authority");Const(n2w 1)].
Example publisher_parent:YpW Ybom(Seq Yfl8 Ybol).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfl9 {F}(start s:state 64 F)q:code start=Yh ->reached QG.entry_call start q s ->Ybom q=true ->q=Ybol.
Proof.
intros C At Pass;destruct(Yko _ _ _ _ _ publisher_parent C At Pass)as(u&Site&Child).
inversion Child;subst;try reflexivity;discriminate Pass.
Qed.
End QbIZ.
Module QbIa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC QpQ Qah Qac Qbn Qbg QbI.
Definition YflA(q:prog 64):=Ybom q||Ylr q.
Definition YflB f:=Yfl7 f||arithmetic_reader 8 f.
Lemma YYj {F}(s t:state 64 F)written second:w2n written<=w2n second ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yip s written second ->Yip t written second.
Proof.
intros Order Data Dom Byte Pair;pose proof Pair as(hp&a&b&H&A&Cap&_).
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(Top:Yo t hp)by(unfold Yo;rewrite G;exact H).
exact(YuJ s t written second hp hp Pair H Top A ltac:(lia)Dom Byte(fun c _ _=>f_equal(fun m=>m c)(f_equal fst Data))Order).
Qed.
Lemma YflC {F}(start en:state 64 F)root written second:mapped start ->reached QG.entry_call start root en ->w2n written<=w2n second ->let P:=fun t:state 64 F=>Yip t written second in(forall site f xs,Yfl7 f=true ->YN site f xs ->Yhn root en P site f xs) ->
(forall q,YflA q=true ->ProofBatch0063.QhC.YwE root en P q) /\
(forall q f args,YflB f=true ->YN q f args ->Yhn root en P q f args).
Proof.
intros M At Order P Writers;pose proof(path_mapped _ _ _ _ M At)as Mg;split.
- intros q Leaf x o t Lex Live Run Flow;pose proof(Yac _ _ _ _ Lex)as Visit;pose proof(path_mapped _ _ _ _ Mg Visit)as Mx.
apply orb_true_iff in Leaf as[Code|Pure].
+pose proof(Yfl9 start x q(proj1 M)(Yn _ _ _ _ _ _ At Visit)Code)as ->.
pose proof Live as(hp&a&b&H&Al&Max&_).
destruct(Yfl3 x t hp o Mx H Max Run Flow)as(mid&last&Sub&Name&Pub&End&Top&Size&_&Dom&Byte&Mem).
assert(Lm:P mid).
{ apply(YuJ x mid written second hp _ Live H Top(Ylx _ _)ltac:(lia)Dom Byte);[intros;apply Mem;left;lia|lia]. }
pose proof(Yp0 _ _ _ _ _ _ Lex Sub)as Within.
assert(Final:P last).
{ refine(YEt YT6 mid P(fun _=>false)Yfl7(path_mapped _ _ _ _ Mx(Yac _ _ _ _ Sub))
(fun x y _=>YYj x y written second ltac:(lia))_ _ _ o last Lm Pub Flow).
- intros p Bad;discriminate Bad.
- intros p f args Write Call u body loc sh r v V Inv Enter E Out;exact(Writers p f args Write Call u body loc sh r v(Yp0 _ _ _ _ _ _ Within V)Inv Enter E Out).
- vm_compute;reflexivity.
}
exact(YYj last t written second ltac:(lia)(f_equal(@Yy _)End)
(f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Final).
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YYj x t written second ltac:(lia)(Ydq no_reads Yhb q Pure x t o(proj1 Mx)Run)D B Live).
- intros q f args Allow Call;apply orb_true_iff in Allow as[Write|Read];[exact(Writers q f args Write Call)|].
intros x body ls rt r z Lex Live(vs&Args&Look&_)Run _;pose proof(Yc2 _ _ _ _(proj1 Mg)Lex)as C.
rewrite C in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YYj x z written second ltac:(lia)(YbV 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z r C Run)D B Live).
Qed.
End QbIa.
Module QbIb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ.
Example charge_heap_check:forallb(entry_ok(strlit "heap_ptr")fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbIb.
Module Q9E.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qhv Qcp QbQ QaU Qnm Q0h Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qoy Qip QaI Qlx Qah Qac Qnq QN QJ Ql7 Qfh Qaf.
Import lemmas.
Import Qb73 QaR Qbq Qa9 QaH QaQ QaW QaA Qax9 Qnm QqJ QwG Qci.
Import Q18 QbL Qcs Qi3 QaM Qco Qao QpD Qfl QfE QaS QdA Qax Qbj QfR QhC SiteTracker Qab Qaa QJ.
Example recovery_frontier_checks:YjY[]Ykx=true/\ Yhm Ykx=true/\
excludes_site Yl1 Ymb Ykx=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YflD {F}(s t:state 64 F)hp out:code s=Yh ->base_addr s=n2w sourceBase ->Yo s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yz ->evaluate(Ykx,s)=(out,t) ->Y7z out ->exists top,Yo t top/\ aligned 3 top/\ w2n hp<=w2n top<=w2n Yz.
Proof.
intros C Base H Low A Cap Run Resume.
destruct recovery_frontier_checks as(Marks&Pure&No).
assert(Init:Ygg s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:YUe Ykx s 0).
{ apply(Yb2I Ykx s C Marks);intros lower Old key sh tail st Visit Bound.
exact(YbL3 Ykx s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(Ywf Ykx s 0 C Base Rel(Ykx,s) (reached_root _ _)Pure _ t Run Resume(N.le_0_l _)Init)as(top&Top&_&_&Al).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YVC _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h&Ptr&Size).
rewrite Top in Ptr;injection Ptr as<-;exists top;auto.
Qed.
Definition YflE {F} root(gate:state 64 F)site xs written second:=forall u b ls rt out t hp,lreach root gate site u ->QJ.entry_call u(strlit "recover_authority")xs b ls rt ->Yip u written second ->Yo u hp ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell.
Theorem YflF {F} root(gate:state 64 F)site xs written second:mapped gate ->base_addr gate=n2w sourceBase ->w2n written<=w2n second ->YflE root gate site xs written second ->Yhn root gate(fun t=>Yip t written second)site(strlit "recover_authority")xs.
Proof.
intros M Base Order Cells u b ls rt out t Path Pair Enter Run Good.
pose proof(Yac _ _ _ _ Path)as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
change(b=Ykx)in Id;subst b.
pose proof Pair as(hp&a&d&H&A&Cap&Group).
pose proof(proj1(proj1(proj1 Group _(or_introl eq_refl))))as BaseW.
change(sourceBase<=w2n written)in BaseW.
pose proof(Yuv u written second hp Pair H)as Floor.
assert(Res:Y7z out)by(destruct out as[[| | | |v|tag err|event]|];cbn in*;tauto).
destruct(YflD(set_locals ls(dec_clock u))t hp out(proj1 Mu)
(eq_trans(YO1 _ _ _ _ At)Base)H ltac:(lia)A Cap Run Res)as(top&Top&Al&Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YuJ u t written second hp top Pair H Top Al Size D B(Cells u _ ls rt out t hp Path Enter Pair H Run Good)Order).
Qed.
End Q9E.
Module QbIc.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qjn QGM QbQ Qas QbA Qdc Qa3 Qaq Qdy Qae Qad QZ.
Open Scope N_scope.
Import Q18 QbEL QT QU QJ Qf6 QQ QG Qaf Qab Qb3.
Definition Yj3(owns:word 64->N->Prop) (key b:word 64)n:=owns b n \/ (b=key/\ n=24).
Theorem YflG {F}(s t:state 64 F)hp owns prefix row suffix key value ret:YdQ s hp(Yj3 owns key)(prefix++row::suffix) ->List.NoDup(map Yx(prefix++row::suffix)) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n key ->w2n key+24<=w2n hp ->Yau row=20 ->
(forall a,Ycz key 20 a ->YB key 24 a) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YdQ t stop(Yj3 owns key)(prefix++YdD row new::suffix) /\
forall b n a,Ym0(Yj3 owns key)(prefix++suffix)b n ->YB b n a ->memory t a=memory s a.
Proof.
intros Group Unique Bounds Base Room Width Query Hp Al Cap M Tab K V Run.
apply(YczR s t hp(Yj3 owns key)prefix row suffix key value ret Group Unique).
- intros b n[Owned|(-> & ->)];[exact(Bounds b n Owned)|lia].
- intros cell Q;exists key,24;split;[left;right;auto|apply Query;rewrite<-Width;exact Q].
- rewrite Width;pose proof(w2n_lt hp);lia.
- exact Hp.
- exact Al.
- exact Cap.
- exact M.
- exact Tab.
- exact K.
- exact V.
- exact Run.
Qed.
End QbIc.
Module QbId.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qjn QGM QbQ Qas QbA Qdc Qa3 Qaq Qdy Qae Qad QZ.
Open Scope N_scope.
Import Q18 QbEL QT QU QJ Qf6 QQ QG Qaf Qab Qb3.
Import QbIc QfV QCc.
Theorem YflH {F}(s t:state 64 F)hp owns row peer key value ret:YdQ s hp owns[row;peer] ->Yx row<>Yx peer ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n key ->w2n key+24<=w2n hp ->Yau row=20 ->
(forall b n,YZ row b n ->YV key 24 b n) ->
(forall a,Ycz key 20 a ->YB key 24 a) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")(Yx row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top a,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YdQ t top owns[YdD row a;peer] /\
forall b n c,Ym0 owns[peer]b n ->YB b n c ->memory t c=memory s c.
Proof.
intros(Items&Apart)Ne Bounds Low High Width KeySafe Query Hp Al Cap M Tab K V Run.
set(Y:=Ym0 owns[peer]).
destruct(Items row(or_introl eq_refl))as(R&Safe).
destruct(Items peer(or_intror(or_introl eq_refl)))as(P&PSafe).
assert(PeerFit:forall b n,YZ peer b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n Seg;destruct P as(B&_&S&Ct);exact(Yhi _ _ _ _ _ _ Ct B S b n Seg). }
assert(YFit:forall b n,Y b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(p& [<-|[]] &S)];[exact(Bounds b n O)|exact(PeerFit b n S)]. }
assert(Single:YdQ s hp(Yj3 Y key) [row]).
{ split;[|intros p q[<-|[]][<-|[]]N;contradiction].
intros p[<-|[]];split;[exact R|];intros b n c k[[O|(p& [<-|[]] &S)]|(-> & ->)]C.
- exact(Safe b n c k O C).
- exact(Apart row peer(or_introl eq_refl)(or_intror(or_introl eq_refl))Ne b n c k S C).
- exact(KeySafe c k C). }
destruct(YflG s t hp Y[]row[]key value ret Single
ltac:(constructor;[intros[]|constructor])YFit Low High Width Query Hp Al Cap M Tab K V Run)as(top&a&Top&AlTop&Span&G&Keep).
assert(Frame:forall b n c,Y b n ->YB b n c ->memory t c=memory s c).
{ intros b n c O C;exact(Keep b n c(or_introl(or_introl O))C). }
destruct(proj1 G _(or_introl eq_refl))as(New&NewTableApart).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Pnew:YaB t top peer).
{ destruct P as(B&W&S&Ct);split;[exact B|split;[exact W|split;[exact S|]]].
refine(YfL s t hp top _ _ _(table_lanes peer)_ Ct(proj1 Span)W eq_refl D Byte _).
intros b n c Seg C;apply(Frame b n c);[right;exists peer;exact(conj(or_introl eq_refl)Seg)|exact C]. }
assert(Cross:Yaw(YZ peer)(YdD row a)).
{ intros b n c k S C;apply(NewTableApart b n c k);[left;right;exists peer;exact(conj(or_introl eq_refl)S)|exact C]. }
exists top,a;split;[exact Top|split;[exact AlTop|split;[exact Span|split;[|exact Frame]]]].
split.
- intros r[<-|[<-|[]]];[split;[exact New|]|exact(conj Pnew PSafe)].
intros b n c k O C;exact(NewTableApart b n c k(or_introl(or_introl O))C).
- intros p q[<-|[<-|[]]][<-|[<-|[]]]Different;try contradiction;[exact Cross|exact(YBD _ _ Cross)].
Qed.
Lemma YflI {F}(s:state 64 F)hp owns a b:YdQ s hp owns[a;b] ->YdQ s hp owns[b;a].
Proof. apply YczJ;cbn;tauto. Qed.
Theorem YflJ {F}(s t:state 64 F)hp(X extra:word 64->N->Prop)written second a b tab key ret:let kept:=fun base len=>X base len \/extra base len in
YdQ s hp kept[auth_row written a;auth_row second b] ->
(forall p k,kept p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n hp) ->written<>second ->(tab=written \/tab=second) ->88<=w2n key ->w2n key+24<=w2n hp ->
(forall row,YaB s hp row ->Yx row=tab ->forall p k,YZ row p k ->YV key 24 p k) ->
(forall c,Ycz key 20 c ->YB key 24 c) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top a1 b1,Yo t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yz/\
YdQ t top kept[auth_row written a1;auth_row second b1] /\
forall p k c,X p k ->YB p k c ->memory t c=memory s c.
Proof.
intros kept Gr Fits Ne[->| ->]Low High Away Query H Al Cap M Tab K V Run.
- destruct(YflH s t hp kept(auth_row written a)(auth_row second b)key(n2w 1)ret Gr Ne Fits Low High eq_refl(Away _(proj1(proj1 Gr _(or_introl eq_refl)))eq_refl)Query H Al Cap M Tab K V Run)as(top&a1&T&A&Bound&Pair&Frame).
exists top,a1,b;split;[exact T|split;[exact A|split;[exact Bound|split;[exact Pair|]]]].
intros p k c O C;exact(Frame p k c(or_introl(or_introl O))C).
- destruct(YflH s t hp kept(auth_row second b)(auth_row written a)key(n2w 1)ret(YflI _ _ _ _ _ Gr)ltac:(change(second<>written);congruence)Fits Low High eq_refl(Away _(proj1(proj1 Gr _(or_intror(or_introl eq_refl))))eq_refl)Query H Al Cap M Tab K V Run)as(top&b1&T&A&Bound&Pair&Frame).
exists top,a,b1;split;[exact T|split;[exact A|split;[exact Bound|split;[exact(YflI _ _ _ _ _ Pair)|]]]].
intros p k c O C;exact(Frame p k c(or_introl(or_introl O))C).
Qed.
End QbId.
Module QbIe.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qjn QGM QbQ Qas QbA Qdc Qa3 Qaq Qdy Qae Qad QZ.
Open Scope N_scope.
Import Q18 QbEL QT QU QJ Qf6 QQ QG Qaf Qab Qb3.
Import extra.
Import Qam QO0 Qiw Qd0 QcA SiteTracker Qao Qaj.
Definition YflK(name:mlstring):list(exp 64):=
[Var Local name;Var Local(strlit "authority");Const(n2w 1)].
Example delegation_insert_sites:allcalls(strlit "htab_set")Ygk=
[YflK(strlit "written");YflK(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Example delegation_table_locals:forallb(fun k=>keeps_local k Ygk&&nobind k Ygk)
[strlit "written";strlit "set_for"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YflL {F}(head u:state 64 F)q args body ls rt written second:mapped head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->lreach Ygk head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock u)in
body=Yi guestFn_htab_set/\
exists tab key,(tab=written \/tab=second) /\Ya u(strlit "authority")key/\
Ya call(strlit "t")tab/\Ya call(strlit "key")key/\Ya call(strlit "value")(n2w 1).
Proof.
intros M W S Lex Here(vs&Args&Look&Tick)call.
pose proof(Yc2 _ _ _ _(proj1 M)Lex)as C.
pose proof(Yaj _ _ _ _ _ _ _ _ _ C setter_decl Look)as ->;split;[reflexivity|].
rewrite C in Look;destruct(Y0y _ _ _ Look)as(tab&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ Lex Here)as In;rewrite delegation_insert_sites in In.
assert(Slots:forall k,List.In k[strlit "written";strlit "set_for"] ->FLOOKUP(locals u)k=FLOOKUP(locals head)k).
{ intros k I;exact(YiR k _ _ _ _(proj1(forallb_forall _ _)delegation_table_locals k I)Lex). }
assert(Operands:forall name,args=YflK name ->Ya u name tab/\Ya u(strlit "authority")key/\val=n2w 1).
{ intros name ->.
destruct(mmap_nth _ _ _ 0%nat _ Args eq_refl)as(x& [= <-] &A).
destruct(mmap_nth _ _ _ 1%nat _ Args eq_refl)as(y& [= <-] &B).
destruct(mmap_nth _ _ _ 2%nat _ Args eq_refl)as(z& [= <-] &D).
injection D as Eq;exact(conj A(conj B(eq_sym Eq))). }
exists tab,key;destruct In as[Eq|[Eq|[]]];destruct(Operands _(eq_sym Eq))as(LocalTab&Auth& ->).
all:split;[|exact(conj Auth(conj T(conj K V)))].
- left;unfold Ya in W,LocalTab;rewrite(Slots _(or_introl eq_refl)),W in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
- right;unfold Ya in S,LocalTab;rewrite(Slots _(or_intror(or_introl eq_refl))),S in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
Qed.
Import QbIc QCc QvB QaU Qbn.
End QbIe.
Module QbIf.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qjn QGM QbQ Qas QbA Qdc Qa3 Qaq Qdy Qae Qad QZ.
Open Scope N_scope.
Import Q18 QbEL QT QU QJ Qf6 QQ QG Qaf Qab Qb3.
Import QbIc QfV QCc.
Import Qb9 Qcj QY.
Definition Yxb {F}(s:state 64 F)tab:=let a:=table_arrays_at(YBW s tab)in w2n(array_order a)+(YcX a+1)*8.
Lemma YflM {F}(s:state 64 F)hp row:YaB s hp row ->Yxb s(Yx row)<=w2n hp.
Proof.
intros R;unfold Yxb;rewrite(YqV s hp row(YaQ _ _ _ R)).
destruct R as(_&_&_&_&_&_&_&Bound&_);exact Bound.
Qed.
Lemma YflN {F}(s t:state 64 F)tab:Yj t tab 48=Yj s tab 48 ->Yj t tab 80=Yj s tab 80 ->Yxb t tab=Yxb s tab.
Proof.
intros Ord Cap;unfold Yxb,YBW,YN9;cbn[table_arrays_at array_order YcX array_half];now rewrite Ord,Cap.
Qed.
Lemma YflO {F}(s:state 64 F)hp row key:YaB s hp row ->Yxb s(Yx row)<=w2n key ->forall p k,YZ row p k ->YV key 24 p k.
Proof.
intros R End p k Seg;unfold Yxb in End;rewrite(YqV s hp row(YaQ _ _ _ R))in End.
assert(AtKey:YaB s key row).
{ destruct R as(Base&Width&Stride&Min&Ks&Ns&Ord&Size&Shape).
exact(conj Base(conj Width(conj Stride(conj Min(conj Ks(conj Ns(conj Ord(conj End Shape)))))))). }
right;exact(proj2(Yde s key row p k AtKey Seg)).
Qed.
End QbIf.
Module QbIg.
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
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY Qbc QaN QdP Qds Qam QcV.
Import panProps.
Import Ast.
Import Qa0a Q5N QwB QQ QdU QcJ QaY.
Definition YflP:=Op asm.Add[Var Local(strlit "arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Lemma YflQ {F}(s:state 64 F)arr idx:Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->eval s YflP=Some(ValWord(Yng arr idx+n2w 8)%w).
Proof.
intros A I;cbn[YflP eval extra.OPT_MMAP];rewrite A,I;unfold Yng,Ygr.
change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
Qed.
Lemma YflR {F}(s t:state 64 F)arr idx p n width hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->Ya s(strlit "width")width ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yi guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->exists address,ret=ValWord address/\w2n p<=w2n address/\w2n address+w2n width<=hi.
Proof.
intros M A I Width(P&N)Fit High Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One YflP]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One YflP))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(Yg4 _ _ _ R)as(a& ->);destruct(Yg4 _ _ _ S)as(b& ->).
pose proof(Yme _ _ _ _(YuA s _ _ _ _ 16 A I)R)as W;change(memory s(Yng arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(Yme _ _ _ _(YflQ s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAo p n val hi(YaAn p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YMm _ _ _ _ _ _ _ Body)as(_&Next);destruct(YMm _ _ _ _ _ _ _ Next)as(G&Done).
lazymatch type of Done with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Wi:Ya en(strlit "width")width)by(apply Yat;[discriminate|exact Width]).
pose proof(Yt3 _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as<-.
cbn[eval]in G;rewrite It,Wi in G;cbn[ValWord word_cmp]in G;destruct(decide(size=width))as[->|Ne];[exists addr;auto|].
change(Some(ValWord(if negb(bool_decide(size=width))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=width))eqn:Z in G;[apply bool_decide_spec in Z;contradiction|discriminate G].
Qed.
Lemma YflS {F}(s t:state 64 F)arr count lo hi j(tab:word 64)ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "width")(n2w 20) ->YsT s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(Yi guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\lo<=w2n key/\w2n key+27<=w2n tab.
Proof.
intros M A I W Rows J End Run;destruct(Rows j J)as(p&n&Row&L&_&Room).
destruct(YflR s t arr _ p n(n2w 20)hi ret M A I W Row Room ltac:(pose proof(w2n_lt tab);lia)Run)as(k& -> &Low&Fit).
change(w2n(n2w 20:word 64))with 20 in Fit;exists k;repeat split;lia.
Qed.
End QbIg.
Module QbIh.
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
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY Qbc QaN QdP Qds Qam QcV.
Import panProps.
Import Ast.
Import Qa0a Q5N QwB QQ QdU QcJ QaY QbIg.
Lemma YflT {F}(s t:state 64 F)arr idx p n hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yi guestFn_tx_to_item,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\(key=n2w 0 \/w2n p<=w2n key/\w2n key+20<=hi).
Proof.
intros M A I(P&N)Fit High Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One YflP]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One YflP))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(Yg4 _ _ _ R)as(a& ->);destruct(Yg4 _ _ _ S)as(b& ->).
pose proof(Yme _ _ _ _(YuA s _ _ _ _ 16 A I)R)as W;change(memory s(Yng arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(Yme _ _ _ _(YflQ s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAo p n val hi(YaAn p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YMm _ _ _ _ _ _ _ Body)as(_&Next).
lazymatch type of Next with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Next.
assert(Test:eval en(Cmp Equal(RField 2(Var Local(strlit "it")))(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(size=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite It;reflexivity. }
cbn[evaluate_body]in Next;rewrite Test in Next.
destruct(bool_decide(size=n2w 0))eqn:Zero in Next;cbn[ValWord negb]in Next.
- rewrite(evaluate_eqn(panLang.Return _))in Next;cbn[evaluate_body eval]in Next;destruct(_<=?_)in Next;[injection Next as<- _|discriminate];exists(n2w 0);auto.
- rewrite(evaluate_eqn panLang.Skip)in Next;cbn[evaluate_body]in Next.
destruct(YMm _ _ _ _ _ _ _ Next)as(G&Done).
pose proof(Yt3 _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as<-.
cbn[eval]in G;rewrite It in G;cbn[ValWord word_cmp]in G.
change(Some(ValWord(if negb(bool_decide(size=n2w 20))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=n2w 20))eqn:W in G;[apply bool_decide_spec in W;subst size|discriminate].
exists addr;split;[reflexivity|right;change(w2n(n2w 20:word 64))with 20 in*;lia].
Qed.
Theorem YflU {F}(s t:state 64 F)arr count lo hi j(tab:word 64)ret p:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->YsT s arr count lo hi ->j<count ->hi+7<=w2n tab ->
(p=Yi guestFn_tx_to_item \/(p=Yi guestFn_tx_fixed_bytes/\Ya s(strlit "width")(n2w 20))) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M A I Rows J End[->|(-> &Width)]Run.
- destruct(Rows j J)as(ptr&n&Row&Low&_&Room).
destruct(YflT s t arr _ ptr n hi ret M A I Row Room ltac:(pose proof(w2n_lt tab);lia)Run)as(key& -> & [Null|(L&Bound)]).
+exists key;auto.
+exists key;split;[reflexivity|right;lia].
- destruct(YflS s t arr count lo hi j tab ret M A I Width Rows J End Run)as(key& -> &L&Bound);exists key;auto.
Qed.
End QbIh.
Module QbIi.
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
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu.
Definition YflV:=Yi guestFn_check_transaction.
Definition YflW(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "price" /\f=strlit "check_transaction")|_=>false end.
Example admission_after_record:forallb(cut_entry Yh2 YflW Yvc)(functions guestAst)=true/\
Yfc Yh2 YflW Yvc QG.entry_call=true/\
Yfc Yh2 YflW Yvc YfS=false/\
forallb(YaG YflW QcG.writer_family)(functions guestAst)=true/\
excludes_site YflW QcG.writer_family YtE=true/\
forallb(YaG YflW YOx)(functions guestAst)=true/\excludes_site YflW YOx Yp7=true/\
YflW Yas=false/\YflW(Seq Yp7 Ysj)=false/\YflW YfS=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbIi.
Module QbIj.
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
Import QtE QFx Qcw Qai Qae ProtectedGlobal.
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu QbIi QuX QxK Qfw Qvg QCl QdR Qc1 QayJ QZ QDJ QgP Quf QagV QaT Qcl Qbb Qaf QAA QzG Qb0y Qbz Qb1A.
Definition price_callees f:=existsb(fun k=>bool_decide(f=strlit k))["_rlp_validate_items_body";"acct_empty";"acct_new";"alloc";"calculate_blob_gas_price";"calculate_total_blob_gas";"check_transaction";"decode_account_from_leaf";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fee_mul";"get_account";"get_account_optional";"get_code";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"is_valid_delegation";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"min";"mpt_fail";"mul64x64";"nlz32";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"taylor_exponential";"trap_with";"trie_lookup";"trie_walk";"u256_add";"u256_add_carry";"u256_div";"u256_divmod";"u256_fits_word";"u256_from_word";"u256_is_zero";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_digits";"udivmod";"ws_account_leaf";"ws_get_account_optional";"ws_get_code"].
End QbIj.
Module QbIk.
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
Import Qaa Qab QQ Qdg QSY Q7D Qah.
Definition validated_tail:=match YehV with Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QbIk.
Module QbIl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbt QbX QaP Qax QjO QqF Qaf QdR Qjw Qfw QwY.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qiw Qcl Qgg Qc6 Qao QU Qvg QlI Qdn QgO QxK Qae Qad QQ Qab QZ QbIi QbIj QvC.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Definition YflX f:=f=Ysw \/f=block_reads \/f=transaction_code.
End QbIl.
Module QbIm.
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
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg.
Definition YflY:=match YsR with Seq _ q=>q|_=>Skip end.
Definition YflZ:=match YflY with DecCall _ _ _ _ q=>q|_=>Skip end.
Import Qak QaN Qbz.
End QbIm.
Module QbIn.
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
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu QbIi QuX QxK Qvg QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb Qaf QAA QzG Qb0y Qbz Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QZ QbIj QbIk QvC Qc6 Qgg Qiw Qa4 Qfw Qae QbIl Qbp Qdg.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Definition Yfla {F}(en:state 64 F)bo off:=forall u field holder tab key t rv,reached YflV en setter u ->YflX field ->YDU u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return rv),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End QbIn.
Module QbIo.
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
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu QbIi QuX QxK Qvg QdR Qc1 QayJ QDJ QgP Quf QagV QaT Qcl Qbb Qaf QAA QzG Qb0y Qbz Qb1A QED QDr Qzk QfH QeA QaP QahH QayM QCl Qya QDw QEf Qagg QagU QfZ Qvr Qau QbG Qvu QyF QDq Qcw QZ QbIj QbIk QvC Qgg Qiw Qa4 Qfw Qae Qbp Qdg QbIm Qrx Qc6 QbIl QbIn QqZ.
Local Abbreviation lookup:= (Yi guestFn_get_account).
Local Abbreviation setter:= (Yi guestFn_htab_set).
Definition Yflb:=match YflZ with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition lookup_table_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t v,reached lookup en setter u ->YflX field ->YDU u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End QbIo.
Module QbIp.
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
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg Q0N Q6p QaGF QZw QZ Qb1r QaC Qb2k Qkg QuT QbI Qbc Qcf Q7O QaGC QbG Qvu Qb23 Qb0l QbIj QbIo Qc5 Qcd Qab.
Lemma Yflc {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->exists body ls rt v z last,QJ.entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let ready:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args tail)s tail ready/\evaluate(tail,ready)=(None,last) /\t=YcQ s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate];destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Ent:QJ.entry_call s f args b ls rt)by(exists vs;auto).
do 6 eexists;split;[exact Ent|split;[exact R|split;[eapply continuation_run;eassumption|split;[exact E|reflexivity]]]].
Qed.
End QbIp.
Module QbIq.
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
Import QEH Qbv Qcz QdI Qag Qbi Q6l Qam Qgo Qmd QcG Qc4 Qdx Qeu Qbp Qdg Q0N Q6p QaGF QZw QZ Qb1r QaC Qb2k Qkg QuT QbI Qbc Qcf Q7O QaGC QbG Qvu Qb23 QbIj QbIo Qc5 Qcd Qab QbIp Qb0l Qb0k Qaab Qb0j Qzz Qd9 Q84 QaO Qbz.
Lemma Yfld {F} g x y(s t:state 64 F):evaluate(If g x y,s)=(None,t) ->
(child_run(If g x y)s x s/\evaluate(x,s)=(None,t)) \/ (child_run(If g x y)s y s/\evaluate(y,s)=(None,t)).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| | ]|]eqn:E;try discriminate.
pose proof(branch_run g x y s w E)as Edge;destruct(negb _)in Edge|-*;auto.
Qed.
End QbIq.
Module QbIr.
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
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY Qbc QaN QdP Qds Qam QcV.
Import panProps.
Import Ast.
Import Qa0a Q5N QwB QQ QdU QcJ QaY QbIg QbIh QXr Qa7f Qbp Qcf QbIq Qc5 QaB Qa4 Qbf.
Definition Yfle(fixed:bool):prog 64:=if fixed then YNk(strlit "tx_fixed_bytes")[loc "arr";loc "k";panLang.Const(n2w 20)]else YNk(strlit "tx_to_item")[loc "arr";loc "k"].
Definition Yflf:=panLang.Store(increment(strlit "tx")(n2w 152))(loc "w"):prog 64.
Definition Y2c(p:prog 64):=match p with Seq(If _(panLang.Call _ f _) (panLang.Call _ g _))_=>bool_decide(f=strlit "tx_fixed_bytes") &&bool_decide(g=strlit "tx_to_item")|_=>false end.
Definition recipient_guard:=match prefix_target Y2c[]YyW with Some(Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0)end.
Definition Y7d:=If recipient_guard(Yfle true)(Yfle false).
Definition Yflg:=match prefix_target Y2c[]YyW with Some(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Local Opaque evaluate Yh guestAst Yflg.
Lemma Yflh:FLOOKUP Yh(strlit "tx_to_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yi guestFn_tx_to_item,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yfli {F}(s t:state 64 F) (fixed:bool)tx arr j count lo hi(tab:word 64):mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "arr")arr ->Ya s(strlit "k")(n2w j) ->YsT s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(Yfle fixed,s)=(None,t) ->Ya t(strlit "tx")tx/\exists key,Ya t(strlit "w")key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M Tx A K Rows J End;destruct fixed;intro Run;destruct(YbEd _ _ _ _ Run)as(vs&pc&ls&sh&val&z&Args&L&Body& ->);cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as<-.
all:split;[apply Yat;[discriminate|exact Tx]|].
- unfold lookup_code in L;rewrite(proj1 M),Yacv in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YflU en z arr count lo hi j tab val _ M ltac:(reflexivity)ltac:(reflexivity)Rows J End(or_intror(conj eq_refl eq_refl))Body)as(key& -> &Range).
exists key;exact(conj(YaS _ _ _)Range).
- unfold lookup_code in L.
rewrite(proj1 M),Yflh in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YflU en z arr count lo hi j tab val _ M ltac:(reflexivity)ltac:(reflexivity)Rows J End(or_introl eq_refl)Body)as(key& -> &Range).
exists key;exact(conj(YaS _ _ _)Range).
Qed.
End QbIr.
Module QbIs.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB.
Import Qa7f Qa7g Qa7i Q7X Qa7j QaP Q6m QaXL QmS Qagz QaXO QaO Qah0.
Lemma Yflj {F} (s t:state 64 F)tx hp fp sp:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbC9,s)=(None,t) ->forall a,w2n a+8<=w2n tx+208 ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbB3,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBr(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame&p&n&ws& -> &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCD _ _ _ _ _ Tb Pair Body)as(_&_&_&Clean).
change(memory last a=memory s a);rewrite(Clean a);try(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame(YiE a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Theorem Yflk {F}(s t:state 64 F)tx hp fp sp a:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(YDz,s)=(None,t) ->exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold YDz in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QrU.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBP _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YQ _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCE bound last _ _ _ _ Mb Pm O Tb Fit Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(Yflj bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_&H&H' &_);lia.
Qed.
Lemma Yfll {F}(s t:state 64 F)auth tx a hp fp sp:mapped s ->Ya s(strlit "tx")tx ->YaK s hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate((if auth:bool then YVX else YOu),s)=(None,t) ->exists next,YaK t next fp sp/\Ybz next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,208<=i<400 ->a<>(tx+n2w i)%w)by(intros i R Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia).
destruct auth.
- destruct(YdYB s t(strlit "t")(n2w 4)YbBi Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YbCW s t a tx M Tx Tag(Away 272 ltac:(lia))(Away 280 ltac:(lia))Run hp fp sp P O ltac:(lia)).
- destruct(YdYB s t(strlit "t")(n2w 3)(match YOu with If _ body _=>body|_=>Skip end)Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YcrQ s t a tx M Tx Tag ltac:(intros;apply Away;lia)Run hp fp sp P O ltac:(lia)).
Qed.
Theorem Yflm {F}(s t:state 64 F)tx hp fp sp a rv:mapped s ->Ya s(strlit "tx")tx ->YaK s hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(Seq YDz after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(YaD YDz after_access s t rv eq_refl Run)as(u&Acc&Rest).
destruct(Yflk s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1&P1&O1&G1&E1).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YDz eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(YQ _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(YaD YOu(Seq YVX YbBl)u t rv eq_refl Rest)as(v&Blob&R2).
destruct(Yfll u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia)Low Blob)as(h2&P2&O2&G2&E2).
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YOu eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(YQ _ u v _ Blob Mu)as Mv.
destruct(YaD YVX YbBl v t rv eq_refl R2)as(z&Auth&Sign).
destruct(Yfll v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia)Low Auth)as(h3&P3&O3&G3&E3).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybi(strlit "tx")YVX eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(YbC5 z t tx rv a ltac:(intros d R Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv))Tz Sign)as(_&E4).
now rewrite E4,E3,E2,E1.
Qed.
End QbIs.
Module QbIt.
Import QbX Qab.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QdJ Qa1C Qik Qcf QQJ Qa5n Qdd Qfv QaO.
Import alignment.
Import QaXR QbIr QbIs Qah0 Qe8 QaX Qbw Qkg Qb3E QiF Qoj Qa7i.
Section Region.
Variable floor:N.
Hypothesis bound:floor<=400.
Definition Yfln {F}(se:senv)(p:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s tx_key tx ->sok se s ->w2n tx+400<=w2n hp ->evaluate(p,s)=(None,t) ->YaK t hp fp sp/\
forall a,w2n tx+floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Local Lemma prefix_read se {F} p:YlJ no_reads p=true ->@Yfln F se p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(Yf7 _(@Yhb F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaK;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store se {F} off e n:vsize se e=Some n ->off+8*n<=floor ->@Yfln F se(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Size Room s t tx hp fp sp M P O T So Lim E;split;[unfold YaK;rewrite(proj2(Ybl _ _ _ _ E));exact P|].
intros a After Before;change(evaluate(Store(increment tx_key(n2w off))e,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybe _ _ _ _ T)in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];cbn[ValWord]in E.
destruct(mem_stores(tx+n2w off)%w(flatten v)(memaddrs s)(memory s))as[m|]eqn:Write;[injection E as<-|discriminate].
eapply YCn;[apply YbC1|exact Write].
intros d D Eq;apply(f_equal w2n)in Eq;rewrite(Ydj9 se s e v n So V Size)in D;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma Yflo se {F} off key i:sget se key=Some(Comb[One;One]) ->
(i=0 \/i=1) ->off+8<=floor ->
@Yfln F se(Store(increment tx_key(n2w off))(RField i(Var Local key))).
Proof.
intros Name I Off s t tx hp fp sp M P O T S Room E.
destruct(S _ _ Name)as(val&V&Sh);destruct(QbB.YHR val Sh)as(x&y& ->).
assert(Read:exists w,eval s(RField i(Var Local key))=Some(ValWord w)).
{ destruct I as[->| ->];cbn[eval];rewrite V;[exists x|exists y];reflexivity. }
destruct Read as(w&W);destruct(YbK s t _ _ _ _(Ybe _ _ _ _ T)W E)as(_&_&Keep).
split;[unfold YaK;rewrite(proj2(Ybl _ _ _ _ E));exact P|].
intros cell Lo Hi;apply Keep;intro Eq;subst cell;rewrite Yq in Lo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_seq se {F} p q:QaO.framed tx_key p=true ->
@Yfln F se p ->@Yfln F se q ->@Yfln F se(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya3 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybi _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YQ _ _ _ _ Part M)Pu O Tu(sok_SP se s u A(YFc(p,s)None u Part(or_introl eq_refl)))Room End)as(Pt&Ct).
split;[exact Pt|intros a Low High;rewrite(Ct a Low High);apply Cu;assumption].
Qed.
Local Lemma prefix_decl se {F} key sh e p:key<>tx_key ->@Yfln F((key,sh)::se)p ->@Yfln F se(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;pose proof E as Raw;destruct(YdV _ _ _ _ _ _ E)as(v&u&V&Run& ->).
assert(Sh:shape_of v=sh)by(rewrite evaluate_eqn in Raw;cbn[evaluate_body]in Raw;rewrite V in Raw;destruct(bool_decide _)eqn:B in Raw;[apply bool_decide_spec in B;congruence|discriminate]).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact(YEG _ _ _ _ _ A Sh)|exact Room|exact Run].
Qed.
Local Lemma prefix_if se {F} e p q:@Yfln F se p ->@Yfln F se q ->@Yfln F se(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call se {F} key f args:@frame_call F f ->
@Yfln F se(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QrU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a Low High;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Lemma prefix_bind se {F} key shape f args q:key<>tx_key ->@frame_call F f ->
@Yfln F((key,shape)::se)q ->@Yfln F se(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T S Room E.
destruct(YepM _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Sh&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QrU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(z:=set_var key val(set_locals(locals s)mid))in*.
assert(Tz:Ya z tx_key tx)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Sz:sok((key,shape)::se)z)by(unfold z;apply YEG;[exact S|exact Sh]).
destruct(IH z last tx hp fp sp Mm Q O Tz Sz Room Body)as(Pt&Keep).
split;[exact Pt|intros a Lo Hi;change(memory last a=memory s a);rewrite(Keep a Lo Hi);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
End Region.
Definition Yflp {F}:=@Yfln 400 F.
Theorem Yflq {F}:@Yflp F[] (before_mark Y2c YJo).
Proof.
unfold Yflp;cbv[YJo YbD1 YPl YbCz YbD0 prefix_target Yfd Y2c YyW Yi guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;discriminate]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;first[match goal with|-(_<=_)%N=>lia end|exact(@Ycrc F)|exact(@Ycrb F)]].
Qed.
Theorem Yflr {F}:@Yfln 208 F[] (before_mark YbCB YJo).
Proof.
cbv[YJo YbD1 YPl YbCz YbD0 prefix_target Yfd YbCB YyW Yi guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|apply Yflo;[lia|reflexivity|solve[left;reflexivity|right;reflexivity]|lia]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|first[exact(@Ycrc F)|exact(@Ycrb F)|exact(@YbBQ F)|exact(@Ycrd F)]]|apply prefix_bind;[lia|discriminate|exact(@Ycre F)|]].
Qed.
Definition Yfls:=match YPl with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Theorem Yflt {F}:@Yfln 208 F[] (before_mark(Yfd "lst")Yfls).
Proof.
cbv[Yfls YPl YbCz YbD0 prefix_target Yfd YyW Yi guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;first[match goal with|-(_<=_)%N=>lia end|exact(@YaHV F)]].
Qed.
Import QwB.
Theorem Yflu {F}(s t:state 64 F)tx arr n hp fp sp lo hi:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s tx_key tx ->w2n tx+400<=w2n arr ->w2n arr+n*16<=w2n hp ->YsT s arr n lo hi ->caller_path Y2c(Seq Y7d(Seq Yflf Yflg))t YJo s ->YsT t arr n lo hi.
Proof.
intros M P O Tx Base End Rows Path;destruct(YfJ _ _ _ _ _ Path)as(z&Run&Same).
destruct(Yflq s z tx hp fp sp M P O Tx ltac:(intros x sh Bad;discriminate)ltac:(lia)Run)as(_&Keep).
assert(Word:forall j k,j<n ->k=0 \/k=8 ->memory t(arr+n2w(j*16+k))%w=memory s(arr+n2w(j*16+k))%w).
{ intros j k J K;rewrite<-(f_equal(fun d=>fst d(arr+n2w(j*16+k))%w)Same:memory z(arr+n2w(j*16+k))%w=memory t(arr+n2w(j*16+k))%w).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
intros j J;destruct(Rows j J)as(p&l& (Pointer&Size) &Bounds);exists p,l;split;[|exact Bounds].
unfold descriptor;rewrite(proj2(YzD arr j 8)),(proj1(YzD arr j 8)).
rewrite(Word j 8 J(or_intror eq_refl));replace(j*16)with(j*16+0)by lia;rewrite(Word j 0 J(or_introl eq_refl)),N.add_0_r.
rewrite<-(proj1(YzD arr j 8)),<-(proj2(YzD arr j 8));auto.
Qed.
End QbIt.
Module QbIu.
Import Qab.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QdJ Qa1C Qik Qcf QQJ Qa5n Qdd Qfv QaO.
Import alignment.
Import QaXR QbIr QbIs Qah0 Qe8 QaX Qbw Qkg.
Definition Yflv(lo:N) {F} (pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->YaK t hp fp sp/\
forall a,w2n a+8<=w2n tx+lo ->memory t a=memory s a.
Local Lemma prefix_read(lo:N) {F} p:YlJ no_reads p=true ->@Yflv lo F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(Yf7 _(@Yhb F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaK;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store(lo:N) {F} off e:lo<=off<400 ->
@Yflv lo F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold YaK;rewrite(proj2(Ybl _ _ _ _ E));exact P|].
intros a Low;eapply(Yr6 s t _ _(tx+n2w off)%w(w2n tx+lo)M(Ybe _ _ _ _ T));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Local Lemma prefix_seq(lo:N) {F} p q:QaO.framed tx_key p=true ->
@Yflv lo F p ->@Yflv lo F q ->@Yflv lo F(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya3 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybi _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YQ _ _ _ _ Part M)Pu O Tu A Room End)as(Pt&Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Local Lemma prefix_decl(lo:N) {F} key sh e p:key<>tx_key ->@Yflv lo F p ->@Yflv lo F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(YdV _ _ _ _ _ _ E)as(v&u&_&Run& ->).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact A|exact Room|exact Run].
Qed.
Local Lemma prefix_if(lo:N) {F} e p q:@Yflv lo F p ->@Yflv lo F q ->@Yflv lo F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call(lo:N) {F} key f args:lo<=400 ->@frame_call F f ->
@Yflv lo F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Small Pure s t tx hp fp sp M P O T A Room E;destruct(Yrh _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QrU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a Low;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Lemma prefix_bind(lo:N) {F} key shape f args q:lo<=400 ->key<>tx_key ->@frame_call F f ->@Yflv lo F q ->
@Yflv lo F(DecCall key shape f args q).
Proof.
intros Small Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QrU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body)as(Pt&Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Example recipient_to_access:prefix_target YbCB[strlit "tx"]Yflg=Some(Seq YDz after_access).
Proof. reflexivity. Qed.
Theorem Yflw {F}:@Yflv 160 F(before_mark YbCB Yflg).
Proof.
cbv[Yflg Y2c prefix_target YyW Yi guestFn_decode_transaction_rlp body before_mark YbCB].
repeat first[apply prefix_read;reflexivity|apply prefix_store;split;vm_compute;discriminate||reflexivity|apply prefix_seq;[reflexivity| |]|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|exact(@Ycrb F)]|apply prefix_bind;[lia|discriminate|exact(@Ycre F)|]].
Qed.
Theorem Yflx {F}(s t:state 64 F)tx hp fp sp ret:mapped s ->Ya s(strlit "tx")tx ->aligned 3 tx ->YaK s hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->evaluate(Yflg,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tx+160 ->memory t cell=memory s cell.
Proof.
intros M Tx Al P O Fit Run.
destruct(YgK _ _ _ _ recipient_to_access _ _ _ _ _(reached_root _ s)Run)as(u&fin&Path&Site&Names&Rest).
destruct(YrC _ _ _ _ _ Path _ _ Rest)as(exit&Exit&Same).
rewrite Run in Exit;injection Exit as<-.
destruct(YfJ _ _ _ _ _ Path)as(z&Prefix&End).
destruct(Yflw s z tx hp fp sp M P O Tx Al Fit Prefix)as(Pz&Keep).
assert(Gu:globals z=globals u)by exact(f_equal snd End).
assert(Pu:YaK u hp fp sp)by(unfold YaK;rewrite<-Gu;exact Pz).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Names by(left;reflexivity);exact Tx).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
intros cell Low;pose proof(Yflm u fin tx hp fp sp cell ret Mu Tu Pu O Fit ltac:(lia)Rest)as Tail.
rewrite(f_equal(fun d=>fst d cell)Same:memory t cell=memory fin cell),Tail,<-(f_equal(fun d=>fst d cell)End:memory z cell=memory u cell);exact(Keep cell Low).
Qed.
End QbIu.
Module QbIv.
Import Qau.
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
Import Q3V QZ Qv2 Qa5 QaL Qaw QxA Q4K QaC Qa0 QbJ QeY Qbc QaN QdP Qds Qam QcV.
Import panProps.
Import Ast.
Import Qa0a Q5N QwB QQ QdU QcJ QaY QbIg QbIh QXr Qa7f Qbp Qcf QbIq Qc5 QaB Qa4 Qbf QbIr QbIu QaXR QmS Qab Qe8 QdJ Qbr QaP Qa3K.
Import alignment.
Local Opaque evaluate Yh guestAst Yflg.
Local Lemma Yfly {F}:@YcrW F Y7d.
Proof. unfold Y7d;apply region_if;unfold Yfle,YNk;apply YcrY;[apply YbBQ|apply Ycrd]. Qed.
Local Example returns_tx:YbQC(strlit "tx")Yflg=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yflz {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):mapped b ->evaluate(Seq Y7d(Seq Yflf Yflg),b)=(Some(panSem.Return ret),fin) ->Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->YsT b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->YaK b hp fp sp ->Ybz hp fp sp ->w2n tx+400<=w2n hp ->exists key,ret=ValWord tx/\Yj fin tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaD Y7d _ b fin ret eq_refl Exec)as(c&Read&Rest).
destruct(YaD Yflf _ c fin ret eq_refl Rest)as(after&Put&Tail).
destruct(Yfly b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc&_).
assert(Q:Ya c(strlit "tx")tx/\exists key,Ya c(strlit "w")key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab)).
{ destruct(Yfld _ _ _ _ _ Read)as[(_&E)|(_&E)];[exact(Yfli b c true tx arr j count lo hi tab Mb Tx A K Rows J End E)|exact(Yfli b c false tx arr j count lo hi tab Mb Tx A K Rows J End E)]. }
destruct Q as(T&key&W&Bounds).
destruct(YbK c after _(loc "w")_ key(Ybe c _ tx(n2w 152)T)W Put)as(_&Cell&_).
destruct(Ybl _ _ _ _ Put)as(L&G).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite L;exact T).
assert(Pa:YaK after hp fp sp)by(unfold YaK;rewrite G;exact Pc).
exists key;split;[eapply(YbQD _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yj;exact(eq_trans(Yflx after fin tx hp fp sp ret(YQ _ _ _ _ Put(YQ _ _ _ _ Read Mb))Ta Al Pa O Fit Tail(tx+n2w 152)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))Cell).
Qed.
End QbIv.
Module QbIw.
Import Qbc Qdg.
Import alignment.
Import QuT Qbw QaX.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbIr QbIv QbIh QwB QbJ QaO QbIq QZ.
Definition Yfm0 {F}(s:state 64 F)key(bounds:option(N*N)):=match bounds with|None=>True|Some(lo,hi)=>exists w,Ya s key w/\lo<=w2n w<=hi end.
Definition Yfm1 key pre(p:prog 64)post:=forall F(s t:state 64 F),Yfm0 s key pre ->evaluate(p,s)=(None,t) ->Yfm0 t key post.
Definition Yfm2(x y:option(N*N)):=match x,y with|Some(l,h),Some(l',h')=>Some(N.min l l',N.max h h')|_,_=>None end.
Lemma Yfm3 {F}(s:state 64 F)key x y:Yfm0 s key x \/Yfm0 s key y ->Yfm0 s key(Yfm2 x y).
Proof. destruct x as[[l h]|],y as[[m n]|];cbn;auto;intros[(w&K&B)|(w&K&B)];exists w;split;[exact K|lia|exact K|lia]. Qed.
Lemma Yfm4 key pre p:QaO.framed key p=true ->Yfm1 key pre p pre.
Proof. intros Check F s t B Run;destruct pre as[[lo hi]|];[|exact Logic.I].
destruct B as(w&K&H);exists w;split;[unfold Ya;rewrite(QaO.Ybi _ _ Check _ _ _ Run Logic.I);exact K|exact H]. Qed.
Lemma Yfm5 key pre n:Yfm1 key pre(Assign Local key(Const(n2w n))) (Some(w2n(n2w n:word 64),w2n(n2w n:word 64))).
Proof. intros F s t _ Run;destruct(YcY _ _ _ _ Run)as(v& [= <-] & ->);exists(n2w n);split;[apply YaS|lia]. Qed.
Lemma Yfm6 key lo hi n:hi+n<dimword 64 ->Yfm1 key(Some(lo,hi)) (Assign Local key(increment key(n2w n)))(Some(lo+n,hi+n)).
Proof. intros Fit F s t(w&K&B)Run;destruct(YcY _ _ _ _ Run)as(v&E& ->);rewrite(Ybe _ _ _ _ K)in E;injection E as<-.
exists(w+n2w n)%w;split;[apply YaS|rewrite Yq by lia;lia]. Qed.
Lemma Yfm7 key lo mid hi p q:Yfm1 key lo p mid ->Yfm1 key mid q hi ->Yfm1 key lo(Seq p q)hi.
Proof. intros L R F s t H Run;destruct(Ya3 _ _ _ _ Run)as(u&X&Y);exact(R F u t(L F s u H X)Y). Qed.
Lemma Yfm8 key lo a b g p q:Yfm1 key lo p a ->Yfm1 key lo q b ->Yfm1 key lo(If g p q)(Yfm2 a b).
Proof. intros L R F s t H Run;apply Yfm3;destruct(Yfld _ _ _ _ _ Run)as[(_&E)|(_&E)];[left;exact(L F s t H E)|right;exact(R F s t H E)]. Qed.
Definition Yfm9 key pre mark p target post:=forall F(s t:state 64 F),Yfm0 s key pre ->caller_path mark target t p s ->Yfm0 t key post.
Lemma YfmA key b mark p:mark p=true ->Yfm9 key b mark p p b.
Proof. intros Mark F s t B P;inversion P;subst;congruence. Qed.
Lemma YfmB key pre mid post mark target p q:mark(Seq p q)=false ->Yfm1 key pre p mid ->Yfm9 key mid mark q target post ->Yfm9 key pre mark(Seq p q)target post.
Proof. intros No L R F s t B P;inversion P;subst;try congruence;eapply R;[eapply L;eassumption|eassumption]. Qed.
Lemma YfmC key pre post mark target name sh e q:mark(Dec name sh e q)=false ->key<>name ->Yfm9 key pre mark q target post ->Yfm9 key pre mark(Dec name sh e q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w&K&B);exists w;split;[apply Yat;[congruence|exact K]|exact B]. Qed.
Lemma YfmD key pre post mark target n sh q:mark(Dec key sh(Const(n2w n))q)=false ->Yfm9 key(Some(w2n(n2w n:word 64),w2n(n2w n:word 64)))mark q target post ->Yfm9 key pre mark(Dec key sh(Const(n2w n))q)target post.
Proof. intros No IH F s t B P;inversion P;subst;try congruence;match goal with H:eval _(Const _) =Some _|-_=>injection H as<- end;eapply IH;[|eassumption].
exists(n2w n);split;[apply YaS|lia]. Qed.
Lemma YfmE key pre post mark target name sh f args q:mark(DecCall name sh f args q)=false ->key<>name ->Yfm9 key pre mark q target post ->Yfm9 key pre mark(DecCall name sh f args q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w&K&B);exists w;split;[apply Yat;[congruence|exact K]|exact B]. Qed.
Local Ltac solve_interval_step:=first[apply Yfm4;reflexivity|apply Yfm5|apply Yfm6;vm_compute;reflexivity|eapply Yfm7;[solve_interval_step|solve_interval_step]|eapply Yfm8;[solve_interval_step|solve_interval_step]].
Local Ltac solve_interval_path:=first[apply YfmA;reflexivity|eapply YfmB;[reflexivity|solve_interval_step|solve_interval_path]|eapply YfmC;[reflexivity|discriminate|solve_interval_path]|eapply YfmD;[reflexivity|solve_interval_path]|eapply YfmE;[reflexivity|discriminate|solve_interval_path]].
Theorem YfmF:exists b,Yfm9(strlit "k")None Y2c YJo(Seq Y7d(Seq Yflf Yflg))b/\ b=Some(3,5).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
Theorem YfmG:exists b,Yfm9(strlit "nfields")None(Yfd "lst")YPl YbD1 b/\ b=Some(9,14).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
End QbIw.
Module QbIx.
Import Qfv QZ QaWI QbIt QbIw Qbc Qdg.
Import alignment.
Import QuT Qbw QaX.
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
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbIr QbIv QbIh QwB Qa0b QbIq QbJ Qa0.
Definition YfmH:=match prefix_target(YaeN "nfields")[]YPl with Some q=>q|None=>Skip end.
Definition field_choice:=match YfmH with Dec _ _ _(Seq c _)=>c|_=>Skip end.
Definition YfmI {F}(s:state 64 F)lo hi:=exists flag addr size tail,FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord tail]) /\
lo<=w2n addr/\w2n addr+w2n size=hi.
Definition YfmJ es:=Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")es:prog 64.
Lemma YfmK {F}(s t:state 64 F)p len es:mapped s ->w2n p+w2n len<dimword 64 ->extra.OPT_MMAP(eval s)es=Some[ValWord p;ValWord len] ->evaluate(YfmJ es,s)=(None,t) ->YfmI t(w2n p)(w2n p+w2n len).
Proof.
intros M End Args Run;destruct(Yrh _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&A&Look&Body& ->).
rewrite Args in A;injection A as<-;rewrite(proj1 M)in Look.
destruct(YaAt _ _ _(YaAs p len pc ls sh(dec_clock s)mid v M Look Body)End)as(f&a&n& -> &Lo&Hi).
exists f,a,n,len;split;[cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Theorem YfmL {F}(s t:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->0<w2n len ->w2n p+w2n len<dimword 64 ->evaluate(field_choice,s)=(None,t) ->YfmI t(w2n p)(w2n p+w2n len).
Proof.
intros M P Len Positive End Run;destruct(Yfld _ _ _ _ _ Run)as[(_&Typed)|(_&Untyped)].
- destruct(Ya3 _ _ _ _ Typed)as(u&Read&Rest).
assert(Add:w2n(p+n2w 1)%w=w2n p+1)by(apply Yq;lia).
assert(Sub:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
set(es:=[increment(strlit "p")(n2w 1);Op asm.Sub[Var Local(strlit "len");Const(n2w 1)]]:list(exp 64)).
assert(Args:extra.OPT_MMAP(eval s)es=Some[ValWord(p+n2w 1)%w;ValWord(len-n2w 1)%w]).
{ unfold es;cbn[extra.OPT_MMAP];rewrite(Ybe _ _ _ _ P);cbn[eval extra.OPT_MMAP];rewrite Len;reflexivity. }
destruct(YfmK s u _ _ es M ltac:(rewrite Add,Sub;lia)Args Read)as(f&a&n&z&Top&Low&High).
lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(QaO.Ybi(strlit "top")q eq_refl _ _ _ Rest Logic.I)as Frame end.
exists f,a,n,z;split;[rewrite Frame;exact Top|rewrite Add in Low,High;rewrite Sub in High;lia].
- destruct(Yfld _ _ _ _ _ Untyped)as[(_&Read)|(_&Bad)].
+exact(YfmK s t p len[Var Local(strlit "p");Var Local(strlit "len")]M End ltac:(cbn[extra.OPT_MMAP eval];rewrite P,Len;reflexivity)Read).
+rewrite evaluate_eqn in Bad;cbn[evaluate_body eval]in Bad;repeat match type of Bad with context[match ?x with _=>_ end]=>destruct x in Bad end;discriminate.
Qed.
Local Definition YfmM:=match YfmH with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Lemma YfmN {F} mark tgt(t:state 64 F)p s keys:caller_path mark tgt t p s ->prefix_target mark keys p=Some tgt ->YA3 keys s t.
Proof.
intros Path;induction Path as[Hit|k sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|k sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];intros Check name InName;[reflexivity|..].
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st st v B name InName).
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(_&&_)%bool eqn:B in Check;[|discriminate].
apply andb_true_iff in B as(_&All);rewrite forallb_forall in All;rewrite(IH Check name InName);exact(QaO.Ybi name a(All name InName)_ _ _ Step Logic.I).
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st mid v B name InName).
Qed.
Local Example top_slot_path:prefix_target(Yfd "lst")[strlit "top"]YfmM=Some YbD1.
Proof. reflexivity. Qed.
Definition top_at(pr:prog 64):=forall F(s b:state 64 F)p len,mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->0<w2n len ->w2n p+w2n len<dimword 64 ->caller_path(Yfd "lst")YbD1 b pr s ->YfmI b(w2n p)(w2n p+w2n len).
Local Lemma YfmO:top_at(Seq field_choice YfmM).
Proof.
intros F s b p len M P Len Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(field_choice,s)=(None,?u),Tail:caller_path _ _ _ YfmM ?u|-_=>destruct(YfmL s u p len M P Len Pos End Run)as(f&a&n&tail&Top&Bounds);exists f,a,n,tail;split;[rewrite(YfmN _ _ _ _ _ _ Tail top_slot_path(strlit "top")(or_introl eq_refl));exact Top|exact Bounds]end.
Qed.
Local Lemma YfmP p q:QaO.framed(strlit "p")p=true ->QaO.framed(strlit "len")p=true ->top_at q ->top_at(Seq p q).
Proof.
intros PP LL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(p,s)=(None,?u),Tail:caller_path _ _ _ q ?u|-_=>apply(Next F u b addr len(YQ _ _ _ _ Run M));[unfold Ya;rewrite(QaO.Ybi _ _ PP _ _ _ Run Logic.I);exact P|unfold Ya;rewrite(QaO.Ybi _ _ LL _ _ _ Run Logic.I);exact L|exact Pos|exact End|exact Tail]end.
Qed.
Local Lemma YfmQ k sh e q:k<>strlit "p" ->k<>strlit "len" ->top_at q ->top_at(Dec k sh e q).
Proof.
intros NP NL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Tail:caller_path _ _ _ q(set_var k ?v s)|-_=>exact(Next F(set_var k v s)b addr len M(Yat s k v _ _ NP P)(Yat s k v _ _ NL L)Pos End Tail)end.
Qed.
Theorem YfmR:top_at YPl.
Proof.
cbv[YPl YbCz YbD0 prefix_target Yfd YyW Yi guestFn_decode_transaction_rlp body].
repeat first[exact YfmO|apply YfmP;[reflexivity|reflexivity|]|apply YfmQ;[discriminate|discriminate|]].
Qed.
End QbIx.
Module QbIy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU Qor Qalg Qci QcA Qeq SiteTracker Qd0 QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.
Import QO0 QaN QtI QbIx Qam Qao QpQ.
Definition YfmS(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "authority")|_=>false end.
Definition YfmT(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Definition YfmU(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual(Var Local k)_)_ _) (Seq(If _ _ _)_) =>bool_decide(k=strlit "cid_ok")|_=>false end.
Definition YfmV:=match Ygk with While _(Dec _ _ _(Dec _ _ _ b))=>b|_=>Skip end.
Definition Y0v:=List.hd Skip(List.filter YfmU(subs YfmV)).
Definition YC7:=match Y0v with Seq q _=>q|_=>Skip end.
Definition YfmW:exp 64:=Cmp asm.NotEqual(Var Local(strlit "authority"))(panLang.Const(n2w 0)).
Definition YiA:=match Y0v with Seq _(Seq(If _ b _)_)=>b|_=>Skip end.
Definition YfmX:=match Y0v with Seq _(Seq _ b)=>b|_=>Skip end.
Example selection_shapes:inside_mark YfmS YfmT Ygk=true/\
List.filter YfmS(subs Ygk)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YfmV] /\
first_mark_before_call YfmU(strlit "htab_set")YfmV=Some Y0v/\
prefix_target YfmU[strlit "authority"]YfmV=Some Y0v/\
Y0v=Seq YC7(Seq(If YfmW YiA Skip)YfmX) /\
allcalls(strlit "htab_set")YC7=[] /\allcalls(strlit "htab_set")YfmX=[] /\
keeps_local(strlit "authority")YiA&&nobind(strlit "authority")YiA=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfmY {F} root(head u:state 64 F)q args key:inside_mark YfmS YfmT root=true ->List.filter YfmS(subs root)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YfmV] ->lreach root head q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach root head Y0v before/\
Ya before(strlit "authority")(n2w 0) /\evaluate(YC7,before)=(None,chosen) /\
Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach YiA chosen q u.
Proof.
intros Inside Names Site Here Key;destruct selection_shapes as(_&_&Prefix&Slots&Shape&NoSelect&NoBump&Keep).
assert(Mark:YfmT q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y1H _ _ _ _ _ _ Inside Site Mark)as(node&s&I&Scope&Path).
assert(List.In node(List.filter YfmS(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v& [= <-] &Rest)];[contradiction|].
destruct(Yyn _ _ _ _ _ _ _ _ Prefix Rest Here)as(before&P&Tail).
pose proof(YfmN _ _ _ _ _ _ P Slots(strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
assert(At:lreach root head Y0v before).
{ eapply Yp0;[exact Scope|];eapply Yp0;[eapply lrs;[apply lr0|apply l_dec;reflexivity]|exact(YCJ _ _ _ _ _ P)]. }
rewrite Shape in Tail;destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Left|(chosen&E&Next)]];[contradiction| |].
{ pose proof(YfF _ _ _ _ _ _ Left Here)as Bad;rewrite NoSelect in Bad;contradiction. }
destruct(lreach_seq _ _ _ _ _ Next)as[(-> &_)|[Gate|(s1&_&Wrong)]];[contradiction| |].
2:{ pose proof(YfF _ _ _ _ _ _ Wrong Here)as Bad;rewrite NoBump in Bad;contradiction. }
destruct(YdOR _ _ _ _ _ _ Gate)as[(-> &_)|(w&Test&Body)];[contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Take.
2:{ pose proof(YfF _ _ _ _ _ _ Body Here)as Bad;contradiction. }
assert(Actual:Ya chosen(strlit "authority")key)by(unfold Ya in*;rewrite(YiR _ _ _ _ _ Keep Body)in Key;exact Key).
exists before,chosen;split;[exact At|split;[exact Z|split;[exact E|split;[exact Actual|split;[|exact Body]]]]].
intros ->;cbn[YfmW eval]in Test;rewrite Actual in Test;injection Test as<-;discriminate Take.
Qed.
Theorem YfmZ {F}(head u:state 64 F)q args key:lreach Ygk head q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach Ygk head Y0v before/\
Ya before(strlit "authority")(n2w 0) /\evaluate(YC7,before)=(None,chosen) /\
Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach YiA chosen q u.
Proof.
exact(YfmY Ygk head u q args key(proj1 selection_shapes)(proj1(proj2 selection_shapes))).
Qed.
End QbIy.
Module Q1u.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU Qor Qalg Qci QcA Qeq SiteTracker Qd0 QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.
Import QO0 QaN QtI QbIx Qam Qao QpQ.
Import QbIy QaC Qa0 Qjn QUS Qqo QtW QT QQ Qab QN QZ Qac QbEL Q18 Qb3 Qaq.
Import SourceSemantics Parameters.
Definition Yfma(p:prog 64):=match p with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition Yfmb(p:prog 64):=match p with If _ b _=>b|_=>Skip end.
Definition Yfmc:=Yfmb YC7.
Definition YlT:=Yfmb Yfmc.
Definition Yfmd:=match YlT with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YP6:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "rec")]:prog 64.
Definition Y47:=match Yfmb Yfmd with Seq _ q=>q|_=>Skip end.
Definition Yfme:=match Y47 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ysy:exp 64:=Var Local(strlit "auth").
Example selection_ast:YC7=If(Yfma YC7)Yfmc Skip/\
Yfmc=If(Yfma Yfmc)YlT Skip/\
YlT=DecCall(strlit "rec")One(strlit "recover_authority")[Ysy]Yfmd/\
Yfmd=If(Yfma Yfmd)(Seq YP6 Y47)Skip/\
Y47=DecCall(strlit "ok")One(strlit "validate_authorization_checks")[Ysy;Var Local(strlit "rec")]Yfme/\
Yfme=If(Yfma Yfme)(Assign Local(strlit "authority")(Var Local(strlit "rec")))Skip.
Proof. repeat split;reflexivity. Qed.
Lemma Yfmf {F} g body(s t:state 64 F):evaluate(If g body Skip,s)=(None,t) ->s<>t ->lchild(If g body Skip)s body s/\evaluate(body,s)=(None,t).
Proof.
intros E D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as Eq;contradiction.
Qed.
Import Qco QpD QbL Qcs Qax Qmd QfE Qfl Qc4 QaS Qdx Qi3.
Definition Yfmg(p:prog 64):=YjY[]p&&Yhm p&&excludes_site Yl1 Ymb p.
Example selection_floors:Yfmg Yfmd=true/\Yfmg YiA=true/\
forallb(YaG YfmT writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfmh {F}(s t:state 64 F)key:mapped s ->Ya s(strlit "authority")(n2w 0) ->evaluate(YC7,s)=(None,t) ->Ya t(strlit "authority")key ->key<>n2w 0 ->exists ls z,lreach YC7 s YlT s/\
QJ.entry_call s(strlit "recover_authority")[Ysy]Ykx ls One/\
evaluate(Ykx,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord key)),z) /\
forall low,YaJ low(globals z) ->YaJ low(globals t).
Proof.
intros M Zero Run Chosen Nz.
destruct selection_ast as(A&B&C&D&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
rewrite A in Run;destruct(Yfmf _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(Yfmf _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YC7 s YlT s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YIk _ _ _ _ _ s t Capture)as Tick.
destruct(Yhf _ _ _ _ _ _ _ Capture)as(vs&body&ls&rt&val&z&endst&Args&Look&Recover&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "recover_authority")=Some([(strlit "auth",One)],(Ykx,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as ->_ ->|discriminate].
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof Tail as Save;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Recover)(proj1 M))as CodeZ.
unfold Ya in Chosen;rewrite YelE in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros<-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite D in Tail;destruct(Yfmf _ _ _ _ Tail Diff2)as(_&Sequence).
destruct(YLq _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall k,FLOOKUP(locals check)k=FLOOKUP(locals mid)k).
{ intro k;exact(YeJ k(YP6,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
rewrite E in Checked;destruct(Yhf _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&_&_&_&Accept& ->).
rewrite YelE in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(Yfmf _ _ _ _ Accept Diff3)as(_&Assign).
destruct(Ya3q _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
exists ls,z;split;[exact Path|split;[exists vs;auto|split;[exact Recover|]]].
intros low Init;apply(YVC Yfmd mid _ low None CodeZ eq_refl eq_refl eq_refl Init Save Logic.I).
Qed.
Import QaM QG Qvi Qi3 QfR QdA Qcs Qax QcR QaV Qaa Qad Qae.
Definition Yfmi(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")|_=>false end.
Example recovery_caller_sources:forallb(YaG Yfmi writer_family)(functions guestAst)=true/\
forallb(YaG Yfmi Yjn)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfmj {F}(start head u:state 64 F)q args key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygk head ->lreach Ygk head q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before ls z,lreach Ygk head YlT before/\
QJ.entry_call before(strlit "recover_authority")[Ysy]Ykx ls One/\
evaluate(Ykx,set_locals ls(dec_clock before))=(Some(panSem.Return(ValWord key)),z) /\
clock u<=clock z/\Yo before key/\sourceBase<=w2n key/\aligned 3 key/\
Yo z(Yab key(n2w 24)) /\w2n key+24<=w2n(Yab key(n2w 24))<=w2n Yz/\
(forall a,Ycz key 20 a ->YB key 24 a) /\YaJ(w2n key+24)(globals u).
Proof.
intros M Base Global Site Here Key.
destruct(YfmZ head u q args key Site Here Key)as(before&chosen&Visit&Zero&E&Selected&Nz&Suffix).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Visit)))as Mb.
destruct(Yfmh before chosen key Mb Zero E Selected Nz)as(ls&z&Path&En&Recover&Floor).
assert(Caller:lreach Ygk head YlT before).
{ refine(Yp0 _ _ _ _ _ _ _ Path);rewrite(proj1(proj2(proj2(proj2(proj2 selection_shapes)))))in Visit.
exact(lrs _ _ _ _ _ _ Visit(l_seql _ _ _)). }
pose proof(Yn _ _ _ _ _ _ Global(Yac _ _ _ _ Caller))as At.
assert(HereRec:YN YlT(strlit "recover_authority")[Ysy])by(split;reflexivity).
pose proof(YbN _ _ _ _ _ _ _ _ _ At HereRec En)as GlobalRec.
destruct(YB1 Yfmi(proj1 recovery_caller_sources)(proj2 recovery_caller_sources)eq_refl eq_refl eq_refl start before YlT M Base eq_refl At)as(hp&H&Low&Cap&Al).
assert(NZ:ValWord key<>ValWord(n2w 0))by(intro Bad;injection Bad as Eq;contradiction).
destruct(YfY5(set_locals ls(dec_clock before))z hp _ Mb H Al Cap Recover NZ)as(Val&Top&Size).
injection Val as<-.
destruct(YfY0 start _ z _ M Base GlobalRec Recover NZ)as(gate&k&_&Val&_&_&_&_&_&Cover).
injection Val as<-.
assert(After:YaJ(w2n key+24)(globals chosen))by(apply Floor;exists(Yab key(n2w 24));auto).
assert(Mc:mapped chosen)by(exact(YQ _ _ _ _ E Mb)).
assert(HereSet:YfmT q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
assert(AtSetter:YaJ(w2n key+24)(globals u)).
{ refine(Ynf YiA chosen(w2n key+24) (proj1 Mc)_ YfmT(proj2(proj2 selection_floors))eq_refl eq_refl After q u(Yac _ _ _ _ Suffix)HereSet).
intros p y xs VisitReset Reset;pose proof(YaU _ _(proj1 permanent_sponge_checks)YiA chosen p y(proj1 Mc)eq_refl VisitReset)as Off.
destruct p;cbn[YN]in Reset;try contradiction;destruct Reset as[->_];discriminate Off. }
exists before,ls,z;split;[exact Caller|split;[exact En|split;[exact Recover|split;[|exact(conj H(conj Low(conj Al(conj Top(conj Size(conj Cover AtSetter))))))] ]]].
pose proof(YaE _ _ _ _(Yac _ _ _ _ Suffix))as T.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)HereRec En)as R.
pose proof(YaO _ _ _ _ R)as Time;rewrite E,Recover in Time;cbn[snd]in Time;lia.
Qed.
Theorem Yfmk {F}(head before:state 64 F)initial key:mapped head ->Yo head initial ->w2n initial<=w2n Yz ->lreach Ygk head YlT before ->Yo before key ->w2n initial<=w2n key.
Proof.
intros M H Cap Path Ptr.
assert(Floor:YjJ(Yky(w2n initial))head)by(exists initial;exact(conj H(conj(N.le_refl _)Cap))).
assert(Seen:YjJ(Yky(w2n initial))before).
{ refine(Ynf Ygk head(w2n initial) (proj1 M)_ Yfmi(proj1 recovery_caller_sources)eq_refl eq_refl Floor YlT before(Yac _ _ _ _ Path)eq_refl).
intros p y xs Visit Reset;pose proof(YaU _ _(proj1 permanent_sponge_checks)Ygk head p y(proj1 M)eq_refl Visit)as Off.
destruct p;cbn[YN]in Reset;try contradiction;destruct Reset as[->_];discriminate Off. }
destruct Seen as(h&P&Bound&_);unfold Yo in Ptr;rewrite Ptr in P;injection P as<-;exact Bound.
Qed.
End Q1u.
Module QbIz.
Import Qar.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qjn QGM QbQ Qas QbA Qdc Qa3 Qaq Qdy Qae Qad QZ.
Open Scope N_scope.
Import Q18 QbEL QT QU QJ Qf6 QQ QG Qaf Qab Qb3.
Import QbIc QfV QCc.
Import QbId QbIe QO0 QbIf QbIy Q1u QbI8 QbIX QhC SiteTracker Qalg Qci Qm8 Qd0 Qiw Qao Qaa QdN QvB QaU.
Definition Yfml(p:prog 64):=match p with While _ _=>true|_=>false end.
Example direct_loop_checks:inside_mark Yfml YfmT Yjz=true/\
List.filter Yfml(subs Yjz)=[Ygk].
Proof. vm_compute;split;reflexivity. Qed.
Import Qb9 Qcj.
Theorem Yfmm {F}(start gate:state 64 F)site xs written second:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yjz gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YN site(strlit "htab_set")xs ->forall u body ls rt out t,lreach Yjz gate site u ->Yip u written second ->QJ.entry_call u(strlit "htab_set")xs body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->
(forall tab key,Ya(set_locals ls(dec_clock u))(strlit "t")tab ->Ya u(strlit "authority")key ->Yxb u tab<=w2n key) ->Yip t written second/\forall peer,(peer=written \/peer=second) ->
~Ya(set_locals ls(dec_clock u))(strlit "t")peer ->Yxb t peer=Yxb u peer.
Proof.
intros M Base Root Order W S Here u body ls rt out t Lex Pair Enter Run Good Bounds.
assert(Mark:YfmT site=true)by(destruct site;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y1H Yfml YfmT Yjz gate u site(proj1 direct_loop_checks)Lex Mark)as(loop&head&On&Prior&Path).
assert(In:List.In loop(List.filter Yfml(subs Yjz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact On]).
rewrite(proj2 direct_loop_checks)in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prior))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
destruct pair_local_scope as(_&Wk&Sk).
assert(Wh:Ya head(strlit "written")written)by(unfold Ya;rewrite(YiR _ _ _ _ _ Wk Prior);exact W).
assert(Sh:Ya head(strlit "set_for")second)by(unfold Ya;rewrite(YiR _ _ _ _ _ Sk Prior);exact S).
destruct(YflL head u site xs body ls rt written second Mh Wh Sh Path Here Enter)as(-> &tab&key&Choice&Auth&Tab&Key&V).
set(e:=set_locals ls(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ Path))as Mu.
destruct(YcNj e t out(proj1 Mu)Run Good)as(rv& ->).
destruct(Yfmj start head u site xs key M Base Global Path Here Auth)as(before&rl&z&_&_&_&_&_&Low&_&_&_&Query&ceil&Ptr&High&_).
pose proof(Bounds tab key Tab Auth)as End.
pose proof(Yuv u written second ceil Pair Ptr)as Below.
destruct Pair as(hp&a&d&H&A&Cap&Group).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
set(X:=YsS Yml written).
assert(Gr:YdQ e hp X[auth_row written a;auth_row second d]).
{ apply(Yxd u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
pose proof(proj1(proj1(proj1 Gr _(or_introl eq_refl))))as WrittenBase.
change(sourceBase<=w2n written)in WrittenBase.
assert(Fits:forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);change(w2n Yml)with 88;change sourceBase with 2701131776 in WrittenBase;lia. }
assert(KeyLow:88<=w2n key)by(change sourceBase with 2701131776 in Low;lia).
assert(Ne:written<>second)by(intros Eq;rewrite Eq in Order;lia).
assert(Stable:forall r top,YaB u hp r ->YaB t top r ->Yxb t(Yx r)=Yxb u(Yx r)).
{ intros r top Old New;unfold Yxb;rewrite(YqV _ _ _(YaQ _ _ _ Old)),
(YqV _ _ _(YaQ _ _ _ New));reflexivity. }
destruct Choice as[->| ->].
- pose proof(YflO e hp(auth_row written a)key(proj1(proj1 Gr _(or_introl eq_refl)))End)as Apart.
destruct(YflH e t hp X(auth_row written a)(auth_row second d)key(n2w 1)rv Gr Ne Fits KeyLow High eq_refl Apart Query
H A Cap Mu Tab Key V Run)as(top&a' &Top&Al&Size&New&_).
split;[exists top,a',d;exact(conj Top(conj Al(conj(proj2 Size)New)))|].
intros peer[->| ->]Other;[contradiction|].
exact(Stable _ top(proj1(proj1 Group _(or_intror(or_introl eq_refl)))) (proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- pose proof(YflO e hp(auth_row second d)key(proj1(proj1 Gr _(or_intror(or_introl eq_refl))))End)as Apart.
destruct(YflH e t hp X(auth_row second d)(auth_row written a)key(n2w 1)rv(YflI e hp X _ _ Gr)ltac:(change(second<>written);congruence)Fits KeyLow High eq_refl Apart Query H A Cap Mu Tab Key V Run)as(top&d' &Top&Al&Size&New&_).
split;[exists top,a,d';exact(conj Top(conj Al(conj(proj2 Size)(YflI t top X _ _ New))))|].
intros peer[->| ->]Other;[|contradiction].
exact(Stable _ top(proj1(proj1 Group _(or_introl eq_refl))) (proj1(proj1 New _(or_intror(or_introl eq_refl))))).
Qed.
End QbIz.
Module QbJ0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qhv Qcp QbQ QaU Qnm Q0h Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qoy Qip QaI Qlx Qah Qac Qnq QN QJ Ql7 Qfh Qaf.
Import lemmas.
Import Qb73 QaR Qbq Qa9 QaH QaQ QaW QaA Qax9 Qnm QqJ QwG Qci.
Definition Yfmn {F}(s:state 64 F)written second a d:=exists bs tx msg fence first owns buf,Y7 s bs tx msg fence first owns/\
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) /\w2n buf+52<=w2n tx/\w2n buf+52<=w2n written/\
owns buf 52/\forall peer,List.In peer[auth_row written a;auth_row second d] ->forall c k,YZ peer c k ->exists base n,owns base n/\w2n base<=w2n c/\w2n c+k<=w2n base+n.
Theorem Yfmo {F}(s t:state 64 F)hp written second a d rv:let pair:=[auth_row written a;auth_row second d]in mapped s ->w2n written<=w2n second ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdQ s hp(YsS Yml written)pair ->Yfmn s written second a d ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return rv),t) ->exists top,Yo t top/\aligned 3 top/\w2n top<=w2n Yz/\YdQ t top(YsS Yml written)pair.
Proof.
intros pair M Order H A Cap Group(bs&tx&msg&fence&first&owns&buf&Tables&Sk&Gap&Old&Buf&Cover)Run.
destruct Tables as(h&os&fs&ws&Hp&_&_&_&Room&_&_&_&_&Ts&_&Tx&_&Rows&_).
unfold Yo in Hp;rewrite H in Hp;injection Hp as<-.
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn s tx _ _ spec Tx I)as(pre&target&post&Where& (Slot&_)).
assert(T:List.In target((os++fs)++ws)).
{ apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left. }
destruct(proj1 Rows target T)as(Ready&Away).
destruct(Yezp s t hp tx buf target rv M H A Cap Sk Gap ltac:(pose proof(w2n_lt fence);lia)Ts Slot Ready(fun c k Seg=>Away buf 52 c k Buf Seg)Run)as((top&Top&Al&Size) &_&Keep).
exists top;split;[exact Top|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(Yxd s t hp top _ pair Group(proj1 Size)D B).
intros row c k cell In Seg Inside;pose proof(proj1(proj1 Group row In))as R.
pose proof(proj1(Yde s hp row c k R Seg))as Low.
destruct R as(Base&Width&Wide&Contents).
destruct(Yhi s hp _ _ _ _ Contents Base Wide c k Seg)as(L&Len&Hi).
destruct(Cover row In c k Seg)as(base&n&O&Lo&End).
apply(Keep c k cell L Len Hi);[right;destruct In as[<-|[<-|[]]];cbn[auth_row Yx]in Low;lia| |exact Inside].
intros x m Part;destruct(Away base n x m O Part);[left|right];lia.
Qed.
Theorem Yfmp {F}(s t:state 64 F)hp written second a d rv:let pair:=[auth_row written a;auth_row second d]in mapped s ->w2n written<=w2n second ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdQ s hp(YsS Yml written)pair ->Yfmn s written second a d ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Yip t written second.
Proof.
intros pair M Order H A Cap Gr Catalog Run.
destruct(Yfmo s t hp written second a d rv M Order H A Cap Gr Catalog Run)as(top&Pt&Al&Size&New);exists top,a,d;auto.
Qed.
Import QhC SiteTracker Qab Qaa Qao.
Definition Yfmq {F} root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->forall hp a d,Yo u hp ->YdQ u hp(YsS Yml written)
[auth_row written a;auth_row second d] ->Yfmn(set_locals ls(dec_clock u))written second a d.
Theorem Yfmr {F} root(gate:state 64 F)site xs written second:mapped gate ->w2n written<=w2n second ->Yfmq root gate site xs written second ->Yhn root gate(fun t=>Yip t written second)site(strlit "get_code")xs.
Proof.
intros M Order Catalog u b ls rt out t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
change(b=Yi guestFn_get_code)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mu)in L;exfalso.
exact(YhT(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L e t err(proj1 Mu)Run). }
destruct Ret as(v& ->);destruct Pair as(hp&a&d&H&A&Cap&Gr).
specialize(Catalog u _ ls rt Path Enter hp a d H Gr).
apply(Yfmp e t hp written second a d v Mu Order H A Cap);[|exact Catalog|exact Run].
apply(Yxd u e hp hp _ _ Gr ltac:(lia)eq_refl eq_refl);reflexivity.
Qed.
End QbJ0.
Module QbJ1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qhv Qcp QbQ QaU Qnm Q0h Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qoy Qip QaI Qlx Qah Qac Qnq QN QJ Ql7 Qfh Qaf.
Theorem Yfms {F}(s t:state 64 F)child warm hp written second a b out:let pair:= [auth_row written a;auth_row second b]in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yx warm) ->Ybd s hp warm ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdQ s hp(YsS Yml written)pair ->
(forall row,List.In row pair ->Yaw(YZ row)warm) ->evaluate(Yi guestFn_warm_address,s)=(out,t) ->Yaf out ->exists top,Yo t top/\aligned 3 top/\w2n top<=w2n Yz/\
YdQ t top(YsS Yml written)pair.
Proof.
intros pair M Ev Slot Ready H Al Lim Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err _ _ Run)as(label&e&u&At& -> &_).
pose proof(Yayx Y6d YoO dispatch_nonfee_closed
_ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(YaU _ _ dispatch_nonfee_closed _ _ _ _(proj1 M)Ch At)as Bad;discriminate Bad. }
destruct Ret as(v& ->).
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaD _ _ s t v Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(body&ls&rt&rv&z&En&Body&Eu).
destruct(Ydl s(strlit "htab_set")_ body ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Ydl s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Ydl s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
assert(Etr:tab=Yx warm).
{ pose proof(YeeL s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Ready2:Ybd e2 hp warm).
{ destruct Ready as(Base&Width&Wide&Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YlA s e2 hp hp _ _ _(table_lanes warm)_ Contents ltac:(lia)Width eq_refl eq_refl eq_refl);reflexivity. }
destruct(YGG(w2n hp)e2 z _ Me2(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Body Logic.I)as(top&Pt&Size).
destruct(YYQ e2 z _ Me2(ex_intro _ hp(conj H Al))Body Logic.I)as(h&P&At);rewrite Pt in P;injection P as<-.
pose proof(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists top;split;[unfold Yo;rewrite Gt;exact Pt|split;[exact At|split;[exact(proj2 Size)|]]].
apply(Yxd s t hp top _ pair Group(proj1 Size)Dmt Bmt).
intros row base n cell In Seg Inside;destruct(proj1(proj1 Group row In))as(Base&Width&Wide&Contents).
destruct(Yhi s hp _ _ _ _ Contents Base Wide base n Seg)as(L&Len&Hi).
assert(Apart:Yaw(fun c k=>c=base/\k=n)warm)by(intros c k x m(-> & ->)Part;exact(Peers row In _ _ _ _ Seg Part)).
rewrite Mt;exact(Ykr e2 z hp warm kw vw rv Ready2 H Lim Me2 Ht Hk Hv Body
base n cell L Len Hi(proj1(Yfk _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.
Theorem warm_peer_frame {F}(s t:state 64 F)child warm hp written second a b out:let pair:= [auth_row written a;auth_row second b]in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yx warm) ->Ybd s hp warm ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdQ s hp(YsS Yml written)pair ->
(forall row,List.In row pair ->Yaw(YZ row)warm) ->evaluate(Yi guestFn_warm_address,s)=(out,t) ->Yaf out ->Yip t written second.
Proof.
intros pair M Active Slot Ready H A Cap Gr Peers Run Good.
destruct(Yfms s t child warm hp written second a b out M Active Slot Ready H A Cap Gr Peers Run Good)as(top&Pt&Al&Max&Preserved).
exists top,a,b;exact(conj Pt(conj Al(conj Max Preserved))).
Qed.
End QbJ1.
Module QbJ2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qafq QmO Qb2 QTc QaN Qbp Qcf Qah SiteTracker Qeq Qd0 Qao QJ.
Open Scope N_scope.
Import QaT.
Import Qcl QHG.
Lemma Yfmt {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->Yi4 mark p=true.
Proof.
intros Edge Seen;destruct Edge;cbn[Yi4];try exact Seen;try solve[apply Bool.orb_true_iff;auto].
destruct(negb _)in Seen;apply Bool.orb_true_iff;auto.
Qed.
Theorem lexical_parent {F} mark parent root(s:state 64 F)q u:mark root=false ->forallb parent(collect_sites(Yi4 mark)root)=true ->lreach root s q u ->mark q=true ->exists p v,lreach root s p v/\lchild p v q u/\parent p=true.
Proof.
intros Off Parents Visit On;inversion Visit as[|p v q0 u0 Before Edge];subst;[congruence|].
exists p,v;split;[exact Before|split;[exact Edge|]].
rewrite forallb_forall in Parents.
apply Parents;apply(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ Before).
exact(Yfmt _ _ _ _ _ Edge On).
Qed.
End QbJ2.
Module QbJ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qaj QUk QQx QcA QTc QMC QPX Qd0 Qeq QmO QDX QJ Qao SiteTracker QU QG QQ QN QT Qaa Qav Qai Qc8 Qch Qad Qae QeM Qaw QUj QZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QJy QbC Qcl Qax QbT Qsv QaL QaG Qak QY Qan QbE Qbj Qgo Qag QZ QaP QSB QbW Qam QDX QUn QUM Qkr Qab QUl Qcd Qml Qew QRK Qwa Qc1 QxT QSX QU5 QcG Qc4 QaS QSm QQ8 Qfw QPl Qgy QUz QUx QaN Qac Qet QVm QVR QVn QpH QqZ QUs QSI QUm QeV QtI QHG Qxx QEA Qdd Qbc.
Import QbJ2 QcV QaVz QbI QaT.
Definition address_key(create:bool):=if create then strlit "ct" else strlit "sender".
Definition Yfmu(create:bool):=if create then strlit "compute_contract_address" else strlit "recover_sender_with_chain_id".
Definition address_mark create(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Yfmu create)|_=>false end.
Local Lemma Yfmv {F} mark root(s:state 64 F)q u parent:mark root=false ->collect_sites(Yi4 mark)root=[parent] ->lreach root s q u ->mark q=true ->exists v,lreach root s parent v/\lchild parent v q u.
Proof.
intros Off Only At Seen.
destruct(lexical_parent mark(fun p=>true)root s q u Off ltac:(rewrite Only;reflexivity)At Seen)as(p&v&Before&E&_).
pose proof(ProofBatch0073.QHG.selected_lexical_site _ _ _ _ _ Before(Yfmt _ _ _ _ _ E Seen))as Member.
rewrite Only in Member;destruct Member as[<-|[]];eauto.
Qed.
End QbJ3.
Module QbJ4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU Qor Qalg Qci QcA Qeq SiteTracker Qd0 QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate.
Import QO0 QaN QtI QbIx Qam Qao QpQ.
Import QbIy QaC Qa0 Qjn QUS Qqo QtW QT QQ Qab QN QZ Qac QbEL Q18 Qb3 Qaq.
Import SourceSemantics Parameters.
Import QbE Q1u QbI8 QbJ3 Qcl QaT QHG QbJ2.
Definition Yfmw(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Definition Yfmx(p:prog 64):=match p with Seq a _=>Yfmw a|_=>false end.
Definition warm_test(p:prog 64):=match p with If _ a _=>Yfmx a|_=>false end.
Import QcR Qaa QG Qae Qad Qnq QIw.
End QbJ4.
Module QbJ5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Theorem Yfmy {F}(s t:state 64 F)child warm hp key written second a b out:let pair:= [auth_row written a;auth_row second b]in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yx warm) ->Ya s(strlit "addr")key ->YaP s hp warm ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Yau warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->Yaw(fun c k=>c=key/\k=24)warm ->YdQ s hp(YsS Yml written)pair ->
(forall row,List.In row pair ->Yaw(YZ row)warm) ->evaluate(Yi guestFn_warm_address,s)=(out,t) ->Yaf out ->exists stop moved,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx moved=Yx warm/\YaP t stop moved/\
YdQ t stop(YsS Yml written)pair/\
(forall row,List.In row pair ->Yaw(YZ row)moved).
Proof.
intros pair M Ev Slot K Tr H Al Lim Width Ak End Apart Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err _ _ Run)as(label&e&u&At& -> &_).
pose proof(Yayx Y6d YoO dispatch_nonfee_closed
_ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(YaU _ _ dispatch_nonfee_closed _ _ _ _(proj1 M)Ch At)as Bad;discriminate Bad. }
destruct Ret as(v& ->).
destruct(YeeM s t child warm hp key v M Ev Slot K Tr H Al Lim Width Ak End Apart Run)as(stop&moved&Top&Al' &Span&Addr&_&_&Row&Move&Keep&Dom&Byte).
assert(Bounds:forall r,List.In r pair ->forall base n,YZ r base n ->88<=w2n base/\24<=n/\w2n base+n<=w2n hp).
{ intros r In;destruct(proj1(proj1 Group r In))as(Base&_&Wide&Contents).
exact(Yhi s hp _ _ _ _ Contents Base Wide). }
exists stop,moved;split;[exact Top|split;[exact Al'|split;[exact Span|split;[exact Addr|split;[exact Row|split]]]]].
- apply(Yxd s t hp stop _ pair Group(proj1 Span)Dom Byte).
intros r base n cell In Seg Inside;destruct(Bounds r In _ _ Seg)as(L&Size&Hi).
apply(Keep _ _ _ L Size Hi);[intros c k x m(-> & ->)Part;exact(Peers r In _ _ _ _ Seg Part)|exact Inside].
- intros r In;apply Move;[exact(Peers r In)|intros c k Seg;exact(proj2(proj2(Bounds r In c k Seg)))].
Qed.
End QbJ5.
Module QbJ6.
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
Import Qqs Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw.
Import panLang.
Import Qt4 Qbr QiV QJ6 Qcl Qbj QQ QacQ Qgg QacP Qac QcP.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>Yd9N a|_=>false end.
Definition Yfmz(f:funname):=bool_decide(f=strlit "warm_address").
Definition Yfn0(p:prog 64):=match p with DecCall _ _ f _ _=>Yfmz f|_=>false end.
Local Abbreviation warm_body:=(Yi guestFn_warm_address).
Example warm_entry_origins:YpW Yd9N warm_body/\YzL warm_body_mark YlH Yfmz/\
forallb(YaG Yfn0(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbJ6.
Module QbJ7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbJ4 QbIb QbJ5 QIw Qcp QQW QY Qdc QbJ6 QacQ QbC Qcl QaT QbX Qgg Qak Ql7 Qfh QbI2 QmI Qnq Qc6 QaI QcR.
Definition Yfn1 {F}(en:state 64 F):=forall site u xs b ls rt,reached Yct en site u ->YN site(strlit "warm_address")xs ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->let e:=set_locals ls(dec_clock u)in
exists hp child warm,Yo e hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yj e child 168=Word(Yx warm) /\
Ybd e hp warm/\
(forall gate written second a d,lreach Yct en Yjz gate ->lreach Yjz gate site u ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YdQ u hp(YsS Yml written)[auth_row written a;auth_row second d] ->forall row,List.In row[auth_row written a;auth_row second d] ->Yaw(YZ row)warm).
 
Definition Yfn2(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ev")&&bool_decide(off=n2w 168)
|_=>false end.
Example warm_setter_parent:YpW Yfn2(Yi guestFn_warm_address).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfn3 {F}(start en st:state 64 F)site key value b ls rt:mapped start ->reached QG.entry_call start Yct en ->Yfn1 en ->reached Yct en site st ->YN site(strlit "htab_set")[Ya9(strlit "ev")168;key;value] ->QJ.entry_call st(strlit "htab_set")[Ya9(strlit "ev")168;key;value]b ls rt ->exists hp row,YLr(set_locals ls(dec_clock st))hp row.
Proof.
intros M Root Rows At Here Enter;pose proof(YP _ _(proj1 M)_ _ Root)as Ce.
assert(Mark:Yfn2 site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct warm_setter_parent as((D&P) &Only&_).
destruct(Yf2 _ _ _ D P Yct en st site Ce eq_refl eq_refl At Mark)as(q&s&R&Edge& [Match|(f&args&loc&sh&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _(proj1 M) (Yn _ _ _ _ _ _ Root R)Match)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(child_run(Seq(panLang.Call(Some(None,None))(strlit "htab_set")(Ym8 warm_addresses))(panLang.Return(Const(n2w 0))))s site st)in Edge.
inversion Edge;subst;try discriminate Mark.
destruct warm_entry_origins as(_& (Db&Pb) &_).
destruct(Yf2 _ _ _ Db Pb Yct en st(Yi guestFn_warm_address)Ce eq_refl eq_refl R eq_refl)as(caller&u&Visit&_& [Bad|(f&args&loc&sh&Name&Call&In&Est)]);[discriminate Bad|].
unfold Yfmz in Name;apply bool_decide_spec in Name;subst f.
destruct(Rows _ _ _ _ _ _ Visit Call In)as(hp&child&row&H&Max&Ev&Slot&Ready&_).
subst st;set(x:=set_locals loc(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root R))as Mx.
destruct(Ydl x _ _ b ls rt _ _ _ 0%nat(strlit "t")(Ya9(strlit "ev")168)(proj1 Mx)Enter YfjF eq_refl eq_refl)as(tab&_&Rd&T).
pose proof(YeeL x _ child 168 tab Ev Rd)as WordAt;rewrite Slot in WordAt;injection WordAt as<-.
exists hp,row;split;[exact Mx|split;[exact T|split;[exact H|split;[exact Max|]]]].
destruct Ready as(Base&Width&Wide&Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YlA x(set_locals ls(dec_clock x))hp hp _ _ _(table_lanes row)_ Contents ltac:(lia)Width eq_refl eq_refl eq_refl);reflexivity.
Qed.
Import QbIT Qax9 QaR QaW QaQ QaH QaA.
End QbJ7.
Module QbJ8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18.
Inductive recovery_buffer:=signing_buffer|hash_buffer|point_buffer|address_buffer.
Definition Yfn4 which:=strlit(match which with signing_buffer=>"buf"|hash_buffer=>"h"|point_buffer=>"pt"|address_buffer=>"addr" end).
Definition Yfn5 which:N:=match which with signing_buffer=>128|hash_buffer=>32|point_buffer=>64|address_buffer=>24 end.
Definition Yfn6(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Definition Yfn7 which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=Yfn4 which)&&bool_decide(f=strlit "alloc")|_=>false end.
Definition Yfn8 which(p:prog 64):=match p with|StoreByte _ _=>match which with signing_buffer=>true|_=>false end|Call _ f _|DecCall _ _ f _ _=>match which with|signing_buffer=>existsb(fun n=>bool_decide(f=strlit n))["rlp_put_u256";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header"]
|hash_buffer=>bool_decide(f=strlit "keccak256")
|point_buffer=>bool_decide(f=strlit "secp256k1_recover")
|address_buffer=>bool_decide(f=strlit "memcpy")end|_=>false end.
Definition buffer_tail which:=match List.find(Yfn7 which)(subs Ykx)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yfn9 which:=DecCall(Yfn4 which)One(strlit "alloc")[panLang.Const(n2w(Yfn5 which))](buffer_tail which).
Example buffer_checks which:inside_mark(Yfn7 which)(Yfn8 which)Ykx=true/\
filter(Yfn7 which)(subs Ykx)=[Yfn9 which] /\
keeps_local(Yfn4 which)(buffer_tail which)&&nobind(Yfn4 which)(buffer_tail which)=true/\
Yfn8 which(Yfn9 which)=false.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Example alloc_floor_checks:YC0 Ykx=true/\
forallb(YaG Yfn6 QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfnA {F} which(en u:state 64 F)q low:code en=Yh ->YaJ low(globals en) ->lreach Ykx en q u ->Yfn8 which q=true ->exists buf,Ya u(Yfn4 which)buf/\ low<=w2n buf/\ w2n buf+Yfn5 which<=w2n Yz.
Proof.
intros C Floor Lex Use;destruct(buffer_checks which)as(Inside&Sites&Safe&Off).
destruct(Y1H _ _ _ _ _ _ Inside Lex Use)as(bind&pre&Mark&Visit&Tail).
assert(I:In bind(filter(Yfn7 which)(subs Ykx)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[->_]|(b&ls&rt&val&z&Entry&Run&_&_&Rest)];[change(Yfn8 which(Yfn9 which)=true)in Use;congruence|].
destruct(Yph Yfn6 Ykx en pre _ low(proj2 alloc_floor_checks)C(proj1 alloc_floor_checks)Floor(Yac _ _ _ _ Visit)eq_refl)as(hp&H&Low&Cap).
pose proof(Yc2 _ _ _ _ C Visit)as Cp.
destruct(Yo3 pre _ _ b ls rt _ _ _[ValWord(n2w(Yfn5 which))]Cp Yew Entry eq_refl)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdU st z(n2w(Yfn5 which))val Cp eq_refl Run)as(base&V&Room&Limit& -> &_)end.
change(Yo pre base)in V;unfold Yo in V;rewrite H in V;injection V as<-.
exists hp;split;[unfold Ya;rewrite(YiR _ _ _ _ _ Safe Rest);apply YnN|].
specialize(Room Cap);assert(Fit:Yfn5 which<dimword 64)by(destruct which;vm_compute;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Import Q5B Qnq QbX.
Theorem YfnB {F}(en u:state 64 F)q xs b ls rt cell:code en=Yh ->YaJ(w2n cell+8)(globals en) ->lreach Ykx en q u ->YN q(strlit "memcpy")xs ->QJ.entry_call u(strlit "memcpy")xs b ls rt ->Ye0 b(set_locals ls(dec_clock u))cell.
Proof.
intros C Floor Lex Here Entry.
assert(Use:Yfn8 address_buffer q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(YfnA address_buffer en u q _ C Floor Lex Use)as(dst&D&Low&Cap).
pose proof(YfF _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "addr");Op asm.Add[Var Local(strlit "h");Const(n2w 12)];Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yc2 _ _ _ _ C Lex)as Cu.
destruct(Ydl u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry Fn eq_refl eq_refl)as(w& -> &Ew&W).
destruct(Ydl u _ _ _ _ _ _ _ _ 2%nat _ _ Cu Entry Fn eq_refl eq_refl)as(n&_&Ev&Nw).
change(Ya u(strlit "addr")w)in Ew;change(Ya u(strlit "addr")dst)in D.
unfold Ya in D,Ew;rewrite D in Ew;injection Ew as<-.
change(Some(ValWord(n2w 20))=Some(ValWord n))in Ev;injection Ev as<-.
apply(YdOI _ dst 20 cell W Nw);[vm_compute;reflexivity| |now left].
change(w2n dst+24<=w2n Yz)in Cap;pose proof(w2n_lt Yz);lia.
Qed.
End QbJ8.
Module QbJ9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18 Qj1 Qqs QG QcU Qan Qaj Qkc Qcd Qmd QfE.
Definition YfnC(p:prog 64):=match p with|Call _ f _=>bool_decide(f=strlit "keccak256")
|DecCall k _ f _ _=>bool_decide(f=strlit "keccak256")||(bool_decide(k=strlit "written")&&bool_decide(f=strlit "htab_new"))
|_=>false end.
Lemma YfnD:forallb(YaG YfnC YJx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfnE:forallb(YaG YfnC Qi3.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfnF {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site YfnC YJx a=true ->YfnC p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ YfnD _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YfnG {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YfnC p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u) /\Yb5 u Yc9 Yc8 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YfnF Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfnF Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfnF YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwo entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
split;[|exact(Y7u entry a b c M Base Mem Sha Sponge p u T3)].
refine(Ynf YEk c(w2n YG)Cc _ YfnC YfnE Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Import QbJ8 Qnq Qzk QfH QeA QaP QaU Qkx QwG QqJ QaEu.
Definition YfnH(xs:list(exp 64)):=match nth_error xs 2 with|Some(Var Local k)=>bool_decide(k=strlit "h")|_=>false end.
Example recovery_hash_output_check:forallb YfnH(allcalls(strlit "keccak256")Ykx)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfnI {F}(start en u t:state 64 F)q xs b ls rt out cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ykx en ->YaJ(w2n cell+8)(globals en) ->w2n YG<=w2n cell ->lreach Ykx en q u ->YN q(strlit "keccak256")xs ->QJ.entry_call u(strlit "keccak256")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros M Base Root Floor Above Lex Here Entry Run Flow.
pose proof(YP _ _(proj1 M)_ _ Root)as Ce.
pose proof(Yc2 _ _ _ _ Ce Lex)as C.
assert(Use:Yfn8 hash_buffer q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
assert(Mark:YfnC q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(YfnA hash_buffer en u q _ Ce Floor Lex Use)as(dst&D&Low&Cap).
destruct(proj2(YfnG start u q M Base Mark(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Lex))))as(St&Pad&Al&Ap&Sr&Pr).
pose proof(proj1(forallb_forall _ _)recovery_hash_output_check xs(YfF _ _ _ _ _ _ Lex Here))as Arg.
assert(Third:nth_error xs 2=Some(Var Local(strlit "h"))).
{ clear -Arg;unfold YfnH in Arg;destruct(nth_error xs 2)as[e|];try discriminate Arg;destruct e;try discriminate Arg.
lazymatch goal with|- Some(Var ?sc _)=_=>destruct sc end;try discriminate Arg;apply bool_decide_spec in Arg;congruence. }
pose proof Entry as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite C in Look;exfalso.
exact(Ynd 6 _ QaEu.hash_avoids_evm_error _ _ _ _ Look(set_locals ls(dec_clock u))t err C Run). }
destruct(Ydl u _ _ _ _ _ _ _ _ 2%nat _ _ C Entry k_decls eq_refl Third)as(w& -> &Ew&W).
change(Ya u(strlit "h")w)in Ew;change(Ya u(strlit "h")dst)in D.
unfold Ya in D,Ew;rewrite D in Ew;injection Ew as<-.
destruct(QbE0.entry3 u _ _ _ _ _ _ _ _ _ _ C k_decls Av Entry)as(ptr&nw&hash&_&_&Loc).
set(e:=set_locals ls(dec_clock u))in*.
assert(Nw:Ya e(strlit "n")(n2w(w2n nw)))by(unfold e;rewrite n2w_w2n,Loc;reflexivity).
change(w2n dst+32<=w2n Yz)in Cap.
refine(Ybmn e t Yc9 Yc8 dst(w2n nw)rv C St Pad W Nw(w2n_lt _)Al Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yz);lia)Run(YiE cell(memory u cell))_ eq_refl).
unfold Yx3,Yin,YnF;repeat split;intros x Cell Over;change(x=cell)in Cell;subst x;lia.
Qed.
End QbJ9.
Module QbJA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qax Qnr QaT QN QT QU QG QJ QiF Qq6 QxP QgC QzN QQ Qab Qaa Qao Qci QvT QbBd QCr SiteTracker QayB Qap Qad Qaf.
Open Scope N_scope.
Definition YfnJ:=Yi guestFn_u256_mulmod.
Definition division_boundary(f:funname):=bool_decide(f=strlit "divmnu").
Definition YfnK:=map strlit["u256_to_digits";"u256_mul_full";"u256_mod";"udivmod";"u256_divmod";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"mul64x64";"nlz32";"trap_with";"u256_lt";"u256_limb";"u256_is_zero";"u256_sub"].
Definition YfnL f:=existsb(fun k=>bool_decide(k=f))YfnK.
Definition YfnM:=fcheck division_boundary wreq1 spT YfnL statT.
Definition YfnN f:=division_boundary f||YfnL f.
Definition YfnO(p:prog 64):=match p with|Store de _=>match Yju de with Some _=>true|_=>false end|StoreByte _ _=>true|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")
|_=>false end.
Example product_checked:chk division_boundary wreq1 spT YfnL statT[] [] []YfnJ=true/\
forallb YfnM YfnK=true/\ root_keeps YfnJ=true/\
excludes_site YfnO YfnN YfnJ=true/\
forallb(YaG YfnO YfnN)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example product_division_route:route_root_ok YfnJ Ye02 Ye03 QCr.scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfnP {F}(start en s:state 64 F)p xs:mapped start ->reached QG.entry_call start YfnJ en ->okG scratchStart statT en ->reached YfnJ en p s ->YN p(strlit "divmnu")xs ->p=YXJ/\xs=division_args/\exists mm n,Ya s(strlit "mm")mm/\Ya s(strlit "n")n/\1<=w2n n<=8/\w2n n<=w2n mm/\w2n mm<=16.
Proof.
intros M Origin Rooms At Here.
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(proj1 Me)as C.
assert(Sel:Ye03 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Ye03];apply bool_decide_spec;reflexivity).
pose proof(Yc4 Ye03 _ _ _ _ C At Sel)as I.
assert(G:YeY Ye03 YfnJ=[YXJ])by(exact(proj1 dv_sites_eq)).
rewrite G in I;destruct I as[<-|[]];split;[reflexivity|split;[destruct Here as[_<-];reflexivity|]].
destruct(recover_route_at _ _ _ _ _ _ _(proj1 div_route_ok)product_division_route C At)as(scan&R&Route).
destruct(YfJT true en scan C R)as(buf&k&_&K&K16).
pose proof(YfJV true start en scan(proj1 M)Origin R)as Nz.
refine(Ye08 YfnJ en scan s k C(path_mapped _ _ _ _ Me R)R _ K K16 Nz Route).
intros ws W;pose proof(okG_reached scratchStart YfnJ en C ltac:(vm_compute;reflexivity)Rooms _ _ R(strlit "u256_ws")640 ws(or_introl eq_refl)W);change scratchStart with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbJA.
Module QbJB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import list.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbJA QJf Qci QCr QvT QU QN QT QJ QiF Qq6 QAA Qnr Qun QE6 QxP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YfnQ {F}(s u:state 64 F)bd ls rt de dv dst v mm n:code s=Yh ->okG scratchStart statT s ->Ya s(strlit "mm")mm ->Ya s(strlit "n")n ->1<=w2n n<=8 ->w2n n<=w2n mm ->w2n mm<=16 ->
(forall x span a,In(x,span)[(local_arg "q",128);(local_arg "r",64)] ->eval s x=Some(ValWord a) ->w2n a+span<=scratchStart) ->QJ.entry_call s(strlit "divmnu")division_args bd ls rt ->reached bd(set_locals ls(dec_clock s))(Store de dv)u ->Yju de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->w2n dst+8*LENGTH(flatten v)<=scratchStart.
Proof.
intros Cs G Hmm Hn N18 Nm M16 Rooms En Rs K D V.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct En as(vs&Args&L&Cl).
unfold division_args in Args;cbn[List.map QCr.local_arg extra.OPT_MMAP eval]in Args.
unfold Ya in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r"))as[vr|]eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u"))as[vu|]eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v"))as[vv|]eqn:Vv;[|discriminate Args].
injection Args as<-.
assert(Dd:FLOOKUP Yh(strlit "divmnu")=Some(Yazh,(Yi guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite Cs in L;destruct(Yct3 _ _ _ _ Dd _ _ _ _ L)as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st)in*end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY|++ZIP(MAP fst Yazh,[vq;vr;vu;ValWord mm;vv;ValWord n]))x)by reflexivity.
assert(O:okH scratchStart dv_env e).
{ intros x c p0[Eq|[Eq|[]]]Lx;injection Eq as<- <-;rewrite Le in Lx;cbn[Yazh List.map list.MAP list.ZIP]in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm))by(rewrite Le;cbn[Yazh List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n))by(rewrite Le;cbn[Yazh List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as<- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as<-;injection Lb as<-;exact Nm. }
exact(Ydjy e u scratchStart de dv dst v Cs ltac:(vm_compute;reflexivity)O Oi Rl So G Rs K D V).
Qed.
End QbJB.
Module QbJC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QoJ QKt Qq6 QiF Qrh QjC QG QfK Qyv Qav Qqj Qax Qbj QJ Qaf Qao QN QT QQ Qab Qad Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfnR(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_mulmod")|_=>false end.
Example product_after_setup:forallb(YaG YfnR YPJ)(functions guestAst)=true/\
init_spine YfnR YPJ 14 Ypg=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfnS input ctxt s0 k p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p s ->YfnR p=true ->okG scratchStart statT s.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
pose proof(YeQm _ _ D)as Init.
destruct(Ya2 _ _ _ _ Site)as[(<- & <-)|(body&main&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&Time);unfold lookup_code in Lookup;rewrite(proj1 M),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
destruct product_after_setup as(Closed&Scan).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in*end.
destruct(Ybcz YfnR YPJ 14 Ypg main p s
Closed(proj1 M)Scan Mark Within)as(ready&Boot&At).
pose proof(YeQk main ready M Base Init Boot)as Rooms.
pose proof(YQ _ _ _ _ Boot(M:mapped main))as Ready.
exact(okG_reached(w2n Yz)YC1 ready(proj1 Ready)(proj2(proj2 portable_precompiles_after_startup))Rooms p s At).
Qed.
End QbJC.
Module QbJD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam QbJA QbJB QbJC QiF QxP QgC QCr QvT Q4z Qq6 Qax QG Qao QJ Qaf Qaa QQ Qab QN QT QU QaCv QbX Q5A Qnr QyG QNw Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate Yh fcheck.
Theorem YfnT {F}(start en:state 64 F)addr:mapped start ->reached QG.entry_call start YfnJ en ->okG scratchStart statT en ->scratchStart<=w2n addr ->Ye0 YfnJ en addr.
Proof.
intros M Origin Rooms High.
pose proof(YP _ _(proj1 M)_ _ Origin)as C.
destruct product_checked as(Root&All&Stable&Ex&Cl).
assert(HG:forall p s,reached YfnJ en p s ->okG scratchStart statT s)by(exact(okG_reached scratchStart YfnJ en C Stable Rooms)).
assert(Fall:forall f,YfnL f=true ->YfnM f=true).
{ intros f Good;unfold YfnL in Good;apply existsb_exists in Good as(k&K&Eq);apply bool_decide_spec in Eq;subst k;exact((proj1(forallb_forall YfnM YfnK))All f K). }
assert(Empty:okH scratchStart[]en)by(intros x c a[]).
assert(Shapes:sok[]en)by(intros x sh G;discriminate G).
assert(Stop:forall p s,reached YfnJ en p s ->YfnO p=false)by(intros;eapply YaU;eassumption).
assert(Alloc:forall y sh args tl s,reached YfnJ en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s At;pose proof(Stop _ _ At)as Bad;discriminate Bad. }
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
apply YbeE;intros q u Visit;pose proof(Stop _ _ Visit)as No;destruct q;try exact Logic.I.
2:{ discriminate No. }
intros dst v Dest Value.
cbn[YfnO]in No;destruct(Yju e)eqn:Off;[discriminate No|].
assert(Bound:w2n dst+8*LENGTH(flatten v)<=scratchStart).
{ destruct(reached_split division_boundary YfnJ en _ _ Visit)as[(b0&u0&A)|(b0&u0&p&st&f&xs&b&ls&rt&A&Here&W&Entry&Path)].
- exact(Y9f division_boundary wreq1 spT YfnL statT scratchStart YfnJ en[] []C Hd(N.le_refl _)Alloc Root HG Empty Shapes Fall b0 u0 _ _ u dst v A Off Dest Value).
- unfold division_boundary in W;apply bool_decide_spec in W;subst f.
pose proof(YjX _ _ _ _ _ _ _ A)as At;pose proof(YP _ _ C _ _ At)as Cs.
destruct(YfnP start en st p xs M Origin Rooms At Here)as(-> & -> &mm&n&Hmm&Hn&N18&Nm&M16).
destruct(YdjW division_boundary wreq1 spT YfnL statT scratchStart YfnJ en[] []C Hd(N.le_refl _)Alloc Root HG Empty Shapes Fall b0 u0 _ st _ _ A Here eq_refl)as(rs&Req&Ranges).
rewrite divmnu_req in Req;injection Req as<-.
exact(YfnQ st u b ls rt _ _ dst v mm n Cs(HG _ _ At)Hmm Hn N18 Nm M16 Ranges Entry Path Off Dest Value). }
rewrite LENGTH_length in Bound;apply YdJO;[lia|right;lia].
Qed.
Local Transparent Yh.
Theorem YfnU input ctxt s0 k p st xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p st ->YN p(strlit "u256_mulmod")xs ->QJ.entry_call st(strlit "u256_mulmod")xs b ls rt ->scratchStart<=w2n addr ->Ye0 b(set_locals ls(dec_clock st))addr.
Proof.
intros D start At Here Entry High.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Mark:YfnR p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(YfnS input ctxt s0 k p st D At Mark)as Rooms.
assert(Fn:FLOOKUP Yh(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(YfnJ,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Entry as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Fn Look)as ->.
exact(YfnT start _ addr M(YRW _ _ _ _ _ _ _ _ _ At Here Entry _ _(reached_root _ _))Rooms High).
Qed.
End QbJD.
Module QbJE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaf Q4z Qaa Qao QN QT QU QiF QxP QgC QbDu QKh Qax Qnr QJ QbX QBu Qnq QayB SiteTracker QZ.
Open Scope N_scope.
Definition YfnV:=["alloc";"bit_length64";"bswap64";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"secp256k1_decompress_r";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_sub"].
Definition YfnW:=map strlit YfnV.
Definition YfnX f:=existsb(fun k=>bool_decide(k=f))YfnW.
Definition YfnY f:=bool_decide(f=strlit "u256_mulmod") ||bool_decide(f=strlit "u256_to_be32").
Definition YfnZ f(xs:list(exp 64)):=if bool_decide(f=strlit "u256_mulmod")then Some[]else wreq1 f xs.
Definition Yfna f:=gspec f.
Definition Yfnb:=Yi guestFn_secp256k1_recover.
Definition Yfnc:=fcheck YfnY YfnZ Yfna YfnX[].
Definition Yfnd:=YfnW++map strlit["u256_to_be32";"st_be32";"st_be64";"u256_mulmod";"u256_mul_full";"u256_to_digits";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"mul64x64";"nlz32";"u256_divmod";"u256_mod";"udivmod"].
Definition Yfne f:=existsb(fun k=>bool_decide(k=f))Yfnd.
Definition ev_store(p:prog 64):=match p with Store de _=>match Yju de with Some _=>true|_=>false end|_=>false end.
Example curve_rooms_checked:chk YfnY YfnZ Yfna YfnX[] [] [(strlit "out",64)] []Yfnb=true/\
forallb Yfnc YfnW=true/\
excludes_site ev_store Yfne Yfnb=true/\forallb(YaG ev_store Yfne)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yfnf {F}(en:state 64 F)addr:=forall p s xs b ls rt,reached Yfnb en p s ->YN p(strlit "u256_mulmod")xs ->QJ.entry_call s(strlit "u256_mulmod")xs b ls rt ->Ye0 b(set_locals ls(dec_clock s))addr.
Local Opaque fcheck Yh guestAst.
Theorem Yfng {F}(en:state 64 F)out addr:code en=Yh ->Ya en(strlit "out")out ->w2n out+64<=scratchStart ->scratchStart<=w2n addr ->
(forall y sh xs tl s,reached Yfnb en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->Yfnf en addr ->Ye0 Yfnb en addr.
Proof.
intros C O Room High Alloc Mul;destruct curve_rooms_checked as(Root&All&Ex&Cl).
apply(YfW7 YfnY YfnZ Yfna YfnX Yfnb en[(strlit "out",64)]addr C Root).
- intros f Good. unfold YfnX in Good. apply existsb_exists in Good as(k&K&Eq). apply bool_decide_spec in Eq;subst k. exact((proj1(forallb_forall Yfnc YfnW))All f K).
- intros x c p[Eq|[]]V;injection Eq as<- <-;unfold Ya in O;rewrite O in V;injection V as<-;exact Room.
- exact Alloc.
- intros de dv u At;pose proof(YaU ev_store Yfne Cl _ _ _ _ C Ex At)as No;cbn[ev_store]in No;destruct(Yju de);[discriminate No|reflexivity].
- intros b0 u p s f xs b ls rt A Here W Enter(rs&Req&Ranges).
pose proof(YjX _ _ _ _ _ _ _ A)as At;pose proof(YP _ _ C _ _ At)as Cs.
apply orb_true_iff in W as[W|W];apply bool_decide_spec in W;subst f;[exact(Mul p s xs b ls rt At Here Enter)|].
destruct xs as[|a[|d[|extra tl]]];cbn[YfnZ wreq1]in Req;try discriminate Req.
injection Req as<-.
assert(Fn:FLOOKUP Yh(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yi guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
destruct(Ydl s _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(w&_&Ew&_).
exact(YfW8 s _ b ls rt addr Cs Enter d w eq_refl Ew(Ranges d 32 w(or_introl eq_refl)Ew)High).
- exact High.
Qed.
End QbJE.
Module QbJF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw.
Definition no_byte p:=match p:prog 64 with StoreByte _ _=>false|_=>true end.
Lemma Yfnh {F}(en u:state 64 F)root de dv:lreach root en(StoreByte de dv)u ->forallb no_byte(subs root)=true ->False.
Proof. intros L Check;pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad. Qed.
Ltac byte_next P L:=let P' :=fresh "P" in let L':=fresh "L" in
lazymatch type of L with|lreach(DecCall _ _ _ _ _)_ _ _=>destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & ? & ? & ? & ? &_&_&_&P' &L')];[discriminate Bad|]
|lreach(Dec _ _ _ _)_ _ _=>destruct(tdecl _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? &_&P' &L')];[discriminate Bad|]
|lreach(Seq _ _)_ _ _=>destruct(tseq _ _ _ _ _ _ _ P L)as[[Bad _]|[Left|(? &_&P' &L')]];
[discriminate Bad|exfalso;exact(Yfnh _ _ _ _ _ Left eq_refl)|]end;clear P L;rename P' into P;rename L' into L.
Lemma Yfni {F}(s z:state 64 F)xs b ls rt val:code s=Yh ->QJ.entry_call s(strlit "rlp_list_header_len")xs b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->exists n,1<=n<=9/\val=ValWord(n2w n).
Proof.
intros C E Run;pose proof(QuQ.entry_sok s _ xs b ls rt C E)as Sh.
destruct(Sh(strlit "payload_len")One ltac:(vm_compute;reflexivity))as(v&Lv&Sv).
destruct(YeSX _ Sv)as[len ->].
assert(Fn:FLOOKUP Yh(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yi guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
pose proof E as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(YbEk(set_locals ls(dec_clock s))z len val C Lv Run).
Qed.
Theorem Yfnj input ctxt s0 k en u de dv dst addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YKq en ->lreach YKq en(StoreByte de dv)u ->eval u de=Some(ValWord dst) ->scratchStart<=w2n addr ->addr<>byte_align dst.
Proof.
intros D start Origin L Dest High.
assert(C:code en=Yh)by exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
pose proof(lreach_sub _ _ _ _ L)as Full.
pose proof(SiteTracker.lr0 YKq en)as P.
unfold YKq,Yi in L;cbn[guestFn_recover_authority body]in L.
match type of L with lreach ?bd _ _ _=>change(lreach YKq en bd en)in P end.
do 11 byte_next P L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b&ls&rt&val&z&Entry&Alloc&Sh&Got&Tail)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(pre:=st)in*end.
pose proof(Yc2 _ _ _ _ C P)as Cp.
destruct(Ydcu input ctxt s0 k _ _ _ _ pre D(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ P)))as(hp&Ptr&Low&Ceiling&Al).
destruct(Yo3 pre _ _ b ls rt _ _ _[ValWord(n2w 128)]Cp Yew Entry eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z(n2w 128)val Cp eq_refl Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(Yo pre base)in Hp;unfold Yo in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 128:word 64))with 128 in Room.
set(sbuf:=set_var(strlit "buf")_ _)in Got,Tail.
assert(Buf:Ya sbuf(strlit "buf")hp)by(unfold Ya;apply YnN).
clear P L;rename Tail into L.
lazymatch type of L with lreach ?rest _ _ _=>pose proof(SiteTracker.lr0 rest sbuf)as P end.
repeat lazymatch type of L with|lreach(DecCall _ _(strlit "rlp_list_header_len")_ _)_ _ _=>fail|_=>byte_next P L end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(hd&env&sh&v&last&E&Run&_&Ph&Lh)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(prior:=st)in*end.
assert(B:Ya prior(strlit "buf")hp)by(unfold Ya;lazymatch type of P with lreach ?root ?e _ _=>rewrite(YiR(strlit "buf")root e _ _ eq_refl P)end;exact Buf).
pose proof(Yc2 _ _ _ _(Yc2 _ _ _ _ C Got)P)as Ch.
destruct(Yfni prior last _ hd env sh v Ch E Run)as(n&Bound& ->).
set(after:=set_var(strlit "hl")_ _)in Ph,Lh.
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Lh)as[[Bad _]|(ptr&Eval&Ps&Rest)];[discriminate Bad|].
assert(Hb:Ya after(strlit "buf")hp)by(unfold Ya,after;rewrite YkR by discriminate;exact B).
assert(Hn:Ya after(strlit "hl")(n2w n))by(unfold Ya;apply YnN).
cbn[eval extra.OPT_MMAP]in Eval;rewrite Hb,Hn in Eval;cbn in Eval;injection Eval as<-.
lazymatch type of Rest with lreach _ ?st _ _=>set(at_start:=st)in*end.
lazymatch type of Rest with lreach ?root ?e _ _=>pose proof(YiR(strlit "start")root e _ _ eq_refl Rest)as Keep end.
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs YKq)))by(apply filter_In;split;[exact Full|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op Galette.cakeml.compiler.encoders.asm.asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as<- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Keep in Dest;unfold at_start in Dest;rewrite YnN in Dest;cbn in Dest;injection Dest as<-.
intro Eq;subst addr.
match type of High with _<=w2n(byte_align ?x)=>pose proof(YeQV x)as Align end.
change(w2n Yz)with scratchStart in Limit.
change(dimword 64)with 18446744073709551616 in*.
change scratchStart with 2952790016 in*.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Add:w2n(hp+n2w 10)%w=w2n hp+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n(hp+n2w 10-n2w n)%w=w2n hp+10-n)by(rewrite YeVW by(rewrite Add,Nval;lia);rewrite Add,Nval;reflexivity).
assert(Bv:w2n(hp+n2w 10-n2w n-n2w 1)%w=w2n hp+10-n-1).
{ rewrite YeVW by(change(w2n(n2w 1:word 64))with 1;lia);rewrite A;reflexivity. }
replace(n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)in Align,High by reflexivity.
rewrite Bv in Align;lia.
Qed.
End QbJF.
Module QbJG.
Import alist.
Import QiF QbB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qc5 QU QN QT QXr QXq QPU Qfu QF1 QbJ Qd0 Qeq.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Yfnk {F} (s z t:state 64 F)buf p k:Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros B P A;split;[|exact(proj1(YbEe s z t p k P A))].
destruct(YcY _ _ _ _ A)as(v&_& ->).
unfold Ya;rewrite Yti,YkR by discriminate;exact B.
Qed.
Lemma Yfnl {F} (s u t:state 64 F)buf p src:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->w2n p+56<=dimword 64 ->evaluate(YNk(strlit "rlp_encode_bytes")[loc "p";src;panLang.Const(n2w 20)],s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists k,1<=k<=21/\Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(YbEd _ _ _ _ E)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEJ entry z p(n2w 20)val C D N ltac:(change(20<=55);lia)Fit Run)as(k&Bound& -> &_).
exists k;split;[exact Bound|eapply Yfnk;eassumption].
Qed.
Lemma Yfnm {F} (s u t:state 64 F)buf p src:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->evaluate(YNk(strlit "rlp_encode_word")[loc "p";src],s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists k,1<=k<=9/\Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(YbEd _ _ _ _ E)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Acc in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Acc as(_&Rel);apply bool_decide_spec in Rel.
assert(Sh:shape_of sv=One)by(exact(eq_sym(YdjR _ _ 1%nat _ _ Rel eq_refl eq_refl))).
destruct(Yfh _ Sh)as(w& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDn entry z p w val C D W Fit Run)as(k&Bound& -> &_).
exists k;split;[exact Bound|eapply Yfnk;eassumption].
Qed.
End QbJG.
Module QbJH.
Import lemmas.
Import extra.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbJF QDC Qao QDb QbJG SiteTracker Qd0 Qc5 QXr QXq QU Qhv QZ QE5 Qeq QN QT Qab QQ QayB QBu QbE0.
Import finite_map.
Open Scope N_scope.
Local Opaque evaluate Yh.
Ltac next_hash_seq P R Here result:=let Left:=fresh "Left" in let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(? &result&P' &R')]];
[notsite Here|exfalso;pose proof(YfF _ _ _ _ _ _ Left Here)as Impossible;exact Impossible|];clear P R;rename P' into P;rename R' into R.
Theorem Yfnn {F}(en u:state 64 F)q args:code en=Yh ->
(forall y sh xs tl s,lreach YKq en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach YKq en q u ->YN q(strlit "keccak256")args ->
(exists payload,Ya u(strlit "payload")payload/\w2n payload<=63) /\
(exists h,Ya u(strlit "hl")(n2w h) /\1<=h<=9).
Proof.
intros C HA R Here.
pose proof(SiteTracker.lr0 YKq en)as P.
unfold YKq,Yi in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach YKq en bd en)in P end.
do 14 adv P R Here.
next_hash_seq P R Here Init.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes.
destruct(YfWu en _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_&buf&p&off&B&Pc&Fit&Offset&Small).
pose proof(Yc2 _ _ _ _ C P)as Cb.
next_hash_seq P R Here CallB.
next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit.
destruct(Yfnl _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&B1&P1).
pose proof(Yc2 _ _ _ _ C P)as Cw.
next_hash_seq P R Here CallW.
next_hash_seq P R Here AdvW.
assert(S1:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(Yfnm _ _ _ buf _ _ Cw B1 P1 ltac:(change(dimword 64)with 18446744073709551616;lia)CallW AdvW)as(j&J&B2&P2).
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(payloadv&V&PP&RR)];[notsite Here|].
destruct(YdIe _ _ _ _ V)as(p2&b10&Ep&Eb& ->).
destruct(YIw _ _ _ _ Eb)as(bufv&ten&Ebuf&Eten&Sum);injection Sum as ->.
cbn[eval]in Ep,Ebuf,Eten;rewrite P2 in Ep;rewrite B2 in Ebuf;injection Ep as<-;injection Ebuf as<-;injection Eten as<-.
split.
2:{ destruct(tdec _ _ _ _ _ _ _ _ _ _ PP RR)as[(-> &_)|(hdr&hls&hrt&hv&hz&He&Hr&_&HP&HR)];[notsite Here|].
destruct(Yfni _ hz _ hdr hls hrt hv(Yc2 _ _ _ _ C PP)He Hr)as(h&Bound& ->).
exists h;split;[|exact Bound]. unfold Ya.
lazymatch type of HR with lreach ?root ?s _ _=>rewrite(YiR(strlit "hl")root s _ _ eq_refl HR)end;apply Yrs. }
eexists;split.
- unfold Ya;lazymatch type of RR with lreach ?root ?s _ _=>rewrite(YiR(strlit "payload")root s _ _ eq_refl RR)end;apply YnN.
- assert(S2:w2n(p+n2w k+n2w j)%w=w2n(p+n2w k)%w+j)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B10:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite YeVW by lia;lia.
Qed.
Theorem Yfno {F}(en u:state 64 F)q args a n out:code en=Yh ->
(forall y sh xs tl s,lreach YKq en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach YKq en q u ->YN q(strlit "keccak256")args ->extra.OPT_MMAP(eval u)args=Some[ValWord a;ValWord n;ValWord out] ->w2n n<=73.
Proof.
intros C HA R Here Av.
destruct(Yfnn en u q args C HA R Here)as[(pay&Pay&S) (h&Hl&H)].
pose proof(YfF _ _ _ _ _ _ R Here)as I.
change(In args[[Op asm.Sub[loc "start";panLang.Const(n2w 1)];Op asm.Add[loc "payload";loc "hl";panLang.Const(n2w 1)];loc "h"];
[loc "pt";panLang.Const(n2w 64);loc "h"]])in I.
destruct I as[<-|[<-|[]]];destruct(mmap3 _ _ _ _ _ _ _ Av)as(_&Len&_).
- cbn[eval loc extra.OPT_MMAP]in Len;rewrite Pay,Hl in Len;injection Len as<-.
change(w2n(pay+(n2w h+(n2w 1+n2w 0)))%w<=73).
rewrite(proj1 WORD_ADD_0).
assert(B:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Yq;change(dimword 64)with 18446744073709551616 in*;rewrite ?Yq,?B;try lia;change(dimword 64)with 18446744073709551616;lia.
- cbn[eval]in Len;injection Len as<-;vm_compute;discriminate.
Qed.
End QbJH.
Module QbJI.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbJH QbJF QbJG QDb QDC Qao SiteTracker Qd0 QU Qhv QZ QE5 Qeq QN QT QBu QbE0.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yfnp {F}(en:state 64 F):=forall y sh xs tl s,lreach YKq en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Ltac to_address C HA R Here P buf p off B Pc Fit Offset OffBound:=lazymatch type of R with lreach YKq ?en _ _=>pose proof(SiteTracker.lr0 YKq en)as P end;unfold YKq,Yi in R;cbn[guestFn_recover_authority body]in R;lazymatch type of R with lreach ?bd ?en _ _=>change(lreach YKq en bd en)in P end;do 14 adv P R Here;let Init:=fresh in next_hash_seq P R Here Init;let Bytes:=fresh in pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes;destruct(YfWu _ _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_&buf&p&off&B&Pc&Fit&Offset&Small).
Theorem nonce_destination {F}(en st:state 64 F)q xs dst nonce:code en=Yh ->Yfnp en ->lreach YKq en q st ->YN q(strlit "rlp_encode_word")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(Yc2 _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(Yfnl _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&_&P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(YfF _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YFC in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with Ya ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;destruct(eval _ _)in Av;[injection Av as<- _|discriminate Av].
rewrite Yq;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yfnq {F}(en st:state 64 F)q xs dst payload:code en=Yh ->Yfnp en ->lreach YKq en q st ->YN q(strlit "rlp_encode_list_header")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord payload] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
lazymatch type of R with lreach ?root ?e _ _=>pose proof(SiteTracker.lr0 root e)as Loc end.
do 4(let I:=fresh in next_hash_seq Loc R Here I).
destruct(tdecl _ _ _ _ _ _ _ _ _ Loc R)as[(-> &_)|(pay&_&Pp&Rp)];[notsite Here|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pp Rp)as[(-> &_)|(hd&env&sh&hv&hz&Entry&Run&_&Ph&Rh)];[notsite Here|].
destruct(Yfni _ hz _ hd env sh hv(Yc2 _ _ _ _(Yc2 _ _ _ _ C P)Pp)Entry Run)as(h&Bound& ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Rh)as[(-> &_)|(ptr&Value&Ps&Rest)];[notsite Here|].
lazymatch type of Ph with lreach ?root ?e _ ?prior=>assert(Bh:Ya prior(strlit "buf")buf)by(unfold Ya;rewrite(YiR(strlit "buf")root e _ _ eq_refl Ph);exact B)end.
destruct(YdIe _ _ _ _ Value)as(b10&hword&E10&Eh& ->).
destruct(YIw _ _ _ _ E10)as(bv&ten&Eb&Et&Sum);injection Sum as ->.
cbn[eval]in Eb,Et,Eh;rewrite Bh in Eb;rewrite Yrs in Eh;injection Eb as<-;injection Et as<-;injection Eh as<-.
destruct(tseq _ _ _ _ _ _ _ Ps Rest)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(YfF _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YFC in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP eval]in Av;rewrite YnN in Av;destruct(FLOOKUP _ _)in Av;[injection Av as<- _|discriminate Av].
change scratchStart with 2952790016 in Fit|-*.
assert(HeaderWidth:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(BufferOffset:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite YeVW by lia;lia.
Qed.
End QbJI.
Module QbJJ.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QbJD QbJE QbJH QbJI QG QNw QN QT QJ Qaf Qaa Qao Qad SiteTracker QDb QDC Qeq Qd0 QU QyG Qnq QbX Qaw.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Yfnr {F}(en st:state 64 F)q xs b ls rt:code en=Yh ->Yfnp en ->lreach YKq en q st ->YN q(strlit "secp256k1_recover")xs ->QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->b=Yfnb/\exists out,Ya(set_locals ls(dec_clock st))(strlit "out")out/\w2n out+64<=scratchStart.
Proof.
intros C HA R Here Entry;pose proof(Yc2 _ _ _ _ C R)as Cs.
pose proof(SiteTracker.lr0 YKq en)as P.
unfold YKq,Yi in R;cbn[guestFn_recover_authority body]in R.
lazymatch type of R with lreach ?bd _ _ _=>change(lreach YKq en bd en)in P end.
repeat lazymatch type of R with|lreach(DecCall(strlit "pt")_ _ _ _)_ _ _=>fail|lreach(Seq _ _)_ _ _=>let E:=fresh in next_hash_seq P R Here E|_=>adv P R Here end.
destruct(HA _ _ _ _ _ P)as(hp&Ptr&Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(ba&la&ra&av&az&Ea&Alloc&_&P1&R1)];[notsite Here|].
pose proof(Yc2 _ _ _ _ C P)as Ca.
destruct(Yo3 _ _ _ ba la ra _ _ _[ValWord(n2w 64)]Ca Yew Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(YdU s0 az(n2w 64)av Ca
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(w2n Yz)with scratchStart in Room,Limit;lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 64:word 64))with 64 in Room.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & ->)|(bb&lb&rb&vb&zb&_&_&_&_&Rest)].
2:{ pose proof(YfF _ _ _ _ _ _ Rest Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_<-].
assert(Fn:FLOOKUP Yh(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Yfnb,One)))by(vm_compute;reflexivity).
destruct(Ydl _ _ _ b ls rt _ _ _ 4%nat _ _ Cs Entry Fn eq_refl eq_refl)as(out& -> &E&Out).
cbn[eval]in E;rewrite Yrs in E;injection E as<-;split;[reflexivity|exists hp;split;[exact Out|lia]].
Qed.
Theorem Yfns input ctxt s0 k en st p xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YKq en ->code en=Yh ->Yfnp en ->lreach YKq en p st ->YN p(strlit "secp256k1_recover")xs ->QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->scratchStart<=w2n addr ->Ye0 b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C HA Lex Here Entry High.
destruct(Yfnr en st p xs b ls rt C HA Lex Here Entry)as(-> &out&O&Room).
refine(Yfng _ out addr _ O Room High _ _).
- exact(Yc2 _ _ _ _ C Lex).
- intros y sh args tl u Alloc.
pose proof(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))as At.
pose proof(YRW _ _ _ _ _ _ _ _ _ At Here Entry _ _ Alloc)as Site.
destruct(Ydcu input ctxt s0 k _ _ _ _ u D Site)as(hp&Ptr&_&Low&_);exists hp;auto.
- intros mp ms mx mb ml mr Within Call Enter.
pose proof(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))as At.
exact(YfnU input ctxt s0 k mp ms mx mb ml mr addr D(YRW _ _ _ _ _ _ _ _ _ At Here Entry _ _ Within)Call Enter High).
Qed.
End QbJJ.
Module QbJK.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qam Qc5 Qua QN QT QU QbEA QaCv QbX Qci QDC QDb SiteTracker Qjq QE5 Qao QJ Qd0 Qeq Qhv QQ QYa.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma scalar_store {F}(en st:state 64 F)out de dv d:code en=Yh ->Ya en(strlit "out")out ->lreach YbE4 en(StoreByte de dv)st ->eval st de=Some(ValWord d) ->w2n out+32<=dimword 64 ->w2n d<w2n out+32.
Proof.
intros C O L Dest Fit.
assert(Os:Ya st(strlit "out")out)by(unfold Ya;rewrite(YiR(strlit "out")YbE4 en _ _ eq_refl L);exact O).
pose proof(SiteTracker.lr0 YbE4 en)as P.
unfold YbE4,Yi in L;cbn[guestFn_u256_to_be_min body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b&ls&rt&val&z&Entry&Run&_&P1&R1)];[discriminate Bad|].
assert(Fn:FLOOKUP Yh(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YbE3(set_locals ls(dec_clock en))z val C Run)as(n& -> &Small).
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[[Bad _]|(i0&_&P2&R2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ P2 R2)as[[Bad _]|[Left|(w&_&_&Right)]];[discriminate Bad| |].
2:{ pose proof(Qci.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(YeQK _ _ _ _ _ Left)as(head&Wi& [[Bad _]|(g&G&Nz&_&Body)]);[discriminate Bad|].
assert(Ln:Ya head(strlit "len")n).
{ unfold Ya;rewrite(YeVX _ YbE5 _ _(strlit "len")eq_refl Wi);rewrite Yti by discriminate;apply Yrs. }
cbn[eval]in G;rewrite Ln in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[idx]| |]|]eqn:I in G;try discriminate G.
injection G as<-;cbn[asm.word_cmp]in Nz;destruct(word_lo idx n)eqn:Less;[|contradiction Nz;reflexivity].
apply WORD_LO in Less.
lazymatch type of Body with lreach ?p ?s _ _=>pose proof(SiteTracker.lr0 p s)as B end.
destruct(tdecl _ _ _ _ _ _ _ _ _ B Body)as[[Bad _]|(pos&_&B1&L1)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ B1 L1)as[[Bad _]|(hd&env&sh&v&last&_&_&_&B2&L2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ B2 L2)as[[Bad _]|[Leaf|(s3&_&_&Right)]];[discriminate Bad| |].
2:{ pose proof(Qci.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_first _ _ _ _ Leaf)as[(Eq& ->)|(p&s&Edge&_)];[injection Eq as -> ->|inversion Edge].
destruct(YIw _ _ _ _ Dest)as(a&j&Ea&Ej&Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Os in Ea;injection Ea as<-;rewrite YkR,Yti in Ej by discriminate;change(FLOOKUP(locals head)(strlit "i")=Some(ValWord j))in Ej;rewrite I in Ej;injection Ej as<-.
rewrite wadd;lia.
Qed.
Theorem YbWa {F}(en:state 64 F)out addr:code en=Yh ->Ya en(strlit "out")out ->w2n out+32<=w2n addr ->Ye0 YbE4 en addr.
Proof.
intros C O After;apply YbeE;intros q st Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YbE4)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(Qci.lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+intros d Dest;pose proof(scalar_store en st out _ _ d C O L Dest ltac:(pose proof(w2n_lt addr);lia)).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n d/8*8)in Eq;lia.
- assert(Check:forallb(checked_writer_sites(fun _=>false)(fun _ _=>true)5 p)(callees YbE4)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check f(YKc _ _ _ _(Qci.lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(YfXR(fun _=>false)(fun _ _=>true)YbE4 en addr C ltac:(intros;discriminate)5 p s f xs b ls rt(Yac _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbJK.
Module QbJL.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QPU QaCv Qa0 QZ QbX QJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Yfnt {F}(en:state 64 F)dst len addr:Ya en(strlit "dst")dst ->Ya en(strlit "n")len ->w2n len<=55 ->w2n dst<w2n addr ->YLD addr(Yi guestFn_rlp_write_header)en.
Proof.
intros D Len Small After.
unfold Yi;cbn[guestFn_rlp_write_header body];apply Y6p.
- apply YbeF.
+apply Y6p.
*apply Y0s;[|intros q t Step;inversion Step].
intros actual Dest;cbn[eval]in Dest;rewrite D in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
*intros;apply Y0s;[exact Logic.I|intros q t Step;inversion Step].
+apply Y0s;[exact Logic.I|intros q t Step;inversion Step].
- intros u E;exfalso.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55<? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(Ya3 _ _ _ _ E)as(z&_&Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
Qed.
End QbJL.
Module QbJM.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qci Qc5 QPU QbJL QN QT QU QJ Qao SiteTracker Qd0 Qhv QDC Qeq QZ QbE0 QbX QaCv QwQ QbEA QayB.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma Yfnu {F}(s:state 64 F)dst len b ls rt:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->entry_call s(strlit "rlp_write_header")[loc "dst";panLang.Const(n2w 128);loc "n"]b ls rt ->b=Yi guestFn_rlp_write_header/\Ya(set_locals ls(dec_clock s))(strlit "dst")dst/\
Ya(set_locals ls(dec_clock s))(strlit "n")len.
Proof.
intros C D N Entry.
assert(Fn:FLOOKUP Yh(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yi guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
destruct(Yo3 s _ _ b ls rt _ _ _[ValWord dst;ValWord(n2w 128);ValWord len]C Fn Entry
ltac:(cbn[OPT_MMAP eval loc];rewrite D,N;reflexivity))as(-> & ->).
split;[reflexivity|split];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yfnv {F}(en:state 64 F)dst len addr:code en=Yh ->Ya en(strlit "dst")dst ->Ya en(strlit "n")len ->w2n len<=55 ->w2n dst+1+w2n len<=w2n addr ->Ye0 YMC en addr.
Proof.
intros C D N Small Room.
assert(Keep:forall p s,lreach YMC en p s ->Ya s(strlit "dst")dst/\Ya s(strlit "n")len).
{ intros p s R;split;unfold Ya;[rewrite(YiR(strlit "dst")YMC en p s eq_refl R);exact D|rewrite(YiR(strlit "n")YMC en p s eq_refl R);exact N]. }
apply YbeE;intros q u Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- pose proof(lreach_sub _ _ _ _ L)as Sub;destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YMC)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ Sub)as Bad;discriminate Bad.
+assert(I:In(StoreByte e e0)(filter(fun x=>match x with StoreByte _ _=>true|_=>false end)(subs YMC)))by(apply filter_In;auto).
change(In(StoreByte e e0)[StoreByte(loc "dst")(loc "b")])in I;destruct I as[Eq|[]];injection Eq as<- <-.
intros d E;cbn[eval loc]in E;rewrite(proj1(Keep _ _ L))in E;injection E as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
- pose proof(SiteTracker.lr0 YMC en)as P.
unfold YMC,Yi in Lex;cbn[guestFn_rlp_encode_bytes body]in Lex.
destruct(tseq _ _ _ _ _ _ _ P Lex)as[(-> &_)|[Left|(m&_&Pm&Rm)]];[notsite Here| |].
{ pose proof(YKc _ _ _ _(lreach_sub _ _ _ _ Left)Here)as Bad;exact(False_ind _ Bad). }
destruct(Keep _ _ Pm)as(Dm&Nm);pose proof(Yc2 _ _ _ _ C Pm)as Cm.
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pm Rm)as[(-> & ->)|(hd&env&sh&v&z&He&Run&_&Pb&Rb)].
+destruct Here as[<- <-];destruct(Yfnu m dst len b ls rt Cm Dm Nm Entry)as(-> &Db&Nb).
exact(Yfnt _ dst len addr Db Nb Small ltac:(lia)_ _ Path).
+destruct(Yfnu m dst len hd env sh Cm Dm Nm He)as(-> &Dh&Nh).
destruct(YbED _ z dst len v Dh Nh Small Run)as(-> &_).
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Left|(w&_&_&Right)]];[notsite Here| |].
2:{ pose proof(YKc _ _ _ _(lreach_sub _ _ _ _ Right)Here)as Bad;exact(False_ind _ Bad). }
apply YFC in Left;destruct Left as(-> & ->);destruct Here as[<- <-].
pose proof Entry as(vs&Av&_).
assert(Fn:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
destruct(QbE0.entry3 _ _ _ _ _ _ _ vs b ls rt(Yc2 _ _ _ _ C Pb)Fn Av Entry)as(d&src&n& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ad&_&An).
destruct(YIw _ _ _ _ Ad)as(a&h&Ea&Eh&Sum);injection Sum as ->.
cbn[eval]in Ea,Eh,An;rewrite YkR in Ea,An by discriminate;rewrite Dm in Ea;rewrite Nm in An;rewrite Yrs in Eh;injection Ea as<-;injection An as<-;injection Eh as<-.
lazymatch type of Path with reached _ ?s0 _ _=>set(copy:=s0)in*end.
assert(Dc:Ya copy(strlit "dst")(dst+n2w 1)%w)by(unfold copy,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:Ya copy(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;unfold copy,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(w2n_lt addr)as Limit.
pose proof(YbeM copy _(w2n len)addr Dc Nc ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Yq by lia;lia))as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbJM.
Module QbJN.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QDb QbJK QbJM QPU Qua Qnq Qc5 QN QT QU QbEA QaCv QbX Qci QDC SiteTracker Qao QJ Qd0 Qeq Qad Qaw Qam QYa QbE0.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yfnw:=Yi guestFn_rlp_put_u256.
Definition Yfnx {F}(en:state 64 F):=forall y sh xs tl s,lreach Yfnw en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma Yfny {F}(en st:state 64 F)dst addr q f xs b ls rt:code en=Yh ->Ya en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->Yfnx en ->lreach Yfnw en q st ->YN q f xs ->QJ.entry_call st f xs b ls rt ->
(f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes") ->Ye0 b(set_locals ls(dec_clock st))addr.
Proof.
intros C D Fit High HA L Here Enter Kind.
pose proof(Yc2 _ _ _ _ C L)as Cs.
assert(Ds:Ya st(strlit "dst")dst)by(unfold Ya;rewrite(YiR(strlit "dst")Yfnw en _ _ eq_refl L);exact D).
pose proof(SiteTracker.lr0 Yfnw en)as P.
unfold Yfnw,Yi in L;cbn[guestFn_rlp_put_u256 body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[(-> &_)|(bm&lm&rm&mv&mz&_&_&_&P1&R1)];
[destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
destruct(HA _ _ _ _ _ P1)as(hp&Ptr&Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> &_)|(ba&la&ra&av&az&Ea&Alloc&_&P2&R2)];
[destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
pose proof(Yc2 _ _ _ _ C P1)as Ca.
destruct(Yo3 _ _ _ ba la ra _ _ _[ValWord(n2w 32)]Ca Yew Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(YdU s0 az(n2w 32)av Ca
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(w2n Yz)with scratchStart in Room,Limit;lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 32:word 64))with 32 in Room.
assert(Fn:FLOOKUP Yh(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(YbE4,One)))by(vm_compute;reflexivity).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & ->)|(bt&lt0&rt0&nv&nz&Et&Run&_&P3&R3)].
- destruct Here as[<- <-];destruct(Ydl _ _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(out& -> &E&Out).
cbn[eval]in E;rewrite Yrs in E;injection E as<-.
apply(YbWa _ hp addr);[exact Cs|exact Out|lia].
- pose proof(Yc2 _ _ _ _ C P2)as Ct;pose proof Et as(vs&Av&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Ct Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s0)=_=>destruct(YfWo s0 nz nv Ct Run)as(n& -> &Small)end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> & ->)|(bb&lb&rb&vb&zb&_&_&_&_&Rest)].
2:{ pose proof(YKc _ _ _ _(Qci.lreach_sub _ _ _ _ Rest)Here)as Bad;destruct Kind as[->| ->];cbn in Bad;destruct Bad as[Bad|[]];discriminate Bad. }
destruct Here as[<- <-];pose proof Enter as(vs2&Av2&_).
assert(Fb:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
destruct(QbE0.entry3 _ _ _ _ _ _ _ vs2 b ls rt Cs Fb Av2 Enter)as(d&src&k& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av2)as(Ed&_&Ek).
cbn[eval]in Ed,Ek;rewrite Ds in Ed;rewrite Yrs in Ek;injection Ed as<-;injection Ek as<-.
apply(Yfnv _ dst n addr);[exact Cs| | |lia|lia];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yfnz {F}(en:state 64 F)dst addr:code en=Yh ->Ya en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->Yfnx en ->Ye0 Yfnw en addr.
Proof.
intros C D Fit High HA;apply YbeE;intros q u Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- assert(Check:forallb(fun x=>match x with Store _ _|StoreByte _ _=>false|_=>true end)(subs Yfnw)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(Qci.lreach_sub _ _ _ _ L))as Ok;destruct q;try exact Logic.I;discriminate Ok.
- assert(Check:forallb(fun f=>bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes") ||checked_writer_sites(fun _=>false)(fun _ _=>true)6 p f)(callees Yfnw)=true)by(vm_compute;reflexivity).
pose proof((proj1(forallb_forall _ _))Check f(YKc _ _ _ _(Qci.lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:Ye0 b(set_locals ls(dec_clock s))addr).
{ destruct Mark as[Kind|Read].
- apply(Yfny en s dst addr p f xs b ls rt C D Fit High HA Lex Here Entry);destruct Kind as[K|K];apply bool_decide_spec in K;auto.
- exact(YfXR(fun _=>false)(fun _ _=>true)Yfnw en addr C ltac:(intros;discriminate)6 p s f xs b ls rt(Yac _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbJN.
Module QbJO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa7k QaCv QJ Qbj QU QT QN Qa0 QBw QbJ Qy2 Qd0 Qhv QZ QbX QE5.
Open Scope N_scope.
Local Opaque evaluate Yh.
Ltac plain:=apply Y0s;[exact Logic.I|intros child child_state Edge0;inversion Edge0].
Lemma Yfo0 {F}(s:state 64 F)dst i size addr:Ya s(strlit "dst")dst ->Ya s YbDM i ->0<w2n i<=size ->w2n dst+size<=w2n addr ->YLD addr YbDN s.
Proof.
intros D I Range After;apply Y6p;[plain|];intros mid Down.
destruct(YcY _ _ _ _ Down)as(v&V& ->).
cbn[eval OPT_MMAP]in V;rewrite I in V;injection V as<-.
apply Y6p;[|intros;plain].
apply Y0s;[|intros child child_state Edge0;inversion Edge0];intros d E.
destruct(YIw _ _ _ _ E)as(a&j&Ea&Ej&Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Yti in Ea by discriminate;rewrite D in Ea;rewrite YnN in Ej;injection Ea as<-;injection Ej as<-.
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite YeVW;change(w2n(n2w 1:word 64))with 1;lia).
assert(B:w2n(dst+(i-n2w 1))%w<w2n addr)by(rewrite wadd;pose proof(w2n_lt addr);lia).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+(i-n2w 1))%w/8*8)in Eq;lia.
Qed.
Lemma loop_writes {F} dst size addr:w2n dst+size<=w2n addr ->forall(s:state 64 F)i,Ya s(strlit "dst")dst ->Ya s YbDM i ->w2n i<=size ->YLD addr(While(positive_guard YbDM)YbDN)s.
Proof.
intros After s i;remember(w2n i)as rank eqn:Rank;revert s i Rank.
induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s i ->D I Bound q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
assert(Go:forall w,eval s(positive_guard YbDM)=Some(ValWord w) ->w<>n2w 0 ->0<w2n i).
{ intros w G NZ;destruct(Ya7Y _ _ _ G NZ)as(j&J&Pos);unfold Ya in J;rewrite I in J;injection J as<-;exact Pos. }
inversion Edge;subst.
- exact(Yfo0(dec_clock s)dst i size addr D I(conj(Go _ ltac:(eassumption)ltac:(eassumption))Bound)After _ _ More).
- assert(Pos:0<w2n i)by(eapply Go;eassumption).
match goal with Run:evaluate(YbDN,dec_clock s)=(?r,?mid),Allowed:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(YbDN,dec_clock s)=(None,mid))by(destruct Allowed as[->| ->];[exact Run|pose proof(Y01 YbDN eq_refl _ _ _ Run);contradiction])end.
destruct(YbDO(dec_clock s)u dst i size D I(conj Pos Bound)ltac:(pose proof(w2n_lt addr);lia)Done)as(Du&Iu&_).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite YeVW;change(w2n(n2w 1:word 64))with 1;lia).
exact(IH(w2n(i-n2w 1)%w)ltac:(rewrite Pred;lia)_ _ eq_refl Du Iu ltac:(lia)_ _ More).
Qed.
Theorem Yfo1 {F}(s:state 64 F)dst len addr:Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+w2n len<=w2n addr ->YLD addr(Yi guestFn_rlp_put_be)s.
Proof.
intros D N After q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
unfold Yi in Edge;cbn[guestFn_rlp_put_be body]in Edge;inversion Edge;subst.
match goal with V:eval s _=Some _|- _=>cbn[eval]in V;rewrite N in V;injection V as<- end.
lazymatch type of More with reached(Seq ?l ?r) ?st _ _=>refine(Y6p addr l r st _ _ q t More)end.
apply(loop_writes dst(w2n len)addr After _ len);[unfold Ya;rewrite Yti by discriminate;exact D|apply YnN|lia].
intros;plain.
Qed.
End QbJO.
Module QbJP.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc5 QbJO Qfu Qa7k QF1 QaCv QJ Qbj QN QT QU QZ Qd0 Qa0 QbX QbE0 Qeq QdS QYa Qao.
Open Scope N_scope.
Local Opaque evaluate Yh.
Ltac plain_leaf:=apply Y0s;[exact Logic.I|intros edge_p edge_s edge;inversion edge].
Lemma Yfo2 {F}(s:state 64 F)dst addr val:Ya s(strlit "dst")dst ->w2n dst<w2n addr ->YLD addr(StoreByte(loc "dst")val)s.
Proof.
intros D After;apply Y0s;[|intros q t Edge;inversion Edge].
intros d E;cbn[eval loc]in E;rewrite D in E;injection E as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
Qed.
Lemma Yfo3 {F}(s:state 64 F)dst addr guard v tail:Ya s(strlit "dst")dst ->w2n dst<w2n addr ->YLD addr tail s ->YLD addr(Seq(If guard(Seq(StoreByte(loc "dst")v)(panLang.Return(panLang.Const(n2w 1))))Skip)tail)s.
Proof.
intros D After Rest;apply Y6p.
- apply YbeF;[apply Y6p;[exact(Yfo2 s dst addr v D After)|intros;plain_leaf]|plain_leaf].
- intros u E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _).
+destruct(Ya3 _ _ _ _ E)as(z&_&Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
+rewrite evaluate_eqn in E;injection E as<-;exact Rest.
Qed.
Lemma Yfo4 {F} prefix key(s:state 64 F)dst len addr:code s=Yh ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w len) ->len<=8 ->w2n dst+9<=w2n addr ->YLD addr(YbDi prefix key)s.
Proof.
intros C D Ll Bound After;apply Y6p;[apply(Yfo2 _ dst _ _ D);lia|].
intros u Write;pose proof(Yb91 _ _ _ _ Write)as Lu.
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Lu;exact D).
assert(Lu':Ya u(strlit "ll")(n2w len))by(unfold Ya;rewrite Lu;exact Ll).
apply Y6p;[|intros;plain_leaf].
intros q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&state0&Edge&More)];[exact Logic.I|].
unfold YbDh in Edge;inversion Edge;subst.
match goal with Entry:entry_call u _ _ _ _ _|- _=>pose proof Entry as(vs&Av&_);assert(Fn:FLOOKUP Yh(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yi guestFn_rlp_put_be,One)))by(vm_compute;reflexivity);destruct(QbE0.entry3 u _ _ _ _ _ _ vs _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Write)C)Fn Av Entry)as(d&v&n& -> & -> & ->)end.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed&_&En);rewrite(Ybe _ _ _ _ Du)in Ed;injection Ed as<-.
change(eval u(loc "ll")=Some(ValWord(n2w len)))in Lu';rewrite Lu' in En;injection En as<-.
lazymatch type of More with reached _ ?s0 _ _=>set(en:=s0)in*end.
refine(Yfo1 en(dst+n2w 1)%w(n2w len)addr _ _ _ _ _ More).
- unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- pose proof(w2n_lt addr);rewrite Yq by lia;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma Yfo5 {F} prefix key(s:state 64 F)dst w addr:code s=Yh ->Ya s(strlit "dst")dst ->Ya s key w ->w2n dst+9<=w2n addr ->YLD addr(YbDj prefix key)s.
Proof.
intros C D W After q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&state0&Edge&More)];[exact Logic.I|].
unfold YbDj in Edge;inversion Edge;subst.
- match goal with Entry:entry_call s _ _ ?pc ?ls ?rt|- _=>pose proof(YfXR(fun _=>false)(fun _ _=>true)
(YbDj prefix key)s addr C ltac:(intros;discriminate)2(YbDj prefix key)s _ _ pc ls rt(reached_root _ _)(conj eq_refl eq_refl)eq_refl Entry)as Safe end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 Safe _ _ _ d v More)|exact(fun d=>proj2 Safe _ _ _ d More)].
- assert(Fn:FLOOKUP Yh(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yi guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call s _ _ ?pc ?ls ?rt,Run:evaluate(?pc,_)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yo3 s _ _ pc ls rt _ _ _[ValWord w]C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite W;reflexivity))as(-> & ->);lazymatch type of Run with evaluate(_,?en)=_=>destruct(YbDS en z w v
ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Run)as(n& -> &Small)end;assert(Cz:code z=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C)end.
lazymatch type of More with reached _ ?st _ _=>refine(Yfo4 prefix key st dst n addr Cz _ _ Small After q t More)end.
+unfold Ya;rewrite YkR by discriminate;exact D.
+unfold Ya;apply Yrs.
Qed.
Theorem Yfo6 {F}(en:state 64 F)dst w addr:code en=Yh ->Ya en(strlit "dst")dst ->Ya en(strlit "w")w ->w2n dst+9<=w2n addr ->Ye0 Y2C en addr.
Proof.
intros C D W After;apply YbeE;do 2(apply(Yfo3 en dst addr);[exact D|lia|]).
exact(Yfo5(Op asm.Add[panLang.Const(n2w 128);loc "ll"])(strlit "w")en dst w addr C D W After).
Qed.
Theorem header_writes {F}(en:state 64 F)dst n addr:code en=Yh ->Ya en(strlit "dst")dst ->Ya en(strlit "n")n ->w2n dst+9<=w2n addr ->Ye0(Yi guestFn_rlp_write_header)en addr.
Proof.
intros C D N After;apply YbeE;apply(Yfo3 en dst addr);[exact D|lia|].
exact(Yfo5(Op asm.Add[loc "base";panLang.Const(n2w 55);loc "ll"])(strlit "n")en dst n addr C D N After).
Qed.
End QbJP.
Module QbJQ.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbJP QbJI QF1 QDb SiteTracker Qao QJ Qbj QaCv QbX QBu Qeq QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh.
Ltac param_word:=unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Lemma Yfo7 {F}(en:state 64 F)dst n addr:code en=Yh ->Ya en(strlit "dst")dst ->Ya en(strlit "payload_len")n ->w2n dst+9<=w2n addr ->Ye0(Yi guestFn_rlp_encode_list_header)en addr.
Proof.
intros C D N Room;apply YbeE;intros q t At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&x&Edge&More)];[exact Logic.I|].
unfold Yi in Edge;cbn[guestFn_rlp_encode_list_header panLang.body]in Edge;inversion Edge;subst.
assert(Fn:FLOOKUP Yh(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yi guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call en _ _ ?pc ?ls ?rt|- _=>destruct(Yo3 en _ _ pc ls rt _ _ _[ValWord dst;ValWord(n2w 192);ValWord n]C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite D,N;reflexivity))as(-> & ->)end.
lazymatch type of More with reached _ ?s0 _ _=>pose proof(header_writes s0 dst n addr C ltac:(param_word)ltac:(param_word)Room)as S end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v More)|exact(fun d=>proj2 S _ _ _ d More)].
Qed.
Theorem Yfo8 {F}(en st:state 64 F)p f xs b ls rt addr:code en=Yh ->Yfnp en ->lreach YKq en p st ->YN p f xs ->QJ.entry_call st f xs b ls rt ->(f=strlit "rlp_encode_word" \/f=strlit "rlp_encode_list_header") ->scratchStart<=w2n addr ->Ye0 b(set_locals ls(dec_clock st))addr.
Proof.
intros C HA Lex Here Entry Kind High;pose proof(Yc2 _ _ _ _ C Lex)as Cs;pose proof Entry as(vs&Av&_).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
destruct(QBu.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst&w& -> & -> & ->).
pose proof(nonce_destination en st p xs dst w C HA Lex Here Av).
apply(Yfo6 _ dst w addr);[exact Cs|param_word|param_word|lia].
- assert(Fn:FLOOKUP Yh(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yi guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(QBu.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst&n& -> & -> & ->).
pose proof(Yfnq en st p xs dst n C HA Lex Here Av).
apply(Yfo7 _ dst n addr);[exact Cs|param_word|param_word|lia].
Qed.
End QbJQ.
Module QbJR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw.
Import alist.
Import QbJJ QyG QbJN Qnq QbJQ QbJM QPU QbJF QbJH QbEI QbDx QbDw QbEF.
Example recovery_calls_checked:forall p,forallb(fun f=>bool_decide(f=strlit "secp256k1_recover") ||bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||bool_decide(f=strlit "rlp_encode_list_header")) ||bool_decide(f=strlit "rlp_encode_bytes") ||bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f)(callees YKq)=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Lemma Yfo9 {F}(en st:state 64 F)p xs b ls rt addr:code en=Yh ->lreach YKq en p st ->YN p(strlit "rlp_encode_bytes")xs ->QJ.entry_call st(strlit "rlp_encode_bytes")xs b ls rt ->rlp_only st(strlit "rlp_encode_bytes")xs ->scratchStart<=w2n addr ->Ye0 b(set_locals ls(dec_clock st))addr.
Proof.
intros C Lex Here Entry Room High.
pose proof(YfF _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]];pose proof Entry as(vs&Av&_).
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
pose proof(Yc2 _ _ _ _ C Lex)as Cs.
destruct(QbE0.entry3 st _ _ _ _ _ _ vs b ls rt Cs Fn Av Entry)as(dst&src&n& -> & -> & ->).
pose proof(Room eq_refl dst src n Av)as Bound.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(_&_&Len);cbn[eval]in Len;injection Len as<-.
apply(Yfnv _ dst(n2w 20)addr);[exact Cs| | | |].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change(20<=55);lia.
- lia.
Qed.
Lemma YfoA input ctxt s0 k en st p xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YKq en ->code en=Yh ->lreach YKq en p st ->YN p(strlit "rlp_put_u256")xs ->QJ.entry_call st(strlit "rlp_put_u256")xs b ls rt ->YfWs st(strlit "rlp_put_u256")xs ->scratchStart<=w2n addr ->Ye0 b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C Lex Here Entry Room High.
pose proof(YfF _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 0)])]])in I.
destruct I as[<-|[]];pose proof(Yc2 _ _ _ _ C Lex)as Cs.
assert(Fn:FLOOKUP Yh(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Yfnw,One)))by(vm_compute;reflexivity).
destruct(Ydl st _ _ b ls rt _ _ _ 0%nat _ _ Cs Entry Fn eq_refl eq_refl)as(dst& -> &E&Dst).
pose proof Entry as(vs&Av&_);cbn[OPT_MMAP]in Av;rewrite E in Av;destruct(eval st _)as[v|]eqn:V in Av;[injection Av as<-|discriminate Av].
assert(Bound:w2n dst+41<=scratchStart)by(apply(Room eq_refl dst v);cbn[OPT_MMAP];rewrite E,V;reflexivity).
apply(Yfnz _ dst addr);[exact Cs|exact Dst|exact Bound|exact High|].
intros y sh args tl u Alloc.
assert(At:reached QG.entry_call start p st)by(exact(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))).
pose proof(YRW _ _ _ _ _ _ _ _ _ At Here Entry _ _(Yac _ _ _ _ Alloc))as Site.
destruct(Ydcu input ctxt s0 k _ _ _ _ u D Site)as(hp&Ptr&_&Low&_);exists hp;auto.
Qed.
Theorem YfoB input ctxt s0 k en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YKq en ->scratchStart<=w2n addr ->Ye0 YKq en addr.
Proof.
intros D start Origin High.
assert(C:code en=Yh)by exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
assert(HA:forall y sh args tl u,lreach YKq en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=scratchStart).
{ intros y sh args tl at_alloc Alloc.
destruct(Ydcu input ctxt s0 k y sh args tl at_alloc D(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Alloc)))as(hp&Ptr&_&Bound&_).
exists hp;auto. }
apply YbeE;intros q u Visit.
destruct(YfX5 _ _ _ _ Visit)as[L|(p&st&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YKq)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+intros dst Dest;exact(Yfnj input ctxt s0 k en u _ _ dst addr D Origin L Dest High).
- pose proof((proj1(forallb_forall _ _))(recovery_calls_checked p)f(YKc _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:Ye0 b(set_locals ls(dec_clock st))addr).
{ destruct Mark as[[[[[[Writer|Put]|Measured]|Bytes]|Hash]|Copy]|Read].
- apply bool_decide_spec in Writer;subst f;exact(Yfns input ctxt s0 k en st p xs b ls rt addr D Origin C HA Lex Here Entry High).
- apply bool_decide_spec in Put;subst f;exact(YfoA input ctxt s0 k en st p xs b ls rt addr D Origin C Lex Here Entry(proj2(proj2(YfWx en p st _ xs C HA Lex Here)))High).
- apply(Yfo8 en st p f xs b ls rt addr C HA Lex Here Entry);[destruct Measured as[M|M];apply bool_decide_spec in M;auto|exact High].
- apply bool_decide_spec in Bytes;subst f;exact(Yfo9 en st p xs b ls rt addr C Lex Here Entry(YfWv en st p xs C HA Lex Here)High).
- apply bool_decide_spec in Hash;subst f;pose proof Entry as(vs&Av&_).
destruct(QbE0.entry3 st _ _ _ _ _ xs vs b ls rt(Yc2 _ _ _ _ C Lex)k_decls Av Entry)as(a&n&out& -> &_&_).
refine(YfXi input ctxt s0 k p st xs b ls rt addr D(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))Entry _ n out Av eq_refl eq_refl _ _ High).
+pose proof(Yfno en st p xs a n out C HA Lex Here Av);change(dimword 64)with 18446744073709551616;lia.
+destruct(YfWx en p st _ xs C HA Lex Here)as(_& (Hash&_) &_);exact(Hash eq_refl _ _ _ Av).
- apply bool_decide_spec in Copy;subst f.
destruct(YfWx en p st _ xs C HA Lex Here)as(Bulk&_).
exact(YfXZ st xs b ls rt addr(Yc2 _ _ _ _ C Lex)Entry Bulk High).
- exact(YfXR(fun _=>false)(fun _ _=>true)YKq en addr C ltac:(intros;discriminate)12 p st f xs b ls rt(Yac _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbJR.
Module QbJS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18.
Import QbJ8 QbJF.
Definition YfoC(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "hl")&&bool_decide(f=strlit "rlp_list_header_len")|_=>false end.
Definition YfoD(p:prog 64):=match p with StoreByte _ _=>true|Call _ f _=>bool_decide(f=strlit "rlp_encode_list_header")|_=>false end.
Definition YfoE:=match List.find YfoC(subs Ykx)with|Some(DecCall _ _ _ _(Dec _ _ _ tail))=>tail|_=>Skip end.
Definition YfoF:exp 64:=Op asm.Sub[Op asm.Add[Var Local(strlit "buf");Const(n2w 10)];Var Local(strlit "hl")].
Definition Yb6G:=Dec(strlit "start")One YfoF YfoE.
Definition YcUF:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local(strlit "payload")]Yb6G.
Example header_position_checks:inside_mark YfoC YfoD Ykx=true/\
filter YfoC(subs Ykx)=[YcUF] /\
keeps_local(strlit "buf")YfoE&&nobind(strlit "buf")YfoE=true/\
keeps_local(strlit "start")YfoE&&nobind(strlit "start")YfoE=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfoG {F}(en u:state 64 F)q low:code en=Yh ->YaJ low(globals en) ->lreach Ykx en q u ->YfoD q=true ->exists ptr,Ya u(strlit "start")ptr/\ low+1<=w2n ptr/\ w2n ptr+9<=w2n Yz.
Proof.
intros C Floor Lex Use.
assert(Sign:Yfn8 signing_buffer q=true).
{ clear -Use;destruct q;try discriminate Use;try reflexivity.
cbn[YfoD]in Use;apply bool_decide_spec in Use;subst;reflexivity. }
destruct(YfnA signing_buffer en u q low C Floor Lex Sign)as(buf&Buf&Lo&Hi).
destruct header_position_checks as(Inside&Sites&SafeBuf&SafePtr).
destruct(Y1H _ _ _ _ _ _ Inside Lex Use)as(bind&pre&Mark&Visit&Tail).
assert(I:In bind(filter YfoC(subs Ykx)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[->_]|(b&ls&rt&val&z&Entry&Run&_&P&Rest)];[discriminate Use|].
destruct(Yfni pre z _ b ls rt val(Yc2 _ _ _ _ C Visit)Entry Run)as(n&Size& ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ P Rest)as[[->_]|(ptr&Value&_&Body)];[discriminate Use|].
pose proof(YiR _ _ _ _ _ SafeBuf Body)as Bk.
change(Ya u(strlit "buf")buf)in Buf;unfold Ya in Buf;rewrite Bk in Buf.
cbn[set_var set_locals locals]in Buf;rewrite !FLOOKUP_UPDATE in Buf.
change(FLOOKUP(locals pre)(strlit "buf")=Some(ValWord buf))in Buf.
cbn[YfoF eval extra.OPT_MMAP set_var set_locals locals]in Value;rewrite !FLOOKUP_UPDATE in Value.
cbn in Value;rewrite Buf in Value;injection Value as<-.
eexists;split;[unfold Ya;rewrite(YiR _ _ _ _ _ SafePtr Body);apply YnN|].
change(w2n buf+128<=w2n Yz)in Hi.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(A:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;pose proof(w2n_lt Yz);lia).
replace(n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)by reflexivity.
rewrite YeVW by lia;lia.
Qed.
Theorem YfoH {F}(en u:state 64 F)de dv dst cell:code en=Yh ->YaJ(w2n cell+8)(globals en) ->lreach Ykx en(StoreByte de dv)u ->eval u de=Some(ValWord dst) ->cell<>byte_align dst.
Proof.
intros C Floor Lex Dest.
destruct(YfoG en u _ _ C Floor Lex eq_refl)as(ptr&Start&Low&High).
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs Ykx)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Lex)|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as<- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Start in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n cell=w2n(ptr-n2w 1)%w/8*8)in Eq;rewrite YeVW in Eq by(change(w2n(n2w 1:word 64))with 1;lia).
change(w2n(n2w 1:word 64))with 1 in Eq;lia.
Qed.
End QbJS.
Module QbJT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18 Qj1 Qqs QG QcU Qan Qaj Qkc Qcd Qmd QfE QdN QhC QpQ Qah QaU Qbn QbJR QbJS QbJ8 QbJ9 QAL Qbt.
Definition YfoI(q:prog 64):=Yqe q||match q with StoreByte _ _=>true|_=>false end.
Definition YfoJ f:=bool_decide(f=strlit "secp256k1_recover") ||bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||bool_decide(f=strlit "rlp_encode_list_header")) ||bool_decide(f=strlit "rlp_encode_bytes").
Example recovery_control_checked:YeN YfoI(fun _=>true)Ykx=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfoK {F}(start en:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ykx en ->YaJ(w2n cell+8)(globals en) ->w2n YG<=w2n cell ->
(forall q f xs u b ls rt out t,YfoJ f=true ->lreach Ykx en q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell) ->forall out t,evaluate(Ykx,en)=(out,t) ->YaX out ->memory t cell=memory en cell.
Proof.
intros M Base Root Floor Above Pending out t Run Flow.
pose proof(YP _ _(proj1 M)_ _ Root)as C.
set(P:=fun u:state 64 F=>memory u cell=memory en cell).
assert(Move:forall x y:state 64 F,Yy y=Yy x ->P x ->P y).
{ intros x y Eq H;injection Eq as Mem _;unfold P in*;now rewrite Mem. }
refine(YevR Ykx en P Move YfoI(fun _=>true)_ _ _ recovery_control_checked
en out t ltac:(constructor)eq_refl Run Flow).
- intros q Leaf;unfold YfoI in Leaf;apply Bool.orb_true_iff in Leaf as[N|B].
+exact(ProofBatch0063.QhC.YdiD _ _ P Move C q N).
+destruct q;try discriminate B;intros u result v Lex Old Eval _.
assert(S:Ye0(StoreByte e e0)u cell).
{ split;intros a val s dst;intro H.
- intros R;exfalso;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(? & ? &Bad&_)];inversion Bad.
- destruct(Ya2 _ _ _ _ H)as[(Eq& ->)|(p&st&Bad&_)];[injection Eq as<- <-|inversion Bad].
exact(YfoH en _ _ _ dst cell C Floor Lex). }
exact(eq_trans(proj1(Yawp _ _ _ S) (StoreByte e e0)eq_refl _ _ _(reached_root _ _)Eval)Old).
- intros q f xs _ Here u b ls rt result v Lex Old Enter Ev Good.
refine(eq_trans _ Old).
pose proof((proj1(forallb_forall _ _))(recovery_calls_checked q)f(YKc _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
change(YfoJ f||bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)12 q f=true)in Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(Cu:code u=Yh)by exact(Yc2 _ _ _ _ C Lex).
assert(Cell:Ye0 b(set_locals ls(dec_clock u))cell ->memory v cell=memory u cell).
{ intros[Ws Bs];refine(YcLY b(set_locals ls(dec_clock u))cell 0 Cu _(b,_) (reached_root _ _)
(Qbt.checked_callee _ _ _ _ _ _ Cu Enter)_ v Ev(N.le_0_l _)).
split;[intros a val st dst vv R _;exact(Ws _ _ _ _ _ R)|intros a val st dst R _;exact(Bs _ _ _ _ R)]. }
destruct Mark as[[[Rest|Hash]|Copy]|Read].
+exact(Pending _ _ _ _ _ _ _ _ _ Rest Lex Here Enter Ev Good).
+apply bool_decide_spec in Hash;subst f;exact(YfnI _ _ _ _ _ _ _ _ _ _ _ M Base Root Floor Above Lex Here Enter Ev Good).
+apply bool_decide_spec in Copy;subst f;apply Cell;exact(YfnB _ _ _ _ _ _ _ _ C Floor Lex Here Enter).
+apply Cell;exact(YfXR(fun _=>false)(fun _ _=>true)Ykx en cell C ltac:(intros;discriminate)12 q u f xs b ls rt(Yac _ _ _ _ Lex)Here Read Enter).
Qed.
End QbJT.
Module QbJU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18.
Import QbJ8 QbJF.
Import alist.
Import QbJS Qb0n QwG Qkx QaU Qbb QbJQ.
Definition YfoL(p:prog 64):=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "rlp_encode_list_header"))|_=>true end.
Example header_site_forms:forallb YfoL(subs Ykx)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfoM {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yh ->YaJ(w2n cell+8)(globals en) ->lreach Ykx en q u ->YN q(strlit "rlp_encode_list_header")xs ->QJ.entry_call u(strlit "rlp_encode_list_header")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Yc2 _ _ _ _ C Lex)as Cu.
pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(Ynd 6(strlit "rlp_encode_list_header")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:YfoD q=true).
{ pose proof(proj1(forallb_forall _ _)header_site_forms q(lreach_sub _ _ _ _ Lex))as Form.
clear -Here Form;destruct q;try contradiction;destruct Here as[->_];[reflexivity|discriminate Form]. }
destruct(YfoG en u q _ C Floor Lex Use)as(ptr&Start&Low&High).
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yi guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(QBu.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst&n& -> & -> & ->).
pose proof(YfF _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "start");Var Local(strlit "payload")]])in I.
destruct I as[<-|[]];cbn[OPT_MMAP eval]in Av;rewrite Start in Av;destruct(FLOOKUP _ _)in Av;[injection Av as<- _|discriminate Av].
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YegN s t ptr n rv Cu
ltac:(param_word)ltac:(param_word)ltac:(pose proof(w2n_lt Yz);lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);left;lia.
Qed.
End QbJU.
Module QbJV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18.
Import QbJ8 QbJF.
Import alist.
Import QbJS Qb0n QwG Qkx QaU Qbb QbJQ QbJI QPU QF1 QbE0 Qnq Qm7 QbJM.
Lemma YfoN {F}(en:state 64 F)low:code en=Yh ->YaJ low(globals en) ->Yfnp en.
Proof.
intros C Floor y sh xs tl s At.
destruct(Yph Yfn6 Ykx en s(DecCall y sh(strlit "alloc")xs tl)low(proj2 alloc_floor_checks)C(proj1 alloc_floor_checks)Floor(Yac _ _ _ _ At)eq_refl)as(h&H&_&Cap).
exists h;split;assumption.
Qed.
Theorem YfoO {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yh ->YaJ(w2n cell+8)(globals en) ->lreach Ykx en q u ->YN q(strlit "rlp_encode_bytes")xs ->QJ.entry_call u(strlit "rlp_encode_bytes")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Yc2 _ _ _ _ C Lex)as Cu;pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(Ynd 8(strlit "rlp_encode_bytes")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:Yfn8 signing_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(YfnA signing_buffer en u q _ C Floor Lex Use)as(base&Buf&Low&High).
destruct(YfWu en u q xs C(YfoN _ _ C Floor)Lex Here)as(_&buf&p&off&B&Pc&Fit&Offset&Small).
change(Ya u(strlit "buf")base)in Buf;unfold Ya in Buf,B;rewrite B in Buf;injection Buf as<-.
pose proof(YfF _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YMC,One)))by(vm_compute;reflexivity).
destruct(QbE0.entry3 u _ _ _ _ _ _ vs b ls rt Cu Fn Av Enter)as(dst&src&n& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed&_&Len);cbn[eval]in Len,Ed;rewrite Pc in Ed;injection Ed as<-;injection Len as<-.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbEJ s t p(n2w 20)rv Cu ltac:(param_word)ltac:(param_word)ltac:(change(20<=55);lia)ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);left;lia.
Qed.
End QbJV.
Module QbJW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18.
Import QbJ8 QbJF.
Import alist.
Import QbJS Qb0n QwG Qkx QaU Qbb QbJQ QPU QF1 QbE0 Qnq Qm7 QbJM QbJV QbJG QbJI QbJH Qfu.
Theorem YfoP {F}(en st:state 64 F)q xs dst nonce low:code en=Yh ->YaJ low(globals en) ->lreach YKq en q st ->YN q(strlit "rlp_encode_word")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->low<=w2n dst/\ w2n dst+9<=scratchStart.
Proof.
intros C Floor R Here Av;pose proof(YfoN _ _ C Floor)as HA;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as AtBytes.
destruct(YfnA signing_buffer en _ _ low C Floor AtBytes eq_refl)as(base&Buf&Lo&_).
change(Yfn4 signing_buffer)with(strlit "buf")in Buf;unfold Ya in B,Buf;rewrite B in Buf;injection Buf as<-.
pose proof(Yc2 _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(Yfnl _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&_&P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(YfF _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YFC in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with Ya ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;destruct(eval _ _)in Av;[injection Av as<- _|discriminate Av].
rewrite Yq;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YfoQ {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yh ->YaJ(w2n cell+8)(globals en) ->lreach Ykx en q u ->YN q(strlit "rlp_encode_word")xs ->QJ.entry_call u(strlit "rlp_encode_word")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Yc2 _ _ _ _ C Lex)as Cu;pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(Ynd 6(strlit "rlp_encode_word")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Fn:FLOOKUP Yh(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y2C,One)))by(vm_compute;reflexivity).
destruct(QBu.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst&w& -> & -> & ->).
destruct(YfoP en u _ _ _ _ _ C Floor Lex Here Av)as(Lo&Hi).
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbDn s t dst w rv Cu ltac:(param_word)ltac:(param_word)ltac:(change scratchStart with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);now left.
Qed.
End QbJW.
Module QbJX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18.
Import QbJ8 QbJF.
Import alist.
Import QbJS Qb0n QwG Qkx QaU Qbb QbJQ QbJI QPU QF1 QbE0 Qnq Qm7 QbJM.
Import list.
Import QRK QaP QPU Qua Qfu QaB QbI QdU.
Lemma YfoR {F}(s t:state 64 F)(d hp cell:word 64)ret:code s=Yh ->Ya s(strlit "dst")d ->w2n d+56<=dimword 64 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->w2n cell+8<=w2n hp ->w2n cell+8<=w2n d ->evaluate(Yi guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros C D Fit Hp Hl HpLo DLo E;unfold Yi in E;cbn[guestFn_rlp_put_u256 body]in E.
change(w2n Yz)with 2952790016 in Hl.
 
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs1&pc1&ls1&sh1&mk&z1&u1&Args1&Look1&B1&E1& ->).
cbn[extra.OPT_MMAP]in Args1;injection Args1 as<-.
assert(Fm:FLOOKUP Yh(strlit "heap_mark")=Some([],(Yi guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C,Fm in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as<- <- <-|discriminate Look1].
unfold Yi in B1;cbn[guestFn_heap_mark body]in B1.
lazymatch type of B1 with evaluate(_,?st)=_=>assert(V1:eval st(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by(cbn[eval];exact Hp)end.
destruct(Yl7 _ _ _ _ _ V1 B1)as(-> & ->).
set(s1:=set_var(strlit "mark")_ _)in E1.
assert(C1:code s1=Yh)by exact C.
 
destruct(Ybb _ _ _ _ _ _ _ _ E1)as(vs2&pc2&ls2&sh2&tv&z2&u2&Args2&Look2&B2&E2& ->).
cbn[extra.OPT_MMAP eval]in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite C1,Yew in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of B2 with evaluate(_,?st)=_=>destruct(YdU st z2(n2w 32)tv C1 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)B2)as(p0&Hp0&_&_& -> &AllocMem&_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
set(s2:=set_var(strlit "tmp")_ _)in E2.
assert(C2:code s2=Yh)by(unfold s2;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B2);exact C1).
 
destruct(Ybb _ _ _ _ _ _ _ _ E2)as(vs3&pc3&ls3&sh3&nv&z3&u3&Args3&Look3&B3&E3& ->).
assert(Lt2:FLOOKUP(locals s2)(strlit "tmp")=Some(ValWord hp))by(unfold s2;exact(Yrs _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Lt2 in Args3.
destruct(FLOOKUP(locals s2)(strlit "v"))as[vv|]in Args3;[|discriminate Args3];injection Args3 as<-.
assert(Ftb:FLOOKUP Yh(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yi guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look3;rewrite C2,Ftb in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of B3 with evaluate(_,?st)=_=>destruct(YbEA st z3 hp nv C2 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)B3)as(len& -> &Len&_&ScalarMem)end.
set(s3:=set_var(strlit "n")_ _)in E3.
assert(C3:code s3=Yh)by(unfold s3;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B3);exact C2).
 
destruct(Ybb _ _ _ _ _ _ _ _ E3)as(vs4&pc4&ls4&sh4&wv&z4&u4&Args4&Look4&B4&E4& ->).
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(ValWord d))by(unfold s3,s2,s1;rewrite !YkR by discriminate;exact D).
assert(Lt3:FLOOKUP(locals s3)(strlit "tmp")=Some(ValWord hp))by(unfold s3;rewrite YkR by discriminate;exact Lt2).
assert(Ln3:FLOOKUP(locals s3)(strlit "n")=Some(ValWord len))by(unfold s3;exact(Yrs _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Ld3,Lt3,Ln3 in Args4;injection Args4 as<-.
assert(Frb:FLOOKUP Yh(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look4;rewrite C3,Frb in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- <- <-|discriminate Look4].
lazymatch type of B4 with evaluate(_,?st)=_=>destruct(YbEJ st z4 d len wv C3
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Fit B4)as(k&Kb& -> &_&BytesMem)end.
 
set(s4:=set_var(strlit "w")_ _)in E4.
pose proof(fun H=>QaB.YaD _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5&Rel&Ret).
destruct(call_none _ _ _ _ Rel)as(b5&ls5&rt5&v5&z5&En5&Eb5& ->).
pose proof En5 as(vals&_&Lookup&_).
assert(C4:code s4=Yh)by(unfold s4;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B4);exact C3).
rewrite C4 in Lookup.
assert(Rm:memory z5 cell=memory s4 cell)by exact(YdXt b5(set_locals ls5(dec_clock s4))
(YiE cell(memory s4 cell))3 C4(strlit "heap_release")vals b5 ls5 rt5 ltac:(vm_compute;reflexivity)Lookup _ _ _(reached_root _ _)Eb5 eq_refl).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _<-.
change(memory z5 cell=memory s cell);rewrite Rm.
change(memory z4 cell=memory s cell);rewrite(BytesMem cell(or_introl DLo)).
change(memory z3 cell=memory s cell);rewrite(ScalarMem cell(or_introl HpLo)).
change(memory z2 cell=memory s cell);rewrite AllocMem;reflexivity.
Qed.
End QbJX.
Module QbJY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNw QN QT QJ Qaf Qao Qaa Qad QbX Qab QQ QG QvR QbEA QaCv SiteTracker QuQ Qam QbEG QYa QbEH Qae QZ Qd0 Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import lemmas.
Import extra.
Import QDb QDC Qhv Qeq Qm7 QBu QQ Qj0 Qap QE5 QayB QbEK QbE0 QaO QaL QbL QgC Qd0 Qaw Qc1 QcA Qdx Qeu QcG Qc4 QaS Qalg Qax Qbj Q18.
Import QbJ8 QbJF.
Import alist.
Import QbJS Qb0n QwG Qkx QaU Qbb QbJQ QbJI QPU QF1 QbE0 Qnq Qm7 QbJM.
Import list.
Import QRK QaP QPU Qua Qfu QaB QbI QdU QbJX QbJN QbJ8.
Theorem YfoS {F}(e u t:state 64 F)q args b ls rt out cell:code e=Yh ->YaJ(w2n cell+8)(globals e) ->lreach Ykx e q u ->YN q(strlit "rlp_put_u256")args ->QJ.entry_call u(strlit "rlp_put_u256")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros Ce Floor R Here Entry Run Flow;pose proof(Yc2 _ _ _ _ Ce R)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Entry as(vs&_&Look&_);rewrite Cu in Look;exfalso.
exact(Ynd 9(strlit "rlp_put_u256")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
unfold Ykx in R.
pose proof(SiteTracker.lr0(Yi guestFn_recover_authority)e)as P.
unfold Yi in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yi guestFn_recover_authority)e bd e)in P end.
do 11 adv P R Here.
 
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(b12&ls12&rt12&v12&z12&En12&E12&Sh12&P12&R12)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?st=>set(s11:=st)in*end.
destruct(Yph Yfn6 Ykx e s11 _(w2n cell+8) (proj2 alloc_floor_checks)Ce(proj1 alloc_floor_checks)Floor(Yac _ _ _ _ P)eq_refl)as(hp&Hp&Earlier&Hle).
assert(C11:code s11=Yh)by exact(Yc2 _ _ _ _ Ce P).
destruct(Yo3 s11 _ _ b12 ls12 rt12 _ _ _[ValWord(n2w 128)]C11 Yew En12 eq_refl)as(-> & ->).
lazymatch type of E12 with evaluate(_,?st)=_=>destruct(YdU st z12(n2w 128)v12 C11 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)E12)as(p0&Hp0&Room&Lim& -> &_&Glob)end.
change(FLOOKUP(globals s11)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
change(w2n Yz)with 2952790016 in Room,Lim;change(w2n Yz)with 2952790016 in Hle.
specialize(Room ltac:(lia));change(w2n(n2w 128:word 64))with 128 in Room.
set(q0:=Yab hp(n2w 128))in Room,Lim,Glob.
set(s12:=set_var(strlit "buf")_ _)in P12,R12.
 
destruct(tdecl _ _ _ _ _ _ _ _ _ P12 R12)as[(-> &_)|(vp&Evp&P13&R13)];[notsite Here|].
destruct(YIw _ _ _ _ Evp)as(aa&bb&La&Lb& ->).
cbn[eval]in La;unfold s12 in La;rewrite Yrs in La;injection La as<-;cbn[eval]in Lb;injection Lb as<-.
set(s13:=set_var(strlit "p")_ _)in P13,R13.
assert(C13:code s13=Yh)by exact(Yc2 _ _ _ _ Ce P13).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> & ->)|(subbody&sublocals&subshape&subvalue&substate&_&_&_&_&Tail)].
2:{ pose proof(YfF _ _ _ _ _ _ Tail Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_<-].
assert(Fn:FLOOKUP Yh(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Yfnw,One)))by(vm_compute;reflexivity).
destruct(Ydl s13 _ _ b ls rt _ _ _ 0%nat _ _ C13 Entry Fn eq_refl eq_refl)as(dst& -> &E&D).
cbn[eval]in E;unfold s13 in E;rewrite YnN in E;injection E as<-.
assert(Off:w2n(hp+n2w 10)%w=w2n hp+10)by(rewrite wadd;[reflexivity|change(dimword 64)with 18446744073709551616;change(w2n(n2w 10:word 64))with 10;lia]).
refine(YfoR(set_locals ls(dec_clock s13))t _ q0 cell rv C13 D _ _ _ _ _ Run).
- change(dimword 64)with 18446744073709551616;lia.
- unfold s13,s12;cbn[set_var set_locals dec_clock set_clock globals];rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- lia.
- lia.
Qed.
End QbJY.
Module QbJZ.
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
Import QaZ QdK QjC QdD QbT Qsv QaS QfE Qao Qmd Qc4 QbL Qaj Qav Qag Qaf Qaa Qah Qbr QaM.
Definition before_digit_output_calls(f:funname):=YGR f||bool_decide(f=strlit "u256_ws_init").
Definition YfoT(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "written" /\ f=strlit "htab_new")|_=>false end.
Example written_workspace_exclusion:forallb(YaG YfoT before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_floor_writers:forallb(YaG YfoT Qi3.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfoU {F} a b(s dest:state 64 F)p:code s=Yh ->YfoT(Seq a b)=false ->excludes_site YfoT before_digit_output_calls a=true ->YfoT p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ written_workspace_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YfoV {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yhy=Some(ValWord(n2w 0)) ->YfoT p=true ->reached QG.entry_call s p u ->exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)Yhy=Some(ValWord ws)) /\YaJ(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YfoU Yf3 _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfoU Ymr _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfoU YmX _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(YfoU(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(YfoU(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(YfoU Ybea _ e u p Ce eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(YY4,a)=(None,e))by(unfold YY4;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YQ _ _ _ _ Mem M)as Ma.
destruct(Ybee _ _ None Ma(Yx1 entry a M Base Mem)Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yhy=Some(ValWord(n2w 0))).
{ rewrite(Ybef YY4 _ _(proj1 Ma)eq_refl Before),
(Ybef Yf3 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybec e f ws Ce H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split;[intros q t R;exact(Stable q t(Yn _ _ _ _ _ _ T6 R))|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed&_).
refine(Ynf after_workspace f(w2n ws+640)Cf _ YfoT workspace_floor_writers
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yab ws(n2w 640));auto)p u T6 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QbJZ.
Module QbJa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc Q9E QbIz QbJ0 QbJ1 QbJ7 QbJ9 QbJT QbJU QbJV QbJW QbJY QaU QNw Qan Qkc QfE Qmd Qqs Qdx Qfl QaS QyG Q18.
Import QdK QjC QbJZ.
Definition YfoW:=DecCall(strlit "written")One(strlit "htab_new")YfiJ YfjK.
Theorem YfoX {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->exists pre,reached QG.entry_call start YfoW pre/\Yo pre written/\reached YfoW pre Yjz gate.
Proof.
intros M Base Root Path W;pose proof(lr0 Yct en)as P.
rewrite written_prefix_shape in Path;rewrite written_prefix_shape in P at 2.
do 3(let T:=fresh in let R:=fresh in destruct(tdecl _ _ _ _ _ _ _ _ _ P Path)as[(T&_)|(? &_&R&T)];
[discriminate T|clear Path P;rename R into P;rename T into Path]).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P Path)as[(Bad&_)|(b&ls&rt&val&z&Entry&Run&_&_&Tail)];[discriminate Bad|].
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ P))as At.
lazymatch type of At with reached _ _ _ ?u=>set(pre:=u)in*end.
set(binding:=DecCall(strlit "written")One(strlit "htab_new")YfiJ YfjK).
destruct constructor_heap_checks as(Wr&Init&End).
destruct(Ydct start pre YfjG binding M Base Wr Init eq_refl eq_refl End eq_refl At)as(tab&Ptr&Low&High&Align).
pose proof(path_mapped _ _ _ _ M At)as Mp.
destruct(YfiK _ _ _ _(proj1 Mp)Entry)as(-> &K&Cap).
destruct(Y2j(set_locals ls(dec_clock pre))z tab 20 24 4 val Mp Ptr Low High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(-> &_).
unfold Ya in W;rewrite(YiR(strlit "written")YfjK _ _ _ ltac:(vm_compute;reflexivity)Tail)in W.
rewrite YnN in W;injection W as<-.
exists pre;split;[exact At|split;[exact Ptr|exact(Yac _ _ _ _ Path)]].
Qed.
End QbJa.
Module QbJb.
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
Import QbJa QbJZ.
Theorem YfoY {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfoW u ->Yo u base ->exists buf,w2n buf+64<=w2n base/\forall p st,reached YfoW u p st ->FLOOKUP(globals st)YaH=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry YfoW u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YfoU Yf3 _ entry u YfoW(proj1 M0)eq_refl eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YfoU Ymr _ a u YfoW(proj1 Ma)eq_refl eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YfoU YmX _ b u YfoW(proj1 Mb)eq_refl eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YfoU mpt_ssz_start _ c u YfoW(proj1 Mc)eq_refl eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YfoU YCX _ d u YfoW(proj1 Md)eq_refl eq_refl eq_refl T4)as(e&Mpt&T5).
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
{ refine(Ynf YEQ e(w2n buf+64)Ce _ YfoT workspace_floor_writers Marks Writes Floor YfoW u T5 eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct End as(q&Q&Fit);unfold Yo in Hp;rewrite Hp in Q;injection Q as<-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce After(Yn _ _ _ _ _ _ T5 Visit)));exact Word.
Qed.
End QbJb.
Module QbJc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc Q9E QbIz QbJ0 QbJ1 QbJ7 QbJ9 QbJT QbJU QbJV QbJW QbJY QaU QNw Qan Qkc QfE Qmd Qqs Qdx Qfl QaS QyG Q18.
Import QdK QjC QbJZ QbJa.
Theorem YfoZ {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->exists ws,w2n ws+640<=w2n written/\forall p u,reached Yjz gate p u ->FLOOKUP(globals u)Yhy=Some(ValWord ws).
Proof.
intros M Base Root Zero Path W.
destruct(YfoX start en gate written M Base Root Path W)as(pre&At&Ptr&Rest).
destruct(YfoV start pre YfoW M Base Zero eq_refl At)as(ws&Keep&top&H&Bound).
change(Yo pre top)in H;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists ws;split;[exact(proj1 Bound)|intros p u R;exact(Keep p u(Yn _ _ _ _ _ _ Rest R))].
Qed.
End QbJc.
Module QbJd.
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
Import QG QJ Qax Qbj Qaf QN QT Qad Qaw Qay QU Qab QdA Qfu Qam QbI QCl QaZ Qbw Qb14.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QahH QaX QayM Qc1 Qdx Qc4 Qeu QcG QQ QG Qb1A QSY QFk QbC Qcl Qao QaT Qaa QAA QcV QFD QaKi QayJ Qb1D QFG Qb1F Qb1G Qmg Qb1H Qb1I QZ Q18 QbJ8 Qb1B Qb1C.
Theorem Yfoa {F}(start s u:state 64 F)low:code start=Yh ->reached QG.entry_call start Ykx s ->YjJ(Yky low)s ->reached Ykx s(Yi guestFn_secp256k1_decompress_r)u ->exists b,Ya u(strlit "out")b/\low<=w2n b/\w2n b+96<=w2n Yz.
Proof.
intros C Root Floor At;pose proof(YP _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U&Written&Decl&Parents&_).
destruct(Yf2 Yeid(fun _=>false)Yeie Decl Parents Ykx s u(Yi guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:Yeif p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc4 _ _ _ _ _ Cs Site Mk)as In;change(YeY Yeif Ykx)with[Yeia]in In;destruct In as[<-|[]].
destruct(YeiF Ykx[]Yeib Yeic(strlit "pr")96 Yeia Yeia
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b&Hb&L&H).
exists b;split;[exact(Yeig st args ls rt b(YP _ _ Cs _ _ Site)Hb Call Ent)|auto].
Qed.
Theorem Yfob {F} k(start s u:state 64 F)low:code start=Yh ->reached QG.entry_call start Ykx s ->YjJ(Yky low)s ->reached Ykx s(YeiO k)u ->exists b,Ya u(YeiG k)b/\low<=w2n b/\w2n b+96<=w2n Yz.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U&Safe&Slot&Closed).
eapply(YeiF Ykx(YeiN k)(YeiL k)(YeiM k)(YeiG k)96(YeiK k)(YeiO k)start s u low U ltac:(destruct k;vm_compute;reflexivity)Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
Theorem Yfoc {F}wide(start s u:state 64 F)low:code start=Yh ->reached QG.entry_call start Ykx s ->YjJ(Yky low)s ->reached Ykx s(YeiS wide)u ->exists b,Ya u(YeiT wide)b/\low<=w2n b/\w2n b+96<=w2n Yz.
Proof.
intros C Root Floor At;pose proof(YP _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D&Parents&Sites).
destruct(Yf2(YeiW wide)(fun _=>false)(fun f=>bool_decide(f=YeiU wide))D Parents Ykx s u(YeiS wide)Cs
ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:YeiX wide p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[YeiX];apply bool_decide_spec;reflexivity. }
pose proof(Yc4 _ _ _ _ _ Cs Site Mk)as In;assert(SitesHere:YeY(YeiX wide)Ykx=(if wide then[YeiO multiply_out]else[YeiO normalize_sum;YeiO normalize_out]))by(destruct wide;vm_compute;reflexivity);rewrite SitesHere in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(YeiO ?k)_=>destruct(Yfob k start s st low C Root Floor Site)as(b&Hb&L&H);exists b;split;[exact(YeiY k st args ls rt b(YP _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
Qed.
End QbJd.
Module QbJe.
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
Import QG QJ Qax Qbj Qaf QN QT Qad Qaw Qay QU Qab QdA Qfu Qam QbI QCl QaZ Qbw Qb14.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QahH QaX QayM Qc1 Qdx Qc4 Qeu QcG QQ QG Qb1A QSY QFk QbC Qcl Qao QaT Qaa QAA QcV QFD QaKi QayJ Qb1D QFG Qb1F Qb1G Qmg Qb1H Qb1I QZ Q18 Qb1B Qb1C.
Import Qd0 QjO QQX Qjz Qb1J QbJ8 Qnq Qci SiteTracker QcA.
Definition Yfod:=Eval vm_compute in grow_preparation 20(source_callees Y21).
Definition Yfoe f:=existsb(fun k=>bool_decide(k=f))Yfod.
Definition Yfof q:=Yeil emit_x q||Yeil emit_y q.
Example curve_emission_checks:forallb(YaG Yfof Yfoe)(functions guestAst)=true/\
forallb(YaG(fun _=>false)Yfoe)(functions guestAst)=true/\
excludes_site(fun _=>false)Yfoe Y21=true/\
keeps_local(strlit "out")Y21&&nobind(strlit "out")Y21=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfog {F}(start e u:state 64 F)low:code start=Yh ->reached QG.entry_call start Y21 e ->Yej8 e(strlit "out")low 64 ->reached Y21 e YdOx u ->Yej8 u(strlit "out")low 32.
Proof.
intros C Root(b&B&Lo&Hi)At;pose proof(YP _ _ C _ _ Root)as Ce.
destruct(Yej7 emitter_stage start e u C Root At)as(k&st&args&ls&rt&K&Site&Call&Ent& ->).
destruct curve_emission_checks as(Marks&Closed&Calls&Safe).
destruct K as[<-|[<-|[]]].
all:assert(L:lreach Y21 e _ st)by(exact(YM3 Yfof Yfoe _ _ _ _ Marks Closed Calls Ce Site eq_refl)).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;rewrite(YiR _ _ _ _ _ Safe L);exact B).
- exists b;split;[exact(Yej0 emit_x st args ls rt b(YP _ _ Ce _ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(Yej0 emit_y st args ls rt b(YP _ _ Ce _ _ Site)H Call Ent)|rewrite Yq by(pose proof(w2n_lt Yz);lia);lia].
Qed.
End QbJe.
Module QbJf.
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
Import QG QJ Qax Qbj Qaf QN QT Qad Qaw Qay QU Qab QdA Qfu Qam QbI QCl QaZ Qbw Qb14.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QahH QaX QayM Qc1 Qdx Qc4 Qeu QcG QQ QG Qb1A QSY QFk QbC Qcl Qao QaT Qaa QAA QcV QFD QaKi QayJ Qb1D QFG Qb1F Qb1G Qmg Qb1H Qb1I QZ Q18 QbJ8 Qb1B Qb1C.
Import QaS QbJd QbJe Qb1J QGb QFK Qb1E QdK QjC QdR QayI QCl QaCv QyG Qnq Qd0 Qo3 QaU Qkx QwG Qci SiteTracker QayB QDb.
Theorem Yfoh {F}(start en u t:state 64 F)q xs b ls rt out cell ws:mapped start ->reached QG.entry_call start Ykx en ->YaJ(w2n cell+8)(globals en) ->w2n ws+640<=w2n cell ->(forall p z,reached Ykx en p z ->FLOOKUP(globals z)Yhy=Some(ValWord ws)) ->lreach Ykx en q u ->YN q(strlit "secp256k1_recover")xs ->QJ.entry_call u(strlit "secp256k1_recover")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yaf out ->memory t cell=memory u cell.
Proof.
intros M Root Floor Ws Keep Lex Here Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ Root)as Ce;pose proof(Yc2 _ _ _ _ Ce Lex)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Enter as(vs&_&Look&_);rewrite Cu in Look;exfalso.
exact(YjV 24(strlit "secp256k1_recover")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:Yfn8 point_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(YfnA point_buffer en u q _ Ce Floor Lex Use)as(dst&Pt&Low&High).
assert(Fn:FLOOKUP Yh(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Y21,One)))by(vm_compute;reflexivity).
pose proof(in_map(fun es:list(exp 64)=>nth_error es 4)_ _(YfF _ _ _ _ _ _ Lex Here))as Arg.
change(In(nth_error xs 4)[Some(Var Local(strlit "pt"))])in Arg;destruct Arg as[Arg|[]].
destruct(Ydl u _ _ b ls rt _ _ _ 4%nat _ _ Cu Enter Fn eq_refl(eq_sym Arg))as(z& -> &Z&Out).
change(Ya u(strlit "pt")z)in Z;change(Ya u(strlit "pt")dst)in Pt.
unfold Ya in Pt,Z;rewrite Pt in Z;injection Z as<-.
set(e:=set_locals ls(dec_clock u))in*.
pose proof(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here Enter _ _(reached_root _ _))as Curve.
pose proof(Yn _ _ _ _ _ _ Root Curve)as Full.
apply(YeU9 e t cell rv(path_mapped _ _ _ _ M Full));[| |exact Run].
- intros f vs pc locals target_shape Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yi guestFn_fn_mul).
exact(YeV8 start v z ws cell res M(Yn _ _ _ _ _ _ Full Site)
(Keep _ _(Yn _ _ _ _ _ _ Curve Site))Ws Body).
- pose proof(w2n_lt Yz)as Fit;split;[|split;[|split]];intros st At.
+destruct(Yfoa start en st _(proj1 M)Root Floor(Yn _ _ _ _ _ _ Curve At))as(p&P&L&H);exists p;split;[exact P|lia].
+pose proof(Yn _ _ _ _ _ _ Curve At)as Path.
destruct(Yfoc true start en st _(proj1 M)Root Floor Path)as(p&P&L&H).
destruct(Yph(YeiW true)Ykx en st mul2(w2n cell+8)multiplication_entry_observed Ce(proj1 alloc_floor_checks)Floor Path ltac:(vm_compute;reflexivity))as(hp&Hp&Gap&Cap).
exists hp,p;repeat split;try assumption;lia.
+destruct(Yfoc false start en st _(proj1 M)Root Floor(Yn _ _ _ _ _ _ Curve At))as(p&P&L&H);exists p;split;[exact P|lia].
+destruct(Yfog start e st(w2n cell+8)(proj1 M)Full(ex_intro _ dst(conj Out(conj Low High)))At)as(p&P&L&H).
exists p;split;[exact P|lia].
Qed.
End QbJf.
Module QbJg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc Q9E QbIz QbJ0 QbJ1 QbJ7 QdK QbJc QbJf QbJ9 QbJT QbJU QbJV QbJW QbJY QaU QNw Qan Qkc QfE Qmd Qqs Qdx Qfl QaS QyG Q18.
Import QbJa.
Theorem Yfoi {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->w2n YG<=w2n written.
Proof.
intros M Base Root Path W.
destruct(YfoX start en gate written M Base Root Path W)as(pre&At&Ptr&_).
destruct(proj1(YfnG start pre YfoW M Base eq_refl At))as(top&H&Bound).
change(Yo pre top)in H;unfold Yo in Ptr,H;rewrite Ptr in H;now injection H as<-.
Qed.
Theorem Yfoj {F}(start en gate:state 64 F)site xs written second:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->lreach Yct en Yjz gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->YN site(strlit "recover_authority")xs ->YflE Yjz gate site xs written second.
Proof.
intros M Base Root Prefix W Zero Here u b ls rt out t hp Path Enter Pair H Run Good cell Low High.
pose proof(Yfoi _ _ _ _ M Base Root Prefix W)as Above.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _(Yp0 _ _ _ _ _ _ Prefix Path)))as At.
destruct(YfoZ start en gate written M Base Root Zero Prefix W)as(ws&Before&Keep).
pose proof(entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ At)Enter)as Id.
change(b=Ykx)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
assert(C:code e=Yh)by exact(YP _ _(proj1 M)_ _ At).
assert(Floor:YaJ(w2n cell+8)(globals e)).
{ exists hp;split;[exact H|split;[exact High|]].
destruct Pair as(h&a&d&Ptr&_&Cap&_);unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr as<-. }
pose proof(YRW _ _ _ _ _ _ _ _ _ At Here Enter _ _(reached_root _ _))as Full.
eapply(YfoK start e cell M Base Full Floor ltac:(lia)).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+exact(YfoM e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
*exact(YfoO e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
*destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(YfoQ e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++exact(YfoS e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++assert(Id:f=strlit "secp256k1_recover").
{ unfold YfoJ in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;refine(Yfoh start e pre fin q args body loc ret rr cell ws M Full Floor ltac:(lia)_ Lex Call Entry Eval Flow).
intros p z R;apply(Keep p z);exact(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Enter _ _ R).
- exact Run.
- destruct out as[r|];[exact Good|contradiction].
Qed.
End QbJg.
Module QbJh.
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
Import QDJ QPw QAm Qbr Qkj Qjg Qag ProtectedGlobal Qc4 QcG Qdx Qe6 Qam.
Local Abbreviation query:=(Yi guestFn_ws_get_account_optional).
Local Abbreviation nib:=(Yi guestFn_key_to_nibbles).
Import QagV QbJb QbJa QbHk Qnm Q0h Qay Qew QaeL Qfw QaU.
Lemma Yfok {F}(en s:state 64 F)p args:code en=Yh ->reached query en p s ->YN p(strlit "key_to_nibbles")args ->args=YboR.
Proof.
intros C At Here;pose proof(YaU YboS YdW7(proj1 QagV.lookup_nibble_arguments)query en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboS]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YOW)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Theorem Yfol {F}(en u t:state 64 F)buf ret:code en=Yh ->w2n buf+64<=dimword 64 ->
(forall p v,reached query en p v ->FLOOKUP(globals v)YOW=Some(ValWord buf)) ->reached query en nib u ->evaluate(nib,u)=(Some(panSem.Return ret),t) ->forall a,w2n buf+64<=w2n a ->memory t a=memory u a.
Proof.
intros C Fit Ready At Run.
destruct deploy_nibble_origin as(Decl&Parents&Mark).
destruct(Yf2 YdKK(fun _=>false)YdKL Decl Parents query en u nib C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;pose proof(Yfok en caller site args C Visit Here)as ->.
pose proof(Ready _ _ Visit)as Buffer.
destruct Enter as(vs&A&L&Tick).
change(FLOOKUP(globals caller)YOW=Some(ValWord buf))in Buffer.
cbn[YboR extra.OPT_MMAP eval]in A;rewrite Buffer in A;destruct(FLOOKUP(locals caller)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YaGO entry t buf(n2w 32)ret eq_refl eq_refl
ltac:(change(36<18446744073709551616);lia)ltac:(change(w2n buf+64<=dimword 64);lia)Run)as(_&Keep)end.
intros a Cell;apply Keep;right;exact Cell.
Qed.
Definition Yfom(f:funname):=bool_decide(f=strlit "decode_account_from_leaf")||bool_decide(f=strlit "keccak256").
Definition Yfon(f:funname):=Yfom f||YdKL f.
Example witness_mutations_checked:checked_frame_control YdKV(frame_call Yfon 10)YvP=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfoo {F}(en t:state 64 F)cell buf out:code en=Yh ->w2n buf+64<=w2n cell ->
(forall p v,reached YvP en p v ->FLOOKUP(globals v)YOW=Some(ValWord buf)) ->Yxj YvP en(fun v=>holds(YiE cell(memory en cell))(memory v))Yfom ->evaluate(YvP,en)=(out,t) ->Yaf out ->memory t cell=memory en cell.
Proof.
intros C Bound Nib Writers Run Good;destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(YdKY YvP en(YiE cell(memory en cell))Yfon 10
YvP C _ witness_mutations_checked en t rv(reached_root _ _)Run eq_refl).
intros f vs b ls rt Leaf L u z ret At E Live;apply Bool.orb_true_iff in Leaf as[W|N].
+exact(Writers f vs b ls rt W L u z ret At E Live).
+apply bool_decide_spec in N;subst f.
assert(Fn:FLOOKUP Yh(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);rewrite(Yfol en u z buf ret C ltac:(pose proof(w2n_lt cell);lia)Nib At E cell Bound);exact Live.
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err(YvP,en)t Run)as(label&e&u&At& -> &_).
pose proof(YaU Y6d YoO dispatch_nonfee_closed YvP en(Raise(strlit "EvmErr")e)u C ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
Import QbI1 QbJ9 QbJg Qc4 Qdx QaZ Qan Qkc QbI4 QVw Q18 SiteTracker QtK QbI8.
Definition Yfop {F}(en:state 64 F)cell:=Yxj YvP en(fun v=>holds(YiE cell(memory en cell))(memory v))
(fun f=>bool_decide(f=strlit "decode_account_from_leaf")).
Theorem initialized_witness_word {F}(start parent gate en t:state 64 F)written cell out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->lreach Yct parent Yjz gate ->Ya gate(strlit "written")written ->reached Yjz gate YvP en ->w2n written<=w2n cell ->YjJ(Yky(w2n cell+8))en ->Yfop en cell ->evaluate(YvP,en)=(out,t) ->Yaf out ->memory t cell=memory en cell.
Proof.
intros M Base Root Prefix W At Low Floor Decoder Run Flow.
destruct(YfoX start parent gate written M Base Root Prefix W)as(pre&Alloc&Ptr&Rest).
destruct(YfoY start pre written M Base Alloc Ptr)as(buf&Buf&Nib).
pose proof(Yn _ _ _ _ _ _ Rest At)as Query.
pose proof(Yn _ _ _ _ _ _ Alloc Query)as All.
pose proof(YP _ _(proj1 M)_ _ All)as C.
refine(Yfoo en t cell buf out C ltac:(lia)
(fun p u Visit=>Nib _ _(Yn _ _ _ _ _ _ Query Visit))_ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(Yfiz en u z(w2n cell+8)ret C Floor _ Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|pose proof(Yfoi _ _ _ _ M Base Root Prefix W);lia|intros v P;exact(proj2(YfnG start v QzG.YJ5 M Base eq_refl(Yn _ _ _ _ _ _ All P)))].
Qed.
End QbJh.
Module QbJi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QC9 Qc1 Qc4 Qdx Qeu.
Lemma Yfoq {F} root mark parent(start wrapper u:state 64 F)q:YpW mark parent ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)root=true ->mark root=false ->reached QG.entry_call start root wrapper ->code start=Yh ->reached root wrapper q u ->mark q=true ->exists x,reached root wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Source C At Mark.
destruct(Yf2 mark _ _ D P root wrapper u q(YP _ _ C _ _ Source)Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C(Yn _ _ _ _ _ _ Source Visit)Here)as I.
rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma Yfor {F} root(start wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycwe name n seq in
YpW mark seq ->YpW seqmark bind ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)root=true ->excludes_site(YhY seqmark(Yi4 seqmark))(fun _=>true)root=true ->mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaG allocmark QcG.writer_family)(functions guestAst)=true) ->reached QG.entry_call start root wrapper ->YC0 root=true ->tail<>call ->Yi guestFn_alloc<>seq ->n<dimword 64 ->code start=Yh ->YjJ(Yky floor)wrapper ->reached root wrapper call caller ->exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yz.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table Source FloorCheck Neq Diff Fit Cs Floor At.
pose proof(YP _ _ Cs _ _ Source)as C.
destruct(Yfoq root mark seq start wrapper caller call Parent Ex Off Source Cs At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(Yfoq root seqmark bind start wrapper mid seq Grand Gex Goff Source Cs Visit Ghit)as(en&Alloc&Step).
destruct(Yph allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YP _ _ C _ _ Alloc)as Ce.
unfold bind,Ycwe in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yew in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdU st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yo en dst)in Old;unfold Yo in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Import QbHk Qagg QDw QyF QDq QaMn QbG Qew QaP QEf Q3z QvE Qa4 QaeL Qcf.
Theorem Yfos {F}(start en caller:state 64 F)low:code start=Yh ->reached QG.entry_call start YvP en ->YjJ(Yky low)en ->reached YvP en YvV caller ->exists dst,Ya caller(strlit "a")dst/\ low<=w2n dst/\ w2n dst+56<=w2n Yz.
Proof.
intros C Source Floor Path;apply(Yfor YvP start en caller low YvV decode_tail(strlit "a")56 YHt YcNm YcNn);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|assumption|reflexivity|vm_compute;discriminate].
Qed.
Import QbJh Qau Qvu QaMn QyF QEf Qao Qad QzG Qcf Qvr.
Theorem Yfot {F}(start en:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k YzQ ->YhR start k) ->reached QG.entry_call start YvP en ->YjJ(Yky(w2n cell+8))en ->
(forall v,reached YvP en YvV v ->Y8 v) ->Yfop en cell.
Proof.
intros M B Constants Source Floor Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof(YP _ _(proj1 M)_ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl&Parents&Mark).
destruct(Yf2 YdKF(fun _=>false)YdKG Decl Parents YvP en u decoder_body C eq_refl eq_refl At Mark)as(site&v&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Source Visit)as All.
assert(Mat:YHt site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
destruct(Yfos start en v _(proj1 M)Source Floor Visit)as(out&A&Low&End).
pose proof(YdWy v args _ ls rt out(YP _ _ C _ _ Visit)A Here Enter)as Out.
pose proof(Arena v Visit)as Arenas.
destruct Arenas as(h&f&sc&P&O).
destruct(Yph YHt YvP en v YvV _ decoder_call_allocations C ltac:(vm_compute;reflexivity)Floor Visit eq_refl)as(hp&Heap&Old&Hi).
pose proof(proj1 P)as Ph;rewrite Heap in Ph;injection Ph as<-.
refine(Ycws start v t YvV args decoder_body ls rt ret cell out M B All Here Enter Constants Out ltac:(lia)ltac:(pose proof(w2n_lt Yz);lia)_ E).
exists hp,f,sc;split;[exact P|split;[exact O|lia]].
Qed.
End QbJi.
Module QbJj.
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
Import Qao QgP Qa7 Qsa Quf QvC Qii Qcz QZ QdJ Qbb QaP QgO.
Import QDJ QPw QAm Qkj Qjg Qag ProtectedGlobal Qe6 Qam.
Import QagV QbJb QbJa QbHk Qnm Q0h Qay Qew QaeL Qfw QaU.
Import QbI1 QbJ9 QbJg QaZ Qan Qkc QbI4 QVw Q18 SiteTracker QtK QbI8.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN QC9 Qc1 Qc4 Qdx Qeu.
Import alignment.
Import Qao QvC Qvr QEo QaZ Qzk QeA QfH Qcd Qan QZ QgP QaP QgO QDr QagU Qkj Qkc Qag QdJ QmO QJy QED Qagg QagV QahF QbJh QbI1 QzG.
Local Opaque evaluate Yh guestAst.
Local Abbreviation query:=(Yi guestFn_ws_get_account_optional).
Local Abbreviation nib:=(Yi guestFn_key_to_nibbles).
Open Scope N_scope.
 
Theorem Yfou {F}(en t:state 64 F)cell buf out:code en=Yh ->w2n buf+64<=w2n cell ->w2n YG<=w2n cell ->
(forall p v,reached YvP en p v ->FLOOKUP(globals v)YOW=Some(ValWord buf)) ->YjJ(Yky(w2n cell+8))en ->
(forall v,reached query en YJ5 v ->Yb5 v Yc9 Yc8 YG) ->Yfop en cell ->evaluate(YvP,en)=(out,t) ->Yaf out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Nib Floor Lay Decoder Run Flow.
refine(Yfoo en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(Yfiz en u z(w2n cell+8)ret C Floor Lay Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|lia].
Qed.
End QbJj.
Module QbJk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt QN QJ Qaf Qaa QaM Qsc Qkp QV2 Qc7 Qss Qdj Qax Qi3 Qix Qao QkV QVN Qcy Qno QaF3 Qe2 Qah QbI0 QTE.
Open Scope N_scope.
 
Definition Yfov(p:prog 64):bool:=match p with|panLang.Call _ f _=>bool_decide(f=strlit "ws_get_account_optional")
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")
|_=>false end.
Example witness_call_outside_arena_writers:forallb(YaG Yfov Yl4)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Yfow {F}(en st:state 64 F)cap q:code en=Yh ->Yd8 cap(globals en) ->reached YaY en q st ->Yfov q=true ->Yd8 cap(globals st).
Proof.
intros Code Init To Mq.
assert(Prior:Ybq9 en cap 0).
{ intros u sh tail At _;exact(YbqG en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached YaY en p s ->
(Yqq p/\Yd8 cap(globals s)) \/excludes_site Yfov Yl4 p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YP _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLP _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbqE en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(Yer Yfov Yl4 witness_call_outside_arena_writers _ _ _ _ _ _ C Enter(YbLR f In)).
+right;exact(YDu Yfov Yl4 witness_call_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaU _ _ witness_call_outside_arena_writers _ st _ st(YP _ _ Code _ _ To)Bad(reached_root _ _))as E.
rewrite Mq in E;discriminate E.
Qed.
 
Theorem Yfox {F}(start after depth st:state 64 F)frame q:code start=Yh ->reached QG.entry_call start YaY depth ->Yy depth=Yy after ->opened_child_layout after frame ->reached YaY depth q st ->Yfov q=true ->exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame.
Proof.
intros C At Eq(_&_&r&Cr&Gap)To Mq.
destruct(YE9 start depth C At)as(_&rec&Name&Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as<-.
destruct(Yfow depth st _ q(YP _ _ C _ _ At)Order To Mq)as(fp&sp&Fp&Sp&Range).
exists sp;split;[exact Sp|lia].
Qed.
Import Parameters.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN QC9 Qc1 Qc4 Qdx Qeu.
Import alignment.
Import extra.
Import Qao QvC Qvr QEo QaZ Qzk QeA QfH Qcd Qan QZ QgP QaP QgO QDr QagU Qkj Qkc Qag QdJ QmO QJy QED Qagg QagV QahF QbI1 QzG.
Local Opaque evaluate Yh guestAst.
Local Opaque evaluate Yh guestAst.
Local Abbreviation query:=(Yi guestFn_ws_get_account_optional).
 
Theorem Yfoy {F}(en u t:state 64 F)(low:N)ret:code en=Yh ->YjJ(Yky low)en ->
(forall v,reached query en YJ5 v ->Yb5 v Yc9 Yc8 YG) ->reached query en Yuz u ->evaluate(Yuz,u)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n Yz<=w2n a ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Yf2 YdKI(fun _=>false)YdKJ Decl Parents query en u Yuz C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply YdWD in Mat;subst site;cbn[YN]in Here;destruct Here as[_<-].
destruct(Yfiy en caller _ C Initial Visit)as(dst&Out&Low&End).
destruct(Layout _ Visit)as(St&Pad&As_&Ap&Rs&Rp).
destruct Enter as(vs&A&L&Tick).
change(extra.OPT_MMAP(eval caller)YbpF=Some vs)in A;cbn[YbpF extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
intros a Floor Pos;pose proof(w2n_lt a)as HLa.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybmn entry t Yc9 Yc8 dst 20 ret(YP _ _ C _ _ Visit)St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia)As_ Ap
ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yz);lia)Run(YiE a(memory entry a)))end.
- unfold Yx3,Yin,YnF;cbn[YiE cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Import QT QN QJ Qaf QG QQ Qaa QbC QaT Qcl Qax Qbr QzG Qya QsC Qaw Qae Qad QU QcG QbE Qbi QbN QC9 Qcy Qc1 QyE Qc4 Qdx Qeu.
Import panSem.
Import Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qj1 QmV QG Qaj Qav.
Import Qi3 QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import Qag Qcs Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj Qan Qkc QcU Qcd Qvi Qga QwQ QbC QaT Qaw Qqs Qvr QgP QzG Q4g Qzk QeA QfH QaP QaZ Qkx QqJ QwG QaU.
Import list.
Import QaEu QC9 Qam QY QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz QG Qaa QQ QdJ Qbr QU Qbb QaP QgO Qad QDq QbG Qya Qai QbE QyF Qvu QfZ Qvr Qi0 QDw QQv Qbu QQ7 QiV QaK Qaj QaYU Qga Qau QZ Qae Qav.
Import SourceSemantics.
Import Qzv Qb4 Qau QaU Qaa QrE QaEx Qkx.
Import Qc1 Qeu Qcw QfZ QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq QZ Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qdi QfF Qbm QaB Qfs Qaw Qv2 Qly QnK Qfp Qb3 QvB Qfn QaX QiH QaW QgI QcD Qbe QQ7 QbX QdN Qbu Qao Qaf Qah Qbt QjO QjC QaCw Qsc Qbd QgP QbB QaEp QaEt QBc Qam QY QcG Qbv QaK QaYR QUh QeL Qa7 Qcz Qii Quf Qab QQv QwY Qdm Qai Qcy QeK QAe Qag.
Import Base.
Import QlU QOh Qb8 QcF Qne Qcz Qcy Qcn QaM Qai QaS Qag Qax QfB QQ QG QJ Qaf QN QT Qbj Qab Qaa Qaj Qav Qae Qau Qad Qan QdD QaWw QCP QzG.
Import ffi.
Import QBW QbU QwF Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QIN QzM QxC QdG Qe5 QaJ Qah Qac Qui QqB QaK Qb4 Qay QdM Qbf Qaf QG Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9 Qga Q1p QVq QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QQ7 QaEv Qc6 Qgg QvB QaMq Qa4 Qbf QaMn Qvu QaMu Qi0 QaMo Qcz Qgn Qgc Qcy QaEu QaP QbE QfY QaN Qya QaYV Qax.
Import words alignment.
Import QN Qad Qaw QQ QJ QG Qaa QaT Qqs Qvr QgP Qax QqO Qvi Qao QbL QfX QeM Qae Qaf QbX Qco QT QbC QU Qi3 QfR Qb3P Qaqa Qya.
Lemma Yfoz {F} mark parent(wrapper u:state 64 F)q:YpW mark parent ->excludes_site(YhY mark(Yi4 mark))(fun _=>true)Ye0c=true ->mark Ye0c=false ->collect_sites(Yi4 mark)Ye0c=[parent] ->code wrapper=Yh ->reached Ye0c wrapper q u ->mark q=true ->exists x,reached Ye0c wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Yf2 mark _ _ D P Ye0c wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc4 _ _ _ _ _ C Visit Here)as I.
unfold YeY in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN3(Yi4 mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[<-|[]]];exists x;auto.
Qed.
Example ws_decode_parent_checks:excludes_site(YhY YHt(Yi4 YHt))(fun _=>true)Ye0c=true/\
YHt Ye0c=false/\collect_sites(Yi4 YHt)Ye0c=[YcNk].
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Lemma Yfp0 {F}(e u:state 64 F):code e=Yh ->reached Ye0c e YvV u ->FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals e)(strlit "scratch_ptr").
Proof.
intros C At.
destruct ws_decode_parent_checks as(Good&Off&Empty).
destruct(Yfoz YHt YcNk e u YvV(proj1 decode_sources)Good Off Empty C At eq_refl)as(m&Visit&Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
exact(Ye0Z _ _ _(proj1 predecode_key_checks)_ _ _ _(YUs _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks)e m YcNk C Visit eq_refl)C(proj2 predecode_key_checks)).
Qed.
Import QbHk Qagg QDw QDq QbG Qew Q3z QvE Qa4 QaeL QbJh QyF QEf QzG Qcf Qya Qcy Qag QaMn Qvr Qav Qaj QaP QQ QQ7 Qcz Qai Qaqa Qaf QfZ Qao QJ Qaa QN Qae QaU QG Qam Qgc QaYX Qaqb Qad Qgn QbJi QZ9 QaMo QaMu Qvu Qau.
 
Theorem witness_decoder_high {F}(start en:state 64 F)cell(sp:word 64):mapped start ->base_addr start=n2w sourceBase ->
(forall k,List.In k YzQ ->YhR start k) ->reached QG.entry_call start YvP en ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n cell ->scratchStart<=w2n cell ->
(forall v,reached YvP en YvV v ->Y8 v) ->Yfop en cell.
Proof.
intros M B Constants Source Sp Cap Start Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof(YP _ _(proj1 M)_ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl&Parents&Mark).
destruct(Yf2 YdKF(fun _=>false)YdKG Decl Parents YvP en u decoder_body C eq_refl eq_refl At Mark)as(site&v&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(Yn _ _ _ _ _ _ Source Visit)as All.
assert(Mat:YHt site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Y7Z _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
assert(Lane:=YcP1 start v YvV args _ ls rt M B All Here Enter).
destruct(Arena v Visit)as(h&fp&sc&P&O).
assert(Room:YcOO(set_locals ls(dec_clock v))cell).
{ apply(YcOP v);[reflexivity|].
exists h,fp,sc;split;[exact P|split;[exact O|]].
pose proof(proj2(proj2 P))as S;rewrite(Yfp0 en v C Visit),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcON(set_locals ls(dec_clock v))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
exact(YcOY start v field_state YvV args _ ls rt i e val(proj1 M)Constants All Here Enter Seen Read). }
exact(YcOQ start v t YvV args decoder_body ls rt _ cell M B All Here Enter Start Room Fields E I).
Qed.
Import QbJj.
 
Theorem Yfp1 {F}(en t:state 64 F)cell buf out(low:N):code en=Yh ->w2n buf+64<=w2n cell ->w2n YG<=w2n cell ->w2n Yz<=w2n cell ->
(forall p v,reached YvP en p v ->FLOOKUP(globals v)YOW=Some(ValWord buf)) ->YjJ(Yky low)en ->
(forall v,reached query en YJ5 v ->Yb5 v Yc9 Yc8 YG) ->Yfop en cell ->evaluate(YvP,en)=(out,t) ->Yaf out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Hl Nib Floor Lay Decoder Run Flow.
refine(Yfoo en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yh(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yuz,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[exact(Yfoy en u z low ret C Floor Lay Visit E cell Sp Hl)|exact Live].
Qed.
End QbJk.
Module QIG.
Import QbD Qcf QgE QY QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcN QiL QaR Qbo Qeg Qavv Qavw QaF Qb4 QaN Qdj QjF Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qaj QU Qae Qad Qai QbG Qap Qg2 QaK Qw3 Qbg Qbf Qab Qiz Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Yfp2 {F}(en:state 64 F)child:=YF en child/\YH child/\Ybh en/\
exists rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Definition Yfp3 {F}(s t:state 64 F):=globals t=globals s/\forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a.
Theorem Yfp4 input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YF s child ->let registered:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
registered s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch en mid rv head last out,reached prepared s Yce launch/\
reached Yce launch(Yi guestFn_frame_start)en/\Yl en=Yl launch/\
evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Yce launch driver head/\Yl head=Yl mid/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\lower<=clock last/\Yl t=Yl last/\
(exists hp,table_heap_frame s launch hp hp/\Yfp3 s launch) /\registered en/\(forall b len a,owns b len ->YB b len a ->memory en a=memory s a) /\
Yj en child 112=Yj s child 112/\Yfp2 en child/\
(YjR en child ->registered head/\forall b len a,owns b len ->YB b len a ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev registered Init Owned Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgK _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(YjU _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaO _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeHg input ctxt s0 k lower s launch D U P At ltac:(lia)Path)as(Names&Keep).
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ At Visit)as Root.
destruct(YeHh input ctxt s0 k lower launch launched child D U P Root ltac:(lia)Active Actual)as(en&mid&rv&head&last&out&Entry&In&InitRun&Head&HeadFrame&Drive&End&_).
pose proof(YaO _ _ _ _ Head)as TDrive;rewrite Actual,Drive in TDrive;cbn[snd]in TDrive.
pose proof(proj1 Init)as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(Hp:Yo launch hp)by(unfold Yo;now rewrite Names).
assert(HF:table_heap_frame s launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
- exact(YbD _ _ _ _ Visit).
- exact(Qbg.reached_byte_order _ _ _ _ Visit).
- intros a Bound;apply Keep;change(w2n hp<=scratchStart)in High;lia. }
assert(Reg:registered launch).
{ refine(YgM s launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Init Owned Room HF _ _);now rewrite Names. }
assert(RegEn:registered en)by(exact(Ygb launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ In Reg)).
assert(W:forall b len a,owns b len ->YB b len a ->memory en a=memory s a).
{ intros b len a Region[_ Small];pose proof(proj2(proj2(Fits b len Region)));transitivity(memory launch a);[exact(f_equal(fun z=>memory z a)In)|].
exact(table_older_words _ _ _ _ HF a ltac:(lia)). }
assert(Cells:Yfp3 s launch).
{ split;[exact Names|]. intros rec Cur a Away.
destruct(YfJ _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YUq s atmark rec(proj1 Ms)Cur Prefix)as(_&Words).
rewrite<-(f_equal fst Data:memory atmark=memory launch);exact(Words a Away). }
exists launch,en,mid,rv,head,last,out;split;[exact Visit|split;[exact Entry|split;[exact In|split;[exact InitRun|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[lia|split;[exact(eq_trans Frame End)|split;[exact(ex_intro _ hp(conj HF Cells))|split;[exact RegEn|split;[exact W|]]]]]]]]]]]].
destruct(YWD input ctxt s0 k lower launch child D U P Root ltac:(lia)Active)as(rec&Fr&Cur&Floor&Gap).
pose proof(Yn _ _ _ _ _ _ Root Entry)as RootEn.
pose proof(Yez input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
assert(EvEn:YF en child)by(change(YF(Yl en)child);now rewrite In).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(Yl en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(CurS:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite<-Names).
split.
{ destruct(YfJ _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YUq _ _ _(proj1 Ms)CurS Prefix)as(_&Kept).
transitivity(Yj launch child 112);[exact(f_equal(fun z=>Yj z child 112)In)|].
pose proof(f_equal fst Data:memory atmark=memory launch)as Mem;unfold Yj;rewrite<-Mem;apply Kept.
intro Bad;apply(f_equal w2n)in Bad.
assert(Fit:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
rewrite !Yq in Bad by lia;lia. }
split;[exact(conj EvEn(conj Fr(conj Empty(ex_intro _ rec(conj CurEn(conj Floor Gap))))))|intro Quiet].
destruct(YeoX en mid child rec rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M RootEn)Empty EvEn CurEn Fr Floor Gap Quiet RegEn Owned Room InitRun)as(RegMid&Words).
split;[exact(Ygb mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HeadFrame RegMid)|].
intros b len a Region Small;transitivity(memory mid a);[exact(f_equal(fun z=>memory z a)HeadFrame)|].
exact(eq_trans(Words b len a Region Small)(W b len a Region Small)).
Qed.
End QIG.
Module Qcb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qam QnD Qca Qc2 QaB Qay Qda Qai.
Open Scope N_scope.
Lemma Yfp5 {F}(en t:state 64 F)rv:evaluate(Yai,en)=(Some(panSem.Return rv),t) ->clock t<clock en.
Proof.
intros Run;change Yai with(Seq Qc2.fresh_tx_call(Ydg false))in Run.
destruct(YaD Qc2.fresh_tx_call(Ydg false)en t rv eq_refl Run)as(mid&Fresh&Rest).
pose proof(evaluate_clock _ _ _ _ Rest)as Later.
pose proof(YkH _ _ _ _ Fresh)as Positive.
destruct(YbE _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&val&z&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock t<=clock z)in Later;lia.
Qed.
Lemma Ycp {F} root(start:state 64 F)lower:YD root start lower ->YC root start lower ->YD root start(lower+1) /\ YC root start(lower+1).
Proof.
intros U P;split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia)A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia)X Y).
Qed.
End Qcb.
Module QbJl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qe9 QdL Qe2 Qa4 QaK Qav6 Qic QiL QaR QiG Qys QaA QbF Qar QgF Qae Qvd Q75 QY Qab QZ Qbo QfJ Qad Qai Qcb Qaj QT QN QU QaQ Qas Qbq QaI Qbh Qky QcN.
Open Scope N_scope.
Lemma Yfp6 {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&_&_&_&_&Warm&Group&_)i I.
assert(Row:exists row,List.In row message_access_rows/\record_offset row=i).
{ destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]. }
destruct Row as(row&R& <-);destruct(Ybn _ _ _ _ _ Warm R)as(pre&item&post&Eq& ((Dom&Field) &_)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group item Member)as((Base&Width&Stride&Live) &_).
pose proof(Ycw s hp _ _ _ _ Live Base Stride(Yx item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
exists(Yx item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).
End RegisteredTail.
Theorem Yfp7 input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ycj en msg packet ->reached QG.entry_call start Ycj en ->evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,Yo en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,reached Ycj en Yay after ->table_heap_frame en after hp hp ->
(forall key,List.In key YeGP ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a) ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Name MsgEnd Span Before(Group&Catalog)Tail.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycp _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YeGQ input ctxt s0 k lower en mid frame msg hp D U' P' Root Name
ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower Yay after msg packet).
{ destruct Origin as(site&ls&ret&R&E&V&T&Local&Heap&To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(Yn _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YgM en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
destruct(Tail after last hp Visit Frame Keys OriginAfter(Yn _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Yfp6 en bs tx msg fence first owns Group))MsgEnd Span After)as(Result&Keep).
split;[exact(Ygb last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Result)|].
intros a W;transitivity(memory last a);[exact(f_equal(fun z=>memory z a)Exit)|rewrite(Keep a W);apply(table_older_words _ _ _ _ Frame)].
exact(Before hp Ptr a W).
Qed.
Theorem Yfp8 input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Ycj en msg packet ->reached QG.entry_call start Ycj en ->evaluate(Ycj,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall hp,Yo en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en ->
(forall after last hp,table_heap_frame en after hp hp ->
(forall key,List.In key YeGP ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a) ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Name End Span Before Init Tail.
refine(Yfp7 input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Name End Span Before Init _).
intros after last hp _;exact(Tail after last hp).
Qed.
End QbJl.
Module QbJm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcH Q6E QN QT Qdj QaK QQ Qrn Qe2 QdL Qah QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaY Qaa Qfc Q73 Qabv.
Lemma Yfp9 {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\Yl t=Yl u.
Proof.
intros At E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&X&B&Exit).
destruct(YbNY _ _ _ _ _ _ _ _ _ At E)as(y&z&Y&R&Call&_).
rewrite X in Y;injection Y as<-;rewrite B in Call;injection Call as<-.
exists x,u;split;[exact X|split;[exact R|split;[exact B|rewrite Exit;reflexivity]]].
Qed.
End QbJm.
Module QbJn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcH Q6E QN QT Qdj QaK QQ Qrn Qe2 QdL Qah QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaY Qaa Qfc Q73 QbJm QBZ QadP QtA QadO Qabv Qbl QbY Qi7 Qg2 Qa2 QaB QadN QY QadM Qmi Qe2 QQ QbX Qab QbB QU Qa3 Qae Qad QaF Qak Qas Qard Qarr Qaq QZ.
Lemma YfpA {F}(s t:state 64 F)ret:code s=Yh ->evaluate(YJs,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yl en=Yl s/\ reached YJs s YaY en/\
evaluate(YaY,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed/\(forall key,key<>strlit "perr" ->FLOOKUP(locals handler)key=FLOOKUP(locals s)key) /\ reached YJs s Yj6 handler/\
evaluate(Yj6,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YJs in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yh(strlit "depth0_prepare")=Some([],(YaY,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]YaY ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(YaY,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End QbJn.
Module QM2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaN QcH Q6E QN QT Qdj QaK QQ Qrn Qe2 QdL Qah QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaY Qaa Qfc Q73 QbJm QBZ QadP QtA QadO Qabv Qbl QbY Qi7 Qg2 Qa2 QaB QadN QY QadM Qmi Qe2 QQ QbX Qab QbB QU Qa3 Qae Qad QaF Qak Qas Qard Qarr Qaq QZ QdS QD9 Qe9 QXv Qjz.
Lemma YfpB {F}(s t:state 64 F)ret msg:Ya s(strlit "msg")msg ->code s=Yh ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->exists caller last,reached preparation s YJs caller/\Yl caller=Yl s/\YAf caller/\Ya caller(strlit "msg")msg/\(exists bank,Ya caller(strlit "prep_reservoir")bank/\Yj s msg 48=Word bank) /\
evaluate(YJs,caller)=(Some(panSem.Return ret),last) /\ Yl t=Yl last.
Proof.
intros Nm C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbA1)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YbA1 Y8J panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Y8J s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E&M&Clock).
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(Yb9y,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
pose proof E as Bound.
destruct(Yfp9 _ _ _ _ _ _ _ _ _ R E)as(loaded&u&LoadedValue&R1&B&Mu).
destruct(Yfp9 _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&_&R2&H&Mz).
assert(Shape:shape_of loaded=One).
{ unfold YbA4 in Bound.
rewrite evaluate_eqn in Bound;cbn[evaluate_body]in Bound;rewrite LoadedValue in Bound;lazymatch type of Bound with context[if bool_decide ?cond then _ else _]=>destruct(bool_decide cond)eqn:Sh end;[apply bool_decide_spec in Sh;symmetry;exact Sh|discriminate Bound]. }
destruct(Yfh loaded Shape)as[bank ->].
destruct(YKZ _(strlit "msg")48 bank LoadedValue)as(base&Named&Saved).
assert(Id:base=msg).
{ unfold Ya in Named,Nm;cbn[set_var set_locals dec_clock locals]in Named;rewrite FLOOKUP_UPDATE in Named;change(FLOOKUP(locals s)(strlit "msg")=Some(ValWord base))in Named;rewrite Nm in Named;now injection Named. }
subst base.
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[|split;[|split;[exact H|congruence]]]]]].
all:unfold YAf,Ya in*;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;auto;try exact(eq_sym J).
all:exists bank;split;[reflexivity|exact Saved].
Qed.
Import QbJn.
Definition YfpC {F}(s handler:state 64 F)msg:=exists bank,Ya handler(strlit "prep_reservoir")bank/\Yj s msg 48=Word bank.
Lemma YfpD {F}(s t:state 64 F)ret msg:code s=Yh ->Ya s(strlit "msg")msg ->evaluate(Yay,s)=(Some(panSem.Return ret),t) ->YBS false s s t ret \/exists raised depth finish val,reached Yay s preparation s/\
reached preparation s YaY depth/\Yy depth=Yy s/\
evaluate(YaY,depth)=(Ydy raised val,finish) /\
(if raised then exists h last,reached Yay s Yj6 h/\Yl h=Yl finish/\
evaluate(Yj6,h)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\
FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\YfpC s h msg/\
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->YAf h)else Yd8B false s finish t ret).
Proof.
intros C Msg Run;destruct(Yd9Y s t ret C Run)as[Skip|([] &d&fail&v&Prep&To&Eq&Body&Result&Outcome)].
- now left.
- destruct(YfpB s t ret msg Msg C(Outcome eq_refl))as(caller&last&At&Frame&Snap&Named& (bank&Name&Cell) &Catch&End).
destruct(YfpA caller last ret(YP _ _ C _ _ At)Catch)as(depth&finish&exn&h&Entry&In&Throw&H&Loc&Handler&Back).
right;exists true,depth,finish,exn;split;[exact Prep|split;[exact(Yn _ _ _ _ _ _ At In)|]].
assert(Fr:Yl depth=Yl s)by congruence.
split;[change(Yy(Yl depth)=Yy s);rewrite Fr;reflexivity|split;[exact Throw|]].
exists h,last;split;[exact(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ At Handler))|].
split;[exact H|split;[exact Back|split;[exact End|split]]].
+unfold Ya in Msg,Named;rewrite Loc by discriminate;congruence.
+split;[exists bank;split;[unfold Ya;rewrite Loc by discriminate;exact Name|exact Cell]|].
intro Kept;unfold YAf in*;rewrite Loc by discriminate;rewrite Snap,
(f_equal(@globals _ _)H:globals h=globals finish),Kept,(f_equal(@globals _ _)Frame:globals caller=globals s);reflexivity.
- right;exists false,d,fail,v;exact(conj Prep(conj To(conj Eq(conj Body Result)))).
Qed.
End QM2.
Module QbJo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qap QQ QN QT QU QY QnZ QZ Qf5 Qd2 QbY QbD QxC Qae QaP Qab QbAa QbFC Qa2 Qag Qde Qbl QaF.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qeg Qac QF9 Qgx QzM Qce Qe5 Qah QbFD Q0k.
Theorem YfpE {F}(s t:state 64 F)ev rec ret:mapped s ->Ybh s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y0u s ev(w2n rec+104) ->YjR s ev ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Y0u t ev(w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Q Run.
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
apply(Yf95 last t ev _(f_equal fst End)).
enough(B:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Y0u before ev(w2n rec+104))by(exact(Yfbi before last ev rec ret Fr(proj1 B)(proj2 B)Tail)).
destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdAF s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Data.
split;[rewrite(f_equal snd Data:globals before=globals s);exact Cur|exact(Yf95 s before ev _(f_equal fst Data)Live)].
- destruct(Yhz handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ Body Men)).
pose proof(YdAF s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yy F)Hst)Same)as Data.
assert(Es:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal snd Data:globals st=globals s);exact Ev).
assert(Cs:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Data:globals st=globals s);exact Cur).
assert(Em:Ybh st)by(unfold Ybh;rewrite(f_equal snd Data:globals st=globals s);exact Empty).
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YKU st u ev rec rv(proj1 Mst)Es Cs Hand)))|].
exact(Yf95 u before ev _(f_equal memory Res)
(Yfbh st u ev rec err rv Mst Em Fr Es Cs(Yf95 s st ev _(f_equal fst Data)Live)Loc Hand)).
Qed.
End QbJo.
Module QJh.
Import Qgx Qk1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcN QiL QaR QIG QBZ QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition Y3T {F}(after:state 64 F)(p:prog 64)(en:state 64 F)frame r:Prop:=
(p=YaY/\Yy en=Yy after/\exists raised v,r=Ydy raised v) \/
((p=driver \/p=Yi guestFn_frame_start/\~YjR en frame/\Yfp2 en frame) /\exists v,r=Some(panSem.Return v)).
Section Child.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\len=Yc6 bo arr)).
End Child.
Import QM2 Qav QbFF QbFE Qce QdZ Qcr QbJo Q0k.
Theorem YfpF(track:Prop)(Q:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Q after ->
(forall s t,Yl t=Yl s ->Q s ->Q t) ->
(forall s t h,registered s ->table_heap_frame s t h h ->Yfp3 s t ->Q s ->Q t) ->
(forall st,Q st ->track ->Ygu st frame/\Yj st frame 16=Word(n2w 0)) ->
(forall st rec,Q st ->track ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Y0u st frame(w2n rec+104)) ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall p en r z,Y3T after p en frame r ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->(track ->p=Yi guestFn_frame_start ->Yj en frame 112=Word msg) ->((p=YaY \/p=Yi guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycl en/\Yf96 en frame/\Yj en frame 16=Word(n2w 0) /\YF en frame/\Yj en frame 112=Word msg) ->registered en ->(registered z/\forall a,watch a ->memory z a=memory en a) /\(track ->p=YaY ->Yj z frame 112=Word msg) /\(p=YaY ->Q z) /\(track ->p=Yi guestFn_frame_start ->(forall a,Yfbj frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y0u z frame(w2n rec+104)))) ->
(forall depth finish v handler done,reached Yay after YaY depth ->Yy depth=Yy after ->evaluate(YaY,depth)=(Ydy true v,finish) ->reached Yay after Yj6 handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YAf handler) ->YfpC after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(Yj6,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init InitQ LiftQ HeapQ StackQ VectorQ Away Sites HandlerSite.
set(Good:=fun s=>registered s/\forall a,watch a ->memory s a=memory after a).
assert(Initial:Good after)by(split;[exact Init|reflexivity]).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycp _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yl t=Yl s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(Ygb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)Fm)(W a A)). }
assert(Pass:forall p en r z,Y3T after p en frame r ->reached Yay after p en ->evaluate(p,en)=(r,z) ->(track ->p=Yi guestFn_frame_start ->Yj en frame 112=Word msg) ->((p=YaY \/p=Yi guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycl en/\Yf96 en frame/\Yj en frame 16=Word(n2w 0) /\YF en frame/\Yj en frame 112=Word msg) ->Good en ->Good z/\(track ->p=YaY ->Yj z frame 112=Word msg) /\(p=YaY ->Q z) /\(track ->p=Yi guestFn_frame_start ->(forall a,Yfbj frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y0u z frame(w2n rec+104)))).
{ intros p en r z Kind To Ev StartLink Extra Placed[Reg W].
pose proof(YaO _ _ _ _ To)as T;rewrite Run,Ev in T;cbn[snd]in T.
destruct(Sites p en r z Kind To Ev ltac:(lia)W StartLink Extra Placed Reg)as((End&Same) &SavedLink);split;[|exact SavedLink].
split;[exact End|intros a A;exact(eq_trans(Same a A)(W a A))]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(YgM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(MoveQ:forall s t,registered s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Reg Eq Dom Byte Qs.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(HeapQ s t h Reg _(conj Gl(fun _ _ a _=>f_equal(fun m=>m a)Mem))Qs);constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
assert(Prepared:forall post,reached Yay after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->(track ->Yj post frame 112=Word msg) ->Q post ->Good post ->Good last).
{ intros post To Ev Active PostLink PostQ(Reg&W).
destruct(Yfp4 input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _
D U' P' (Yn _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(Yn _ _ _ _ _ _ To Visit)as ToLaunch.
assert(G:Good en).
{ split;[exact RegEn|intros a A;destruct(Away a A)as(b&len&R&Fit);exact(eq_trans(Older b len a R Fit)(W a A))]. }
assert(Qen:Q en)by exact(LiftQ launch en In(HeapQ post launch h Reg HF Cells PostQ)).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof Geometry as(ActiveEn&Fr&Empty&rec&Name&Low&Gap).
assert(StackEn:track ->Ya5 en frame rec)by(intro Yes;exact(conj ActiveEn(conj Name(conj Empty(proj1(StackQ en Qen Yes)))))).
assert(NameHead:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal(@globals _ _)Fh:globals head=globals mid);exact(Yfbp en mid rec rv Me Name InitRun). }
assert(HeightField:Yevf frame(frame+n2w 16)%w)by(exists 16;split;[cbn;auto|reflexivity]).
assert(HeadFields:(forall a,Yfbj frame a ->memory mid a=memory en a) ->track ->Yj head frame 16=Word(n2w 0) /\YF head frame/\Yj head frame 112=Word msg).
{ intros Keep Yes;split.
- change(Yj(Yl head)frame 16=Word(n2w 0));rewrite Fh.
exact(eq_trans(Keep _(or_introl HeightField))(proj2(StackQ en Qen Yes))).
- split;[change(YF(Yl head)frame);rewrite Fh;exact(Yfbo en mid frame rv Me ActiveEn InitRun)|].
change(Yj(Yl head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(Keep _(or_intror eq_refl))(eq_trans MessageLink(PostLink Yes))). }
assert(Gh:Good head/\(track ->Ycl head/\Yf96 head frame/\Yj head frame 16=Word(n2w 0) /\YF head frame/\Yj head frame 112=Word msg)).
{ destruct(classic(YjR en frame))as[IsQuiet|NQ].
- split.
+destruct(Quiet IsQuiet)as(R&K);split;[exact R|intros a A;destruct(Away a A)as(b&len&Rb&Fit);exact(eq_trans(K b len a Rb Fit)(W a A))].
+intro Yes;split.
2:{ split.
2:{ apply HeadFields;[|exact Yes]. intros a Field.
apply(proj2(YdAH en mid frame rec rv Me Empty ActiveEn Name Fr Gap IsQuiet InitRun)).
exact(proj1(Yfbk frame rec a Fr Gap Field)). }
exists rec;exact(conj NameHead(conj Low(Yf95 mid head frame _(f_equal memory Fh)
(YfpE en mid frame rec rv Me Empty Fr ActiveEn Name(VectorQ en rec Qen Yes Name)IsQuiet InitRun)))). }
exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya5(Yl head)frame rec);rewrite Fh.
exact(YdCM en mid frame rec rv Me Fr Gap(StackEn Yes)IsQuiet InitRun).
- assert(Writer:Y3T after(Yi guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
destruct(Pass _ en _ mid Writer(Yn _ _ _ _ _ _ ToLaunch Entry)InitRun(fun T _=>eq_trans MessageLink(PostLink T)) (fun _=>Qen)ltac:(intros _ Eq;discriminate)G)as(Gmid&_&_&Fields).
split;[exact(Exit mid head Fh Gmid)|intro Yes].
split.
2:{ split;[exists rec;exact(conj NameHead(conj Low(Yf95 mid head frame _(f_equal memory Fh)(proj2(Fields Yes eq_refl)rec Name))))|].
exact(HeadFields(proj1(Fields Yes eq_refl))Yes). }
exact(Yfbq start en mid head lower frame rec rv M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ ToLaunch Head))
(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive))Fh Me(StackEn Yes)Fr Low Gap InitRun(fun a Fld=>proj1(Fields Yes eq_refl)a(or_introl Fld))). }
apply(Exit finish last Fend);refine(proj1(Pass driver head(Some(panSem.Return out))finish _(Yn _ _ _ _ _ _ ToLaunch Head)Drive ltac:(intros _ Bad;discriminate Bad)ltac:(intros[Bad|Bad];discriminate Bad) (fun T _=>proj2 Gh T)(proj1 Gh))).
right;split;[now left|eexists;reflexivity]. }
pose proof(proj1(proj2 Layout))as Active.
change(Good last).
destruct(YfpD after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+intro _T;unfold Yj;rewrite(f_equal fst Same:memory post=memory after);exact Link.
+exact(MoveQ after post Init Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)InitQ).
+exact(Move after post Ma Same(YbD _ _ _ _ At)(Qbg.reached_byte_order _ _ _ _ At)Initial).
- pose proof(Yn _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbD _ _ _ _ Depth)as Dom;pose proof(Qbg.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
assert(Kind:Y3T after YaY depth frame(Ydy raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
destruct(Pass _ _ _ _ Kind Depth Body ltac:(intros _ Bad;discriminate Bad) (fun _=>MoveQ after depth Init Eq Dom Byte InitQ)ltac:(intros _ Bad;discriminate Bad)Gd)as(Gf&DepthLink&Qfinish&_).
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
destruct(HandlerSite depth finish v handler done Depth Eq Body Entry Same Msg Snap SavedBank WordsH Handler RegH)as(RegD&WordsD).
apply(Exit done last End);split;[exact RegD|intros a W;exact(eq_trans(WordsD a W)(WordsH a W))].
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*intro T;unfold Yj;rewrite(f_equal fst Same:memory post=memory finish);exact(DepthLink T eq_refl).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(MoveQ finish post(proj1 Gf)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YQ _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbD _ _ _ _ At)|rewrite Bf,Byte;exact(Qbg.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
Theorem YfpG input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall p en r z,Y3T after p en frame r ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) ->
(forall depth finish v handler done,reached Yay after YaY depth ->Yy depth=Yy after ->evaluate(YaY,depth)=(Ydy true v,finish) ->reached Yay after Yj6 handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YAf handler) ->YfpC after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(Yj6,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(YfpF False(fun _=>True)input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Logic.I(fun _ _ _ _=>Logic.I) (fun _ _ _ _ _ _ _=>Logic.I) (fun _ _ Bad=>False_rect _ Bad) (fun _ _ _ Bad=>False_rect _ Bad)Away _ Handler).
intros p en r z Kind To Ev T W _ _ _ Reg;split;[exact(Sites p en r z Kind To Ev T W Reg)|split;[intros[]|split;[intros _;exact Logic.I|intros[]]]].
Qed.
Theorem YfpH input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->
(forall a,watch a ->exists b len,owns b len/\YB b len a) ->
(forall p en r z,Y3T after p en frame r ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) ->
(forall depth finish v handler done,reached Yay after YaY depth ->Yy depth=Yy after ->evaluate(YaY,depth)=(Ydy true v,finish) ->reached Yay after Yj6 handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") ->
(FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YAf handler) ->evaluate(Yj6,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(YfpG input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away _ _).
- intros p en r z K At Ev Time0 _;exact(Sites p en r z K At Ev Time0).
-
intros depth finish v h done Dp Eq Ev At Same Msg Snap _ _ Ex G;exact(Handler depth finish v h done Dp Eq Ev At Same Msg Snap Ex G).
Qed.
End QJh.
Module QP9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Q3C QdW Qm0 Qd8 Qez Qdh Qar Qep QtL QkS Qhz QeJ Qb7e QIk QXL QVJ Qn0 QaI QaA QaR Qas Qbh QiG Qbq Qae QJ QU QQ Qab Qfd Qev Qa3 QbP Qaz Qb1 QtD Qad Qaq QY Qa9 Qq7 Ql7 QFE QbA Qby QWi.
Open Scope N_scope.
Definition YfpI {F}(s:state 64 F)msg(fence:word 64):=forall i,i=152 \/i=160 ->w2n fence<=w2n(Yaa(memory s)msg i).
Lemma YfpJ {F}(s:state 64 F)msg fence first:YMk s msg fence first ->YfpI s msg fence.
Proof.
intros(top&rows&Ptr&A&High&Low&M&End&Warm&Gr&ND&Bound)i I.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yj s msg 152=Word(Yx r))in R;change(Yj s msg 160=Word(Yx q))in Q.
unfold Yaa,Yj in*;destruct I as[->| ->];[rewrite R;cbn;specialize(Bound r(or_introl eq_refl))|rewrite Q;cbn;specialize(Bound q(or_intror(or_introl eq_refl)))];lia.
Qed.
Lemma YfpK {F}(s:state 64 F)msg fence ws:YfpI s msg fence ->List.Forall2(YaR s msg)message_access_rows ws ->forall r,List.In r ws ->w2n fence<=w2n(Yx r).
Proof.
intros Floor Warm.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yj s msg 152=Word(Yx r))in R;change(Yj s msg 160=Word(Yx q))in Q.
intros item[<-|[<-|[]]];[specialize(Floor 152(or_introl eq_refl))|specialize(Floor 160(or_intror eq_refl))];unfold Yaa,Yj in*;[now rewrite R in Floor|now rewrite Q in Floor].
Qed.
Lemma YfpL {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:Y7 s bs tx msg fence first owns ->Yo s hp ->Ycx parts records zones fence(w2n hp-w2n fence) ->YfpI s msg fence ->YAN s hp parts records zones msg.
Proof.
intros(h&os&fs&ws&H&Al&High&Bs&Tx&Low&M&End&Bg&Tg&Rows&Tr&Warm&Gr&_)Ptr Slab Floor.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
split;[apply(Yeou _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
pose proof(YfpK s msg fence ws Floor Warm)as Bound.
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(Yeou _ _ _ _ _ _ _ Slab).
- pose proof(Bound r I);pose proof(Ypx s hp r p n Ready Seg);lia.
- destruct Ready as(Base&Width&Wide&Live);pose proof(Ycw s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
Theorem YfpM {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->YfpI s msg fence ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)Heat.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tx&Fence&After&Top&_&_&_&_&_&_&_&Fits).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(more:=Yeao parts fence(w2n hp-w2n fence)).
destruct(Yeot s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D&Slab).
assert(Ret:forall p len,Ycx parts records zones p len ->Ycx more records zones p len)by(intros p len R;exact(Yeat _ _ _ _ _ _ _ R)).
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs&TxR&Ce&Bu&Ky);exact(conj(Ret _ _ Bs)(conj(Ret _ _ TxR)(conj(Ret _ _ Ce)(conj(Ret _ _ Bu)(Ret _ _ Ky))))).
- split;[apply(Yeou _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(YfpL s hp more records zones msg fence first bs tx owns Tables H Slab Heat).
Qed.
Import Qm0 QauC Qys.
Theorem YfpN {F}(e s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence top packet bytes:mapped e ->Ya1 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=w2n arr+128 ->w2n bs<=floor ->Yo e fence ->Yo s top ->aligned 3 top ->w2n fence<=w2n top<=w2n Yz ->memaddrs s=memaddrs e ->be s=be e ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory s x=memory e x) ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals s)k=FLOOKUP(globals e)k) ->w2n fence<=w2n packet ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions)Order Below H T A Span Dom Byte Keep Names Gap.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(YejF e s bs pl rows n bo arr tx log buf dir floor h top seg rec zones
M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&Pieces).
assert(Reads:Y46 s top dir seg rec zones(w2n h)).
{ destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index&Global&_&Low&Ready&_).
apply(YeFZ e s h top dir seg seg rec zones(w2n h)index
Dir(YeFY e h dir seg rec zones(w2n h)Dir(N.le_refl _))Pieces Global(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL e s h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Yde e h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia. }
destruct S as(old&fresh&B&Tr&Full&Sep).
destruct(I top old fresh T B Tr Full)as(index&Name&Width&Low&Ready&Apart&Scratch&Safe).
exists top,seg,rec,zones,old,fresh,index.
split;[exact T|split;[exact D|split;[exact B|split;[exact Tr|split;[exact(Y4k s top _ _ Full)|]]]]].
split;[intros r In _;exact(proj1(proj1 Full r In))|].
split;[exact Sep|split;[exact Name|split;[exact Width|split;[exact Low|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split.
- split;[exact Reads|exact(catalog_limit _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir))))))].
- intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia.
Qed.
Import QRk Qca Qan Qbo QZ QfG.
Lemma YfpO {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet bytes msg first owns:bounded_scan_catalog s bs pl rows n bo arr tx log buf ws dir floor fence packet bytes ->Y7 s bs tx msg fence first owns ->YfpI s msg fence ->YbA s msg.
Proof.
intros(h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)
(_&_&_&_&_&_&_&_&_&Fence&_)Heat hp index Ptr Nm Ri b len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(YfpK s msg fence warm Heat Warm r In).
pose proof(Ypx s _ r p k R Piece);lia.
Qed.
Definition YfpP {F}(site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:=forall en packet stop msg first owns,YMk site msg fence first ->table_heap_frame site en packet stop ->
(forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->Y7 en bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->registered_scan_tables en bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\
YbA en msg/\
bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor fence packet(w2n stop-w2n packet) /\
w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg.
Theorem YfpQ {F}(e site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:mapped e ->YeoI e site ->
(forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->Ya1 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->Yo e fence ->w2n YG<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YfpP site bs pl rows n bo arr tx log buf ws dir floor fence.
Proof.
intros M((f&h&Fp&Hp&Span) &Path&Dom&Byte&Globals)Words Group Scan Fence Sponge Ord Floor
en packet stop msg first owns Warm Frame Keys Runtime Owned.
destruct Frame as[Heap Top Al Size BG TG DomEn ByteEn Older].
pose proof(eq_trans(eq_sym Fp)Fence)as E;injection E as<-.
pose proof(eq_trans(eq_sym Hp)Heap)as E;injection E as ->.
assert(C:bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor f packet(w2n stop-w2n packet)).
{ refine(YfpN e en _ _ _ _ _ _ _ _ _ _ _ _ f stop packet _ M Group Scan Ord
ltac:(lia)Fp Top Al ltac:(lia) (eq_trans DomEn Dom)(eq_trans ByteEn Byte)_ _ ltac:(lia)).
- intros x B End;rewrite Older by lia;apply(Words f x Fp);lia.
- intros k[<-|[<-|[<-|[<-|[]]]]];[rewrite BG|rewrite TG|rewrite(Keys _(or_introl eq_refl))|rewrite(Keys _(or_intror(or_introl eq_refl)))];apply Globals;cbn[List.In YhC];tauto. }
assert(Heat:YfpI en msg f).
{ intros i Off;pose proof(YfpJ site msg f first Warm i Off)as K.
destruct Warm as(top&warm&Ptr&A&High&Low&Before&Bound&_).
pose proof(eq_trans(eq_sym Ptr)Heap)as E;injection E as<-.
unfold Yaa in*;rewrite Older;[exact K|destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt top);lia);lia]. }
split;[exact(YfpM en _ _ _ _ _ _ _ _ _ _ _ _ packet _ msg f first owns Runtime Owned ltac:(lia)C Heat)|].
split;[exact(YfpO en _ _ _ _ _ _ _ _ _ _ _ _ f packet _ msg first owns C Runtime Heat)|split;[exact C|]].
destruct Group as(h&old&fresh&Ptr&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)Fp)as E;injection E as<-.
destruct Runtime as(_&_&_&_&_&_&_&_&_&Limit&_).
assert(Pl:w2n pl+64<=w2n h)by(apply(proj2(proj2(Fits pl 64 ltac:(left;right;left;auto))))).
assert(Bo:w2n bo+72<=w2n h)by(apply(proj2(proj2(Fits bo 72 ltac:(left;right;right;right;left;left;right;left;auto))))).
split;lia.
Qed.
Lemma YfpR {F}(site en after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns:YfpP site bs pl rows n bo arr tx log buf ws dir floor fence ->YMk site msg fence first ->table_heap_frame site en packet stop ->table_heap_frame en after hp hp ->
(forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->
(forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals after)k=FLOOKUP(globals en)k) ->Y7 after bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\
YbA after msg) /\w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg.
Proof.
intros Seed Warm[P End Al Span B T D Byte Old] [Start Top Al2 Span2 B2 T2 D2 Byte2 Old2]K J Gr Owned.
pose proof(eq_trans(eq_sym Start)End)as E;injection E as<-.
assert(Frame:table_heap_frame site after packet hp).
{ constructor;try assumption;try congruence;intros a Small;rewrite Old2 by lia;exact(Old a Small). }
destruct(Seed after packet hp msg first owns Warm Frame(fun k I=>eq_trans(J k I)(K k I))Gr Owned)as(Scan&Ix&Bounded&Pl&Bo).
exact(conj(conj Scan Ix)(conj Pl Bo)).
Qed.
End QP9.
Module QEF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbo QY QZ.
Open Scope N_scope.
Import QFE QaI Qas Qfh Qa3 Qaq Qae QaA Qbq QbQ Qad.
Definition Yys {F}(en:state 64 F)msg tab:=Yj en msg 152=Word tab/\Yj en tab 72=Word(n2w 0).
Definition YNu {F}(s:state 64 F)msg(hp:word 64):=exists tab,Yys s msg tab/\w2n msg+176<=w2n tab/\w2n msg+176<=w2n hp/\w2n tab+88<=w2n hp.
Theorem YfpS {F}(s:state 64 F)msg fence first hp:YMk s msg fence first ->Yo s hp ->YNu s msg hp.
Proof.
intros(top&rows&Ptr&A&Max&Floor&Msg&Bound&Bind&Group&Unique&Older)H.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&Slot) &_);change(Yj s msg 152=Word(Yx item))in Slot.
destruct(proj1(proj1 Group item(or_introl eq_refl)))as(L&Width&Wide&Live).
pose proof(Yhi _ _ _ _ _ _ Live L Wide(Yx item)88(or_introl(conj eq_refl eq_refl)))as Size.
pose proof(Older item(or_introl eq_refl))as FloorTab.
exists(Yx item);split;[exact(conj Slot(YcTg _ _ _ _ _ _ Live))|lia].
Qed.
Theorem YfpT {F}(s t:state 64 F)msg hp stop:YNu s msg hp ->table_heap_frame s t hp stop ->YNu t msg stop.
Proof.
intros(tab& (Slot&Head) &FloorTab&Msg&Tab)Frame;pose proof(table_heap_span _ _ _ _ Frame)as Range.
exists tab;split;[|lia];unfold Yys,Yj in*;split;rewrite(table_older_words _ _ _ _ Frame);try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QEF.
Module QPb.
Import QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qac Qaa QQ Qe9 QdL Qe2 Qa4 QaK Qav6 Qic QiL QaR QiG Qys QaA QbF Qar QgF Qae Qvd Q75 QY Qab QZ Qbo QfJ Qad Qai Qcb Qaj QT QN QU QP9 QeJ QfG QFE QbJl QbP Qau QaQ Qas Qbq QaI Qbh Qky QcN QzP QEF.
Open Scope N_scope.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).
Definition YfpU msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall after last frame packet stop,let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA after msg) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->YrP after msg bs ->YNu after msg stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a.
End RegisteredTail.
Theorem YfpV input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall site ls msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),YfpU start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg) ->
(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->YfpP site bs pl rows n bo arr tx log buf ws dir floor fence ->YMk site msg fence first ->YrP site msg bs ->YepC start lower bo arr pl rows n bs ws(set_locals ls(dec_clock site))msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch Tail Earlier ArrTx Seed Warm Recipient
en mid frame packet stop owns registered Origin Root Run Cut Named Room Span Prefix Keys Init.
assert(SiteFrame:table_heap_frame site en packet stop).
{ destruct Prefix as[Ptr Top Al End BG TG Dom Byte Older];constructor;assumption. }
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
refine(Yfp8 input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch
Origin Root Run Cut Named Room Span _ Init _).
{ intros hp Ptr a A;destruct(Seed en packet stop msg first owns Warm SiteFrame(fun key I=>Keys key(or_intror(or_intror I))) (proj1 Init)Owned)as(_&_&_&Pl&Bo).
pose proof(table_heap_after _ _ _ _ SiteFrame)as End;unfold Yo in Ptr,End;rewrite Ptr in End;injection End as<-.
pose proof(Earlier a Pl Bo A);lia. }
intros after last hp Frame Names After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Reg.
assert(Names2:forall key,List.In key[strlit "bal_accounts";Yag false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[]]];apply Names;cbn;tauto. }
destruct(YfpR site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns
Seed Warm SiteFrame Frame(fun key I=>Keys key(or_intror(or_intror I)))Names2(proj1 Reg)Owned)as(Scan&Pl&Bo).
pose proof(Yepi site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as Stop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold Yo in Stop,Before;rewrite Stop in Before;injection Before as<-.
pose proof(Yepi en after msg bs stop stop InEn Frame ltac:(pose proof(table_heap_span _ _ _ _ SiteFrame);lia))as InAfter.
pose proof(YfpS site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(YfpT site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(YfpT en after msg stop stop EntryHead Frame)as AfterHead.
exact(Tail after last frame packet stop After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Scan Pl Bo ArrTx InAfter AfterHead Reg).
Qed.
End QPb.
Module Qwu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJh QPb QtA QbY Qbl Qav QoD Qn1 QeJ QfG QBZ QaI QiG QcN QiL QaR QIG QbJl Qic QaA QbF Qar QgF QfJ Qaq Qe2 QdL Qky Qbo Qae QY QZ Qad QXv QD9 Qg2 Qjz Qabv Qeg QaF Qb4 QaN Qdj Qaa Qac Qah QaV QJ Qaf QG QQ QN QT Qab QaK Qe9 QU Qaj Qai Qbg Qbf Qcb ProtectedGlobal Qag Qa2.
Import QzP QEF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo/\ len=Yc6 bo arr)).
Definition YfpW msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) (after last:state 64 F)(frame packet stop:word 64):=let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Ymf s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
wrapper_packet_origin start lower Yay after msg packet ->reached QG.entry_call start Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl6 after frame ->Yj after frame 112=panSem.Word msg ->Ydf after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->scan after ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->YrP after msg bs ->YNu after msg stop ->registered after ->forall p en r z,
(Y3T after p en frame r \/p=Yj6/\~YAf en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\
~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->reached Yay after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->
(registered z/\forall a,watch a ->memory z a=memory en a) /\
(p=YaY ->(exists v,r=Ydy true v) ->scan en ->scan z).
Definition YfpX msg tx log buf dir floor fence first base watch:=forall after last frame packet stop,YfpW msg tx log buf dir floor fence first base watch after last frame packet stop.
End RegisteredTail.
Theorem YfpY input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->forall msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),base fence(w2n first-w2n fence) ->
(forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg/\exists b len,base b len/\YB b len a) ->YfpX start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YfpU start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P msg tx log buf dir floor fence first base watch SlabBase Watch Writers after last frame packet stop owns registered
Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init.
pose proof(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init)as Sites.
refine(YfpH input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init _ _ _).
- intros a A;destruct(proj2(Watch a Pl Bo A))as(b&len&R&Within);exists b,len;split;[left;exact R|exact Within].
- intros p en r z Kind To Ev Time Reg;exact(proj1(Sites p en r z(or_introl Kind)To Ev Time Reg)).
- intros depth finish v handler done Depth Eq Body Entry Same Msg Snap Handler RegH.
pose proof(YaO _ _ _ _ Entry)as T;rewrite Run,Handler in T;cbn[snd]in T.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
assert(Slab:owns fence(w2n first-w2n fence))by(left;exact SlabBase).
pose proof(Yyd after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)(YbD _ _ _ _ Depth)(Qbg.reached_byte_order _ _ _ _ Depth)Slab Scan)as Sd.
assert(ToHeap:forall s,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns ->registered s).
{ intros s(Gr&hp&parts&records&zones&old&fresh&index&H&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Gr|exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX]. }
pose proof(YaO _ _ _ _ Depth)as A;rewrite Run,Body in A;cbn[snd]in A.
assert(Kind:Y3T after YaY depth frame(Ydy true v))by(left;split;[reflexivity|split;[exact Eq|exists true,v;reflexivity]]).
pose proof(proj2(Sites YaY depth _ finish(or_introl Kind)Depth Body ltac:(lia)(ToHeap depth(proj1 Sd)))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
assert(Sh:registered_scan_tables handler bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA handler msg).
{ refine(Yyd finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YQ _ _ _ _ Body Md)_ _ _ _ Slab Sf);
[exact(f_equal(@memory _ _)Same)|exact(f_equal(@globals _ _)Same)|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)]. }
assert(Active:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbI _ _(@YmU _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Msg).
destruct(classic(YAf handler))as[Match|No].
2:{ assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:YdT frame)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&End&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd9a depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
exact(proj1(Sites Yj6 handler _ done(or_intror(conj eq_refl(conj No(conj Active(conj Hmsg(conj Sh(conj Auth eq_refl)))))))Entry Handler ltac:(lia)RegH)). }
destruct(Ycp _ _ _ U P)as(U' &P').
destruct(YevA start handler done lower frame msg(ValWord frame)bs pl rows n bo arr tx log buf ws dir floor packet _ fence first owns
M(Yae _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Entry)ltac:(pose proof(evaluate_clock _ _ _ _ Handler);lia)
(proj1 Layout)Active Hmsg Match Handler Slab(proj1 Sh)(proj2 Sh))as((Result&_) &Words).
split;[exact(ToHeap done Result)|].
intros a Seen;apply Words;exact(proj1(Watch a Pl Bo Seen)).
Qed.
End Qwu.
Module QbJp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb31 QeJ QZa Q1i QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qob QbT Qaz QxR QE3 Qew QdR QAR Qjw Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import QaH Qaap Qar QaA QaI Qbh Qas2 Qc6 Qgg Qb34 Qoy Qaq Qas QaW Qa9 QbA Qb9 Qae QY Qa3 QZ QaQ QU QbF Ql5 Qbq QbQ QaP.
Import lemmas.
Import Qn0 Qbh Qoy Qf6 Qbd Qw5 QA7 Qbs.
Theorem YfpZ {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall h ws,List.Forall2(YaR s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybd s h r) ->forall r,List.In r ws ->forall b len a,YZ r b len ->YB b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybn s tx _ _ spec Tx Member)as(pre&target&post&Fresh& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yhx s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(front++target::tail))by apply in_elt.
assert(Ne:Yx target<>Yx r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yx front)(map Yx tail)(Yx target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base&Width&Wide&Contents).
destruct(Ycw s hp _ _ _ _ Contents Base Wide b len Seg)as(L&Size&Hi).
exact(Ykr s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi(proj1(Yfk _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End QbJp.
Module QbJq.
Import Qar QaV Qgs Qai QfD QZ Qha Qg3.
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
Import QHq Qcj QbP Qk4 Qig QCn Qb3K QeJ QaR QaA QaI Qar QbF QsG QsO QtL Qbh Qbq QauB Qxz QG Q1i QZ Qac Qab Qd6 Qn0 QfG Qag QRu.
Local Abbreviation allocation:=(YhH false).
Import Qb37 Qb36 Ql7 Qb3L QbJp QSn Qoy.
Theorem Yfpa {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbA t msg.
Proof.
intros owns(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable Member Slot M T K V Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as<-.
destruct(Ybn s tx _ _ spec Tr Member)as(xs&q&ys&Eq& (_&Field) &Fmt&Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Qr:Ybd s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(Ykr s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeq6 s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name(YB9 s t ret M Run(Yag false)ltac:(cbn;tauto))Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L&Size&End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:fresh=fs)by(apply(Yhx s hp hp tx _ _ _ Tr Trow);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]).
apply in_or_app;left;apply in_or_app;right;rewrite<-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End(proj1(Yfk owns q)(proj2(proj1 Gr q BoundQ))_ _ Interval));unfold YB in*;lia.
- intros b k a Seg Cell;destruct Ready as(L&W&Wide&Live).
destruct(Yhi s hp _ _ _ _ Live L Wide b k Seg)as(Lb&Min&End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(Yfk(YZ index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs))))Is);[right|left];assumption.
- exact(YfpZ s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
Qed.
End QbJq.
Module QbJr.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QA7 Qf6 Qas QbA Qa3 Qaq QaH Qae QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qad QT QN Qag Qdu QoX.
Open Scope N_scope.
Import Q2N Qig QkS Qhz QZE Qfd Qdh Qk4 QbP Qcj QDK.
Import alignment.
Local Abbreviation union_body:= (Yi guestFn_htab_union_into).
Import QawE Qw5 QaR QaI QaA QC7 Q21 Qb9 Qcj QbF QG8 Qj7 Qn0 Qep Qez QDs QSn Qb3j.
Local Abbreviation setter:= (Yi guestFn_htab_set).
Import Qb3 QZX QeJ Qb3k QtL QWY QbJq QiI Qic QfJ QfG.
Theorem Yfpb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):let regular:=Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 ->
(forall x,Ycz key(record_key_size spec)x ->exists b len,owns b len/\YB b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA t msg) /\
forall a,Yiy pl bo a ->memory t a=memory s a.
Proof.
intros regular base Sub M Inv Ix Tin Mark Slot Fit Q D K V Run.
assert(Init:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first base)by(exact(conj(YdY s bs tx msg fence first owns base Sub(proj1 Inv))(proj2 Inv))).
assert(Regular:forall b len,regular b len ->owns b len)by(intros;apply Sub;left;now left).
destruct(YerA s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Sub M Inv Tin Mark Slot Fit Q D K V Run)as(Full&Keep).
split;[split;[exact Full|]|].
- exact(Yfpa s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret Init Ix Tin Slot M D K V Run).
- assert(Pl:owns pl 64)by(apply Regular;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Regular;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
intros a[Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia)ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia)Early)as(b&len&O&C).
exact(Keep b len a(Regular b len(or_introl O))C).
Qed.
End QbJr.
Module QbJs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QQ QU Qab QT QN Qic QiI QeJ QfG QaR QaA Qaq Qae QbF Qar QZ QY QgF QdT QcR QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import Qc6 QaQ Qas QbJr Qgg Qb3 Qcm QaW Qbd QcK Qbq QaH QoX Qak Qbv Qag Qb3m Qb7R QdB QSn Qbs QfJ.
Definition Yfpc {F}(x:state 64 F)(bs:word 64):=exists key,Ya x(strlit "addr")key/\88<=w2n key/\w2n key+20<=w2n bs.
Lemma Yfpd(bs key:word 64)(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->88<=w2n key ->w2n key+20<=w2n bs ->Yb6 20 owns key.
Proof.
intros O L U;split;[pose proof(w2n_lt bs);lia|].
intros a(j&J& ->);exists(n2w 88),(w2n bs+80-88);split;[exact O|].
unfold YB;rewrite(YnA key 20 j ltac:(pose proof(w2n_lt bs);lia)J).
change(w2n(n2w 88:word 64))with 88;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem Yfpe {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yah base packet stop b len ->owns b len) ->mapped x ->(field=Ysw \/field=block_reads) ->(exists key,Ya x(strlit "addr")key/\Yb6 20 owns key) ->QJ.entry_call x(strlit "htab_set")(Ym8 field)body ls rt ->evaluate(body,call)=(r,z) ->Yaf r ->scan call ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases(key&Named&Query)En Eval Flow(Gr&Ix).
destruct(YcD x z(strlit "htab_set") (Ym8 field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
destruct(YAl x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
exact(Yfpb call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Build_record_table 8 20 24 32)dst key(n2w 1)v owns Sub M Gr Ix ltac:(left;reflexivity)ltac:(left;reflexivity)Slot(proj1 Query)(proj2 Query)D K V Eval).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;now left).
destruct(YerE call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YaF dst key(n2w 1)v owns Sub M Gr Member Slot(or_introl Query)D K V Eval)as(Full&Keep).
split;[split;[exact Full|]|].
+refine(Yf0W call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first YaF dst key(n2w 1)v _ Ix Member Slot M D K V Eval).
exact(conj(YdY call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
+assert(Pl:owns pl 64)by(apply Sub;left;left;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
intros a[Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(YAT bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia)ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia)Early)as(b&len&O&C).
exact(Keep b len a(Sub b len(or_introl(or_introl(or_introl O))))C).
Qed.
Theorem Yfpf {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah(fun b len=>base b len \/(b=bo/\len=Yc6 bo arr))packet stop in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
mapped x ->(field=Ysw \/field=block_reads) ->Yfpc x bs ->QJ.entry_call x(strlit "htab_set")(Ym8 field)body ls rt ->evaluate(body,call)=(r,z) ->Yaf r ->scan call ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan M Cases(key&Named&Lo&Hi)En Eval Flow Gr.
refine(Yfpe x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ M Cases _ En Eval Flow Gr).
- intros b len[I|I];[left;now left|now right].
- exists key;split;[exact Named|apply(Yfpd bs key owns);try assumption].
left;left;left;left;unfold Ybq;right;right;right;right;right;auto.
Qed.
End QbJs.
Module QbJt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qfb QaU Qbn Qda.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qgg Qyd Q0O QMS Qeb QbC QbE QaNd Q5O Qaa QU Qam Qag ProtectedGlobal Qa2 Qbc.
Import Qbj Qkr QbB QC0 Qbr QcY QzP Qga QMr Qaad QAH Qxj QaA8 Qax QVq QaO Qbw QZ QaL QY QjM QFj QaF Qb3H Qb3I QbJs.
Lemma Yfpg q f args:YYz q=true ->YN q f args ->Yepl f=true/\args=[Var Local(strlit "recipient")].
Proof.
destruct q;cbn[YYz];try discriminate;intros Test Here.
destruct Here as[<- <-];repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[K F];apply bool_decide_spec in K;subst.
apply orb_true_iff in F as[A|A];apply bool_decide_spec in A;subst;vm_compute;split;reflexivity.
Qed.
Theorem Yfph {F}(en u a:state 64 F)ev msg bs q f args body ls rt tab:code en=Yh ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->YrP en msg bs ->reached YaI en q u ->YN q f args ->YYz q=true ->QJ.entry_call u f args body ls rt ->reached body(set_locals ls(dec_clock u))(YkA tab)a ->
(tab=Qgg.Ysw \/tab=block_reads) ->Yfpc a bs.
Proof.
intros C Ev D Link Cells Visit Here Primary En It Cases.
destruct(Yepk en u ev msg bs q f args C Ev D Link Cells Visit Here Primary)as(ptr&Named&Lo&Hi).
destruct(Yfpg q f args Primary Here)as(Name& ->).
pose proof(YP _ _ C _ _ Visit)as Cu.
destruct(Yepr u f body ls rt ptr(strlit "recipient")Cu Named Name En)as(Check&Bind).
exists ptr;split;[|unfold sourceBase in Lo;lia].
apply(Yepu body(set_locals ls(dec_clock u))ptr Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
Qed.
End QbJt.
Module QbJu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QQ Qao Qak Qab QT QN Qay Qfb QaU Qbn Qda.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qgg Qyd Q0O QMS Qeb QbC QbE QaNd Q5O Qaa QU Qam Qag ProtectedGlobal Qa2 Qbc.
Definition Yfpi p:=match p with Seq a _=>Yepg transaction_code a|_=>false end.
Local Abbreviation mark:=(YkA transaction_code).
Local Abbreviation seqmark:=(Seq mark YIy).
Example code_mark_parents:YpW(Yepg transaction_code)seqmark/\YpW Yfpi Ycw4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example make_preserves_buffer:call_global_check(strlit "sk_buf")(preserves_key(strlit "sk_buf")4)(Yi guestFn_sk_make)=true.
Proof. vm_compute;reflexivity. Qed.
Example code_tail_distinct:mark<>YIy/\seqmark<>Yi guestFn_sk_make.
Proof. vm_compute;split;discriminate. Qed.
Lemma Yfpj {F}(start s:state 64 F)buf:code start=Yh ->reached QG.entry_call start mark s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->Ya s(strlit "k")buf.
Proof.
intros C At Buf Fit.
destruct(Yko _ _ _ _ _(proj1 code_mark_parents)C At eq_refl)as(mid&Seen&Edge).
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|exfalso;exact(proj1 code_tail_distinct Bad)].
destruct(Yko _ _ _ _ _(proj2 code_mark_parents)C Seen eq_refl)as(x&Root&Bind).
rewrite(proj1 code_insert_suffix)in Bind.
assert(Cx:code x=Yh)by exact(YP _ _ C _ _ Root).
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct(YcSm _ _ _ _ _ _ _ _ Bind)as[(ls&sh& (vs&A&L&T) &_)|
(b&ls&sh&v&fin& (vs&A&L&T) &Make&_& ->)].
- pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;exfalso;apply(proj2 code_tail_distinct);congruence.
- pose proof(Yaj _ _ _ _ _ _ _ _ _ Cx Fn L)as ->.
change(FLOOKUP(globals fin)(strlit "sk_buf")=Some(ValWord buf))in Buf.
pose proof(YbI(strlit "sk_buf")_(Ybx _ 4)_ make_preserves_buffer(set_locals ls(dec_clock x))fin _ Cx Make)as Stable.
rewrite Stable in Buf;rewrite(YQh(set_locals ls(dec_clock x))fin buf v Cx Buf Fit Make);apply YaS.
Qed.
End QbJu.
Module QbJv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import Qc6 QaQ Qas QbJr QbJu Qgg Qyd Qb3 Qcm QaW Qbd QcK Qbq QaH QoX Qak Qbv Qag.
Local Abbreviation row:=(Build_record_table 40 52 56 8).
Theorem Yfpk {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yah base packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start(YkA transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(Ym8 transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yaf r ->scan call ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At(bs0&Bs0&Sk)En Eval Flow(Gr&Ix).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (Ym8 transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
set(key:=YE bs).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfpj start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YAl x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Yfpb call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop row dst key(n2w 1)v owns Sub Mx Gr Ix Tin ltac:(cbn;tauto)Slot ltac:(change(w2n key+52<=dimword 64);lia)_ Dst Key Val Eval).
- intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YB;rewrite(YnA key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem Yfpl {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah(fun b len=>base b len \/(b=bo/\len=Yc6 bo arr))packet stop in
let call:=set_locals ls(dec_clock x)in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
mapped start ->reached QG.entry_call start(YkA transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(Ym8 transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yaf r ->scan call ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan.
apply(Yfpk start x z body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len[I|I];[left;now left|now right].
Qed.
End QbJv.
Module QDD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QHU QG QT QN QU QQ QJ Qaf Qaa Qaj Qav Qob Qb7 Qa7 Qbv Qgo Qbi Qkh QaT QbT Qao Qbr QgJ QaK Qe9 Qic QcR Q4x Qb3M QiI QgK Qa6 QdI Qam QdT QaR QeJ QfG QaA Qaq Qae QfJ QbF Qar QZ QY Qab Qb1 Qbs Qaz QgF QcN QaU Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yh)as C.
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc4 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(Yo7 input ctxt s0 k out p en D R(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Path To))).
Qed.
Theorem Yfpm {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yah base packet stop b len ->owns b len) ->mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros base scan Sub M(bs0&Name&Key)Pl Bound Early Tx Enter call Eval Flow(Gr&Ix).
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
set(key:=YE bs)in*;assert(Low:w2n bs+80<=w2n key)by(apply YlR;lia).
destruct(YcD x z(strlit "sk_make")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yi guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yjw call z key v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
assert(Own:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Bo72:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Gr)as(h0&os&fs&ws0&Ptr0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits bo 72 Bo72)as(_&_&BoRoom).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Before:w2n key+52<=w2n tx)by lia.
assert(Order:Yak bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
split;[split|].
- exact(YebE call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 M Gr(or_intror(conj eq_refl(conj eq_refl Size)))Low Before Own G D B W).
- refine(Yeq7 call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Order Size G D B W).
exact(conj(YdY call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- intros a[L|[Lo Hi]];apply W;[|right;lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt tx);pose proof(w2n_lt h0);lia);[left|left|right|right];lia.
Qed.
Theorem Yfpn {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah(fun b len=>base b len \/(b=bo/\len=Yc6 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in
mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->scan call ->scan z/\forall a,Yiy pl bo a ->memory z a=memory call a.
Proof.
intros base owns scan.
apply(Yfpm x z args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len[I|I];[left;now left|now right].
Qed.
End QDD.
