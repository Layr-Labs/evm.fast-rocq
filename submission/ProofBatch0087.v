From Candidate Require Import ProofBatch0086 ProofBatch0040 ProofBatch0073 ProofBatch0059 ProofBatch0000 ProofBatch0013 ProofBatch0012 ProofBatch0007 ProofBatch0025 ProofBatch0084 ProofBatch0023 ProofBatch0034 ProofBatch0064 ProofBatch0075 ProofBatch0024 ProofBatch0001 ProofBatch0054 ProofBatch0067 ProofBatch0047 ProofBatch0051 ProofBatch0011 ProofBatch0002 ProofBatch0044 ProofBatch0006 ProofBatch0003 ProofBatch0045 ProofBatch0046 ProofBatch0071 ProofBatch0069 ProofBatch0068 ProofBatch0057 ProofBatch0070 ProofBatch0055 ProofBatch0028 ProofBatch0074 ProofBatch0077 ProofBatch0036 ProofBatch0056 ProofBatch0026 ProofBatch0021 ProofBatch0076 ProofBatch0038 ProofBatch0035 ProofBatch0014 ProofBatch0062 ProofBatch0010 ProofBatch0065 ProofBatch0039 ProofBatch0072 ProofBatch0022 ProofBatch0004 ProofBatch0009 ProofBatch0043 ProofBatch0008 ProofBatch0005 ProofBatch0037 ProofBatch0058 ProofBatch0063 ProofBatch0078 ProofBatch0042 ProofBatch0060 ProofBatch0079 ProofBatch0041 ProofBatch0032 ProofBatch0020 ProofBatch0029 ProofBatch0061 ProofBatch0018 ProofBatch0052 ProofBatch0053 ProofBatch0082 ProofBatch0050 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0083 ProofBatch0049 ProofBatch0085 ProofBatch0081.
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
Module QbIj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIh QbIM Q1M QbIi Qxe Qca Qnr QG QY QJ Qaq SiteTracker QbEn QeN QU Qav Qch QE7 QEQ Q7X QQ QN QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfh9(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "te") && (w2n off=?0) &&(w2n v=?1) |_=>false end.
Definition YQP:=Eval vm_compute in fwd_iter 30(callees Ycy).
Definition YfhA f:=existsb(fun g=>bool_decide(f=g))YQP.
Example sender_scope:forallb(YaG Yfh9 YfhA)(functions guestAst)=true/\ forallb YfhA(callees Ycy)=true/\ excludes_site Yfh9 YfhA Yfh6=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfhB {F} mark(en s:state 64 F)site:forallb(YaG mark YfhA)(functions guestAst)=true ->code en=Yi ->reached Ycy en site s ->mark site=true ->lreach Ycy en site s.
Proof.
intros Closed C Visit Mark;destruct(YfUn _ _ _ _ Visit)as[R|(p&u&f&args&bd&ls&sh&L&Call&E&Path)];[exact R|].
pose proof((proj1(forallb_forall _ _))(proj1(proj2 sender_scope))_(YKs _ _ _ _(lreach_sub _ _ _ _ L)Call))as Member.
pose proof(Yda _ _ _ _ C L)as Cu.
pose proof(YaS mark YfhA Closed bd(set_locals ls(dec_clock u))_ _ Cu(YeL mark YfhA Closed _ _ _ _ _ _ Cu E Member)Path)as Off;congruence.
Qed.
Lemma YfhC input ctxt s0 k en site s xs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->lreach Ycy en site s ->YN site(strlit "htab_set")xs ->exists gate tab stop,sourceBase<=w2n tab/\Ya gate(strlit "written")tab/\Yys gate tab stop 20 24/\ lreach Ycy en Yfh2 gate/\lreach Yfh2 gate site s.
Proof.
intros D start Root R Here.
pose proof(lr0 Ycy en)as P.
rewrite written_prefix_shape in R.
change(lreach Ycy en(Dec(strlit "msg")One Y9c(Dec(strlit "te")One(Yfh3 8)(Dec(strlit "benv")One(Yfh3 0) (DecCall(strlit "written")One(strlit "htab_new")Yfg0 Yfh2))))en)in P.
do 3(adv P R Here).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(cb&cl&cr&created_value&fin&NewEntry&Run&_&P1&R1)];[notsite Here|].
destruct(Yfgz input ctxt s0 k _ _ _ _ _ _ _ _ D(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ P))NewEntry Run)as(tab&stop& -> &Base&New).
lazymatch type of R1 with lreach _ ?gate _ _=>exists gate,tab,stop end;split;[exact Base|split;[apply YqC|split;[exact New|exact(conj P1 R1)]]].
Qed.
Theorem YfhD input ctxt s0 k en site s xs b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->reached Ycy en site s ->Yfh9 site=true ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->exists hp r,YIb(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct sender_scope as(Closed&Children&Tail).
destruct(YfhC input ctxt s0 k en site s xs D Root(YfhB Yfh9 en s site Closed(proj1 Me)Visit Mark)Here)as(gate&tab&stop&Base&Written&New&P1&R1).
rewrite written_first_site in P1,R1.
destruct(tseq _ _ _ _ _ _ _ P1 R1)as[(-> &_)|[At|(z&Run1&P2&R2)]];[discriminate Mark| |].
2:{ pose proof(YaS Yfh9 YfhA Closed _ _ _ _(Yda _ _ _ _(proj1 Me)P2)Tail(Yaa _ _ _ _ R2));congruence. }
destruct(lreach_first _ _ _ _ At)as[(-> & ->)|(p&u&L&_)];[|inversion L].
destruct Here as[_<-].
eapply Yfh1;[exact Ms|exact Base|exact Written|exact New|exact Enter].
Qed.
End QbIj.
Module QbIk.
Import Qat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qae Qa0 Qde QaT Qbk QQ QJ Qab QU Qad QT QN Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt Qawe Qawg QVW QUW Qca Qab.
Import Parameters SourceSemantics.
Import QaP Qawj.
Import QbIM QzU QlN QkV QbIN Qxe QbJ.
Import asm.
Import panLang.
Import Q1M QbIL Qao.
Import extra.
Import QOa QbIi Qlf Qd0.
Local Opaque evaluate Yi.
Definition YfhE:=Yfh3 32.
Definition recipient_guard:exp 64:=Cmp asm.Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Definition YfhF:=If recipient_guard(Yffx YfhE)Skip.
Definition YfhG:=match Yfh6 with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Definition value_args:=match Yfh6 with DecCall _ _ _ args _=>args|_=>[]end.
Example recipient_prefix_shape:Yfh6=DecCall(strlit "vz")One(strlit "u256_is_zero")value_args(Seq YfhF YfhG).
Proof. reflexivity. Qed.
Local Opaque YfhG value_args.
Definition YTn {F}(s t:state 64 F) (tab:word 64):=Yfg3 s t/\memaddrs t=memaddrs s/\be t=be s/\ (exists hp top,Yn s hp/\Yn t top/\w2n hp<=w2n top) /\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Lemma YfhH {F}(s t:state 64 F)tab:Yfg5 s tab ->sourceBase<=w2n tab ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top<=w2n Yy/\ forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->Yfg5 t tab.
Proof.
intros(h&ar&H&A&Max&Ct&Sep)Base D B Move;destruct(Move h H)as(top&Ptr&Al&Size&Keep).
exists top,ar;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|split;[|exact Sep]]]].
refine(Yf3 s t h top tab 20 24 3 ar Ct(proj1 Size) (YbbJ _(or_introl eq_refl))eq_refl D B _).
intros b n a Seg In;apply Keep;pose proof(YhH s h tab 20 24 ar Ct Base ltac:(lia)b n Seg)as(_&_&Bound).
unfold YA in In;lia.
Qed.
Lemma YfhI {F} root(start s t:state 64 F)raised ret tab ptr:mapped s ->Yfg5 s tab ->Ya s(strlit "written")tab ->(forall v,eval s YfhE=Some v ->v=ValWord ptr) ->sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->reached root start(Seq YfhF YfhG)s ->evaluate(Seq YfhF YfhG,s)=(YdK raised ret,t) ->exists v,reached root start YfhG v/\evaluate(YfhG,v)=(YdK raised ret,t) /\ locals v=locals s/\Yfg5 v tab/\YTn s v tab.
Proof.
intros M State W Read Base Fit At E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YfhF,s))as[[r|]v]eqn:Opt.
{ injection E as ->_;destruct raised.
- exfalso;unfold YfhF in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate Opt;destruct(negb _);[|rewrite evaluate_eqn in Opt;discriminate Opt].
exact(YbNj(strlit "htab_set") [Var Local(strlit "written");YfhE;Const(n2w 1)]None(YnQ 12(strlit "htab_set")ltac:(vm_compute;reflexivity))s v ret(proj1 M)Opt).
- exfalso;unfold YfhF in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _);[exact(Ync(Yffx YfhE)eq_refl s v ret Opt)|rewrite evaluate_eqn in Opt;discriminate]. }
exists v;split;[eapply reached_child;[exact At|apply seq_right_run;exact Opt]|split;[exact E|]].
unfold YfhF in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt;destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- assert(Key:eval s YfhE=Some(ValWord ptr)).
{ destruct(Qaz.YbM _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YfhE;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YfhE)as[a|]eqn:R in Args;[rewrite(Read a R)in R;exact R|discriminate Args]. }
destruct(Yfg7 s v tab ptr _ M W Key Base Fit State Opt)as(Sv&G&L&Grow&Keep).
destruct(evaluate_invariants _ _ _ _ Opt)as(D&_&B&_);exact(conj L(conj Sv(conj G(conj D(conj B(conj Grow Keep)))))).
- rewrite evaluate_eqn in Opt;injection Opt as<-;split;[reflexivity|split;[exact State|]].
destruct State as(h&ar&H&_);split;[intros k In;reflexivity|split;[reflexivity|split;[reflexivity|split;[exists h,h;auto using N.le_refl|intros;reflexivity]]]].
Qed.
End QbIk.
Module QbIl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIh QbIi QbIL Qxe QbIj QbIk QOa Qbf Qae Qnr QG QJ Qaq SiteTracker QeN QU Qav QE7 QEQ Q7X QQ QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfhJ(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "msg") && (w2n off=?32) &&(w2n v=?1) |_=>false end.
Example recipient_scope:forallb(YaG YfhJ YfhA)(functions guestAst)=true/\ excludes_site YfhJ YfhA YfhG=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfhK input ctxt s0 k en site s xs b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->reached Ycy en site s ->YfhJ site=true ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->exists hp r,YIb(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct recipient_scope as(Closed&Tail).
destruct(YfhC input ctxt s0 k en site s xs D Root(YfhB YfhJ en s site Closed(proj1 Me)Visit Mark)Here)as(gate&tab&stop&Base&Written&New&P&R).
pose proof(path_mapped _ _ _ _ Me(Yaa _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[At|(z&Run1&P2&R2)]];[discriminate Mark| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> &_)|(? & ? &L&_)];[discriminate Mark|inversion L]. }
destruct(Yffy _ _ _ _ _ Mg Written New Run1)as(_&Loc&Ptr&Owned&_).
pose proof New as(_&Al&Size&_).
pose proof(Yfg6 z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YI _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[discriminate Mark|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(Yb2 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yn cond stop)by(unfold Yn;rewrite Gl;exact Ptr).
assert(Sc:Yfg5 cond tab).
{ apply(YfhH z cond tab State Base Dom Byte).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> &_)|[At|(u&_&P4&R4)]];[discriminate Mark| |].
2:{ pose proof(YaS YfhJ YfhA Closed _ _ _ _(Yda _ _ _ _(proj1 Me)P4)Tail(Yaa _ _ _ _ R4));congruence. }
unfold YfhF in At.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> &_)|(w&_&_&In)];[discriminate Mark|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? &L&_)];try solve[inversion L|discriminate Mark].
destruct Here as[_<-];eapply Yfh0;[exact Ms|exact Base|exact Wc|exact Sc|exact Enter].
Qed.
End QbIl.
Module QbIm.
Import Qat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qae Qaa Qa0 Qde QaT Qbk QZ QQ QJ Qab QU Qad QT QN Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt Qawe Qawg QVW QUW Qca Qab.
Import Parameters SourceSemantics.
Import QaP Qawj Qfi Qq9 QgI.
Import QbIM QlN QkV QbIN Qxe QbJ.
Import asm.
Import panLang.
Import Qa4 Q1M QbIL Qao.
Import extra.
Import QOa QbIi Qlf Qba Qbj QbIk QCY Qbf.
Local Opaque evaluate Yi.
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example zero_safe:evm_safe_callee 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfhL {F} root(start s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbG u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y9c=Some(ValWord msg) ->YsE s msg bs ->reached root start Ycy s ->evaluate(Ycy,s)=(YdK raised ret,t) ->exists tab gate last te ben,Yn s tab/\Yfg5 gate tab/\scan gate/\YTn s gate tab/\ reached root start YfhG gate/\evaluate(YfhG,gate)=(YdK raised ret,last) /\Yl t=Yl last/\ Yj s msg 8=Word te/\Yj s msg 0=Word ben/\ Ya gate(strlit "written")tab/\Ya gate(strlit "msg")msg/\Ya gate(strlit "te")te/\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd(ptr&Lower&Upper&_&Recipient)Root Run.
destruct(Yfh8 root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)as(tab&stop&gate&outer&te&ben&H&Hp&Al&Size&W&Ready&Sg&Visit&Tail&Frame&Names&Tv&Bv&Lm&Lt&Lb&Keep).
pose proof(proj1(proj1 Gr))as(base&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(C:code gate=Yi)by(rewrite(Ymf _ _ _ _ Visit),<-(Ymf _ _ _ _ Root);exact(proj1 M)).
assert(D:memaddrs gate=memaddrs s)by(rewrite(YbJ _ _ _ _ Visit),(YbJ _ _ _ _ Root);reflexivity).
assert(B:be gate=be s)by(rewrite(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yfg6 gate tab stop Hp Al(proj2 Size)ltac:(lia)Ready)as State.
rewrite recipient_prefix_shape in Visit,Tail.
destruct(Yd68 raised root start gate outer(strlit "vz")One _ _ _ ret C(YnQ 2 _ zero_safe)Visit Tail)as(vs&p&ls&rt&val&mid&last&Args&Look&Call&E&Next&RunIf&Finish).
set(v:=set_var(strlit "vz")val(set_locals(locals gate)mid))in*.
rewrite C in Look.
pose proof(Yb2 2 _ zero_reader vs p ls rt Look(set_locals ls(dec_clock gate))mid _ C E)as Data.
assert(Mem:memory v=memory gate)by(exact(f_equal fst Data)).
assert(Gl:globals v=globals gate)by(exact(f_equal snd Data)).
destruct(evaluate_invariants _ _ _ _ E)as(Dv&_&Bv' &_).
assert(Mv:mapped v)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|change(memaddrs mid=ordinaryDomain);rewrite Dv;change(memaddrs gate=ordinaryDomain);rewrite D;exact(proj2 M)]).
assert(Hv:Yn v stop)by(unfold Yn;rewrite Gl;exact Hp).
assert(Sv:Yfg5 v tab).
{ apply(YfhH gate v tab State ltac:(lia)Dv Bv').
intros h Hh;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
exists stop;split;[exact Hv|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Loc:forall k,k<>strlit "vz" ->FLOOKUP(locals v)k=FLOOKUP(locals gate)k).
{ intros k Ne;unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Msg:Ya v(strlit "msg")msg)by(unfold Ya;rewrite Loc by discriminate;exact Lm).
assert(Wv:Ya v(strlit "written")tab)by(unfold Ya;rewrite Loc by discriminate;exact W).
assert(Rv:forall z,eval v YfhE=Some z ->z=ValWord ptr).
{ change(forall z,eval v(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some z ->z=ValWord ptr).
intros z E0;change(match eval v(increment(strlit "msg")(n2w 32))with|Some(Val(Word a))=>mem_load One a(memaddrs v)(memory v)(structs v)|_=>None end=Some z)in E0.
rewrite(Ybh _ _ _ _ Msg)in E0;cbn[mem_load mem_load_f]in E0.
cbn[ValWord]in E0;destruct(classical_dec _)in E0;try discriminate E0.
unfold Yj in Recipient;rewrite Mem,Keep in E0 by(left;rewrite Yo by(pose proof(w2n_lt tab);lia);lia).
rewrite Recipient in E0;injection E0 as<-;reflexivity. }
destruct(YfhI root start v last raised ret tab ptr Mv Sv Wv Rv Lower ltac:(lia)Next RunIf)as(z&At&End&Lz&Sz&Gz&Dz&Bz& (hv&hz&Pv&Pz&Growth) &Kept).
unfold Yn in Hv,Pv;rewrite Hv in Pv;injection Pv as<-.
pose proof Sz as(h&ar&Ph&Az&Hz&_);unfold Yn in Ph,Pz;rewrite Pz in Ph;injection Ph as<-.
assert(Old:forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory z a=memory s a).
{ intros a Out;rewrite Kept by exact Out;rewrite Mem;apply Keep;lia. }
assert(G:Yfg3 s z)by(intros k I;rewrite(Gz k I),Gl;exact(Names k I)).
assert(Dend:memaddrs z=memaddrs s)by(exact(eq_trans Dz(eq_trans Dv D))).
assert(Bend:be z=be s)by(exact(eq_trans Bz(eq_trans Bv' B))).
assert(Scan:scan z).
{ refine(Yemg s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab hz 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H Pz Az ltac:(lia)G Dend Bend _);intros;apply Old;tauto. }
exists tab,z,last,te,ben;split;[exact H|split;[exact Sz|split;[exact Scan|split]]].
- split;[exact G|split;[exact Dend|split;[exact Bend|split;[exists tab,hz;split;[exact H|split;[exact Pz|lia]]|exact Old]]]].
- split;[exact At|split;[exact End|split;[exact(eq_trans Frame Finish)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in*;rewrite Lz;repeat split;rewrite Loc by discriminate;assumption.
Qed.
End QbIm.
Module QbIn.
Import Qat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qae Qa0 Qde QaT Qbk QZ QQ QJ Qab QU QT QN Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt Qawe Qawg QVW QUW Qca Qab.
Import Parameters SourceSemantics.
Import QaP Qawj Qfi QgI.
Import QbIM QkV QbIN Qxe QbJ.
Import asm.
Import panLang.
Import Qa4 Q1M QbIL Qao.
Import extra.
Import QOa QbIi Qlf Qd0 Qba Qbj QbIk QCY QbIm.
Local Opaque evaluate Yi.
Definition Yj5:=match YfhG with DecCall _ _ _ _ q=>q|_=>Skip end.
Example second_binding_shape:YfhG=DecCall(strlit "set_for")One(strlit "htab_new")Yfg0 Yj5.
Proof. reflexivity. Qed.
Local Opaque Yj5.
Theorem YfhM {F} root(start s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbG u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y9c=Some(ValWord msg) ->YsE s msg bs ->reached root start Ycy s ->evaluate(Ycy,s)=(YdK raised ret,t) ->exists written second stop gate last te ben,Yn s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\ YBF gate Ym7 written 20 24 second/\Yys gate second stop 20 24/\scan gate/\YTn s gate written/\ reached root start Yj5 gate/\evaluate(Yj5,gate)=(YdK raised ret,last) /\Yl t=Yl last/\ Yj s msg 8=Word te/\Yj s msg 0=Word ben/\ Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ Ya gate(strlit "msg")msg/\Ya gate(strlit "te")te/\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd Rec Root Run.
destruct(YfhL root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec Root Run)as(tab&gate&outer&te&ben&H&State&Sg& (Names&D&B&Grow&Keep) &At&Tail&Frame&Tv&Bv&W&Lm&Lt&Lb).
assert(Mg:mapped gate).
{ split;[rewrite(Ymf _ _ _ _ At),<-(Ymf _ _ _ _ Root);exact(proj1 M)|rewrite D;exact(proj2 M)]. }
pose proof(proj1(proj1 Gr))as(base&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Rec as(ptr&Lower&Upper&_).
assert(Base:sourceBase<=w2n tab)by lia.
rewrite second_binding_shape in At,Tail.
destruct(Yfg4 root start gate outer(strlit "set_for")Yj5 raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Mg Sg Own At Tail)as(second&stop&z&last&Hp&Sf&New&Sz&Atz&End&Fz&Nz&Loc&Kept).
pose proof New as(Pz&Az&Size&_).
pose proof(YeiU gate Ym7 tab 20 24 second State Base ltac:(lia)Hp)as Within.
assert(Dz:memaddrs z=memaddrs gate)by(rewrite(YbJ _ _ _ _ Atz),(YbJ _ _ _ _ At);reflexivity).
assert(Bz:be z=be gate)by(rewrite(reached_byte_order _ _ _ _ Atz),(reached_byte_order _ _ _ _ At);reflexivity).
assert(Ret:YBF z Ym7 tab 20 24 second).
{ refine(YeiV gate z _ _ _ _ 3 second Within Base ltac:(lia) (YbbJ _(or_introl eq_refl))eq_refl Dz Bz _ _).
- intros h Hh;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-;exists stop;split;[exact Pz|split;[exact Az|lia]].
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
End QbIn.
Module QbIo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRk Qke Qaw Qah QG QQ QT QJ QbIM Qca Qa7 Qau Qlf Qnr QbIg QU Qac Qd0.
Open Scope N_scope.
Local Opaque evaluate.
Import QbIh QGV QOa QbIk QbIn QaEe Qab Qae.
Theorem YfhN input ctxt s0 k s b ls rt rv fin written:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YfhG s ->Yfg5 s written ->sourceBase<=w2n written ->Ya s(strlit "written")written ->QJ.entry_call s(strlit "htab_new")Yfg0 b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->let gate:=set_var(strlit "set_for")rv(set_locals(locals s)fin)in exists second,rv=ValWord second/\w2n written+88<=w2n second/\YiQ gate written second/\ Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second.
Proof.
intros D start At State Base Named Enter Run gate.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite second_binding_shape in At;destruct constructor_heap_checks as(W&I&B).
destruct(Ydad start s Yfgy(DecCall(strlit "set_for")One(strlit "htab_new")Yfg0 Yj5)M(Yab _ _ _ D)W I eq_refl eq_refl B eq_refl At)as(second&Ptr&Base2&High&Align).
destruct(Yfg1 s b ls rt(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y4l(set_locals ls(dec_clock s))fin second 20 24 4 rv Ms Ptr Base2 High Align ltac:(vm_compute;reflexivity)K Cap Run)as(-> &stop&New).
pose proof New as(End&Al&Size&_).
pose proof(YeiU s Ym7 written 20 24 second State Base ltac:(lia)Ptr)as Within.
assert(Order:w2n written+88<=w2n second).
{ destruct Within as(h&ar&_&_&_&_&_&Bound);exact(Bound written 88(or_introl(conj eq_refl eq_refl))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Old:YBF gate Ym7 written 20 24 second).
{ refine(YeiV s gate _ _ _ _ 3 second Within Base ltac:(lia) (YbbJ _(or_introl eq_refl))eq_refl Dom Byte _ _).
- intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exists stop;split;[exact End|split;[exact Al|lia]].
- intros cell _ Low;exact(YbnB(set_locals ls(dec_clock s))fin second _ Ms Ptr High Run cell Low). }
exists second;split;[reflexivity|split;[exact Order|split;[exact(Yfg8 gate written second stop Base Order Old New)|]]].
unfold gate,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Named|reflexivity].
Qed.
End QbIo.
Module QbIp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIi QbIL Qxe QbIj QbIk QOa Qbf Qae Qnr QG QY QJ Qaq SiteTracker QeN QU QE7 QEQ Q7X QQ QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qaz QbIl QbIo QGV QbIn.
Definition YfhO {F}(en:state 64 F):=forall u tab value,lreach Ycy en(Seq YfhF YfhG)u ->Ya u(strlit "written")tab ->eval u YfhE=Some value ->exists ptr,value=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab.
Lemma YfhP {F}(s t:state 64 F)tab:mapped s ->Yfg5 s tab ->Ya s(strlit "written")tab -> (forall v,eval s YfhE=Some v ->exists ptr,v=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab) ->evaluate(YfhF,s)=(None,t) ->Ya t(strlit "written")tab/\Yfg5 t tab.
Proof.
intros M State W Keys Opt;unfold YfhF in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(Qaz.YbM _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YfhE;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YfhE)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr& -> &Lo&Hi).
destruct(Yfg7 s t tab ptr _ M W R Lo Hi State Opt)as(Sv&_&Names&_).
split;[unfold Ya;rewrite Names;exact W|exact Sv].
- rewrite evaluate_eqn in Opt;injection Opt as<-;auto.
Qed.
Theorem YfhQ input ctxt s0 k en site s xs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->lreach Ycy en site s ->YN site(strlit "htab_set")xs ->Yfh9 site=false ->YfhJ site=false ->YfhO en ->exists gate written second,lreach Ycy en Yj5 gate/\lreach Yj5 gate site s/\ w2n written+88<=w2n second/\YiQ gate written second/\ Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second.
Proof.
intros D start Root Lex Here Sender Recipient Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
destruct(YfhC input ctxt s0 k en site s xs D Root Lex Here)as(gate&tab&stop&Base&Written&New&P&R).
pose proof(path_mapped _ _ _ _ Me(Yaa _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[At|(z&Run1&P2&R2)]];[notsite Here| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> &_)|(? & ? &L&_)];[discriminate Sender|inversion L]. }
destruct(Yffy _ _ _ _ _ Mg Written New Run1)as(_&Loc&Ptr&Owned&_).
pose proof New as(_&Al&Size&_).
pose proof(Yfg6 z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YI _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[notsite Here|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(Yb2 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yn cond stop)by(unfold Yn;rewrite Gl;exact Ptr).
assert(Sc:Yfg5 cond tab).
{ apply(YfhH z cond tab State Base Dom Byte).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> &_)|[At|(u&Opt&P4&R4)]];[notsite Here| |].
{ unfold YfhF in At;destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> &_)|(w&_&_&In)];[notsite Here|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? &L&_)];try solve[inversion L|discriminate Recipient|notsite Here]. }
pose proof(path_mapped _ _ _ _ Me(Yaa _ _ _ _ P3))as Mc.
destruct(YfhP cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(Wu&Su).
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> &_)|(body&ls&rt&bound_value&fin&Enter&Run&_&P5&R5)];[notsite Here|].
destruct(YfhN input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second&Id&Order&Pair&First&Second).
eexists;exists tab,second;exact(conj P5(conj R5(conj Order(conj Pair(conj First Second))))).
Qed.
End QbIp.
Module QbIq.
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
Import QhT Qae Qad QU QT QN QJ Qax.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEe Qco QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import SiteTracker Qkz QjZ QCz.
Import QbEr Q1p Qxe.
Import QbEs.
Import QbEw QEg.
Import Qiq QaZg QCA QaE.
Local Opaque evaluate Yi guestAst.
Import QbEx Qk1 Qaxf Qbc Qd8 QaN QbJ.
Definition YfhR del:=Dec(strlit "klen")One Yd2V(YcyY(YfVW del)).
Lemma YfhS {F}(en u:state 64 F)del hp log count tab x y addr de dv dst v:code en=Yi ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->w2n count<YbN ->w2n log+YP<=w2n addr ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfhR del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J N Room Fit T Old L Dest Value.
apply YmB in L;destruct L as[[Eq _]|(vv&Read&Sh&L)];[discriminate Eq|].
destruct(YePz vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in*.
apply Yf9 in L;destruct L as[[Eq _]|(pc&ls&rt&val&z&Entry&Alloc&Sh1&Got&L)];[discriminate Eq|].
destruct Entry as(vs&Av&Look&Tick).
assert(Klen:Ya e(strlit "klen")bytes)by apply YaT.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as<-.
change(code e=Yi)in C;unfold lookup_code in Look;rewrite C,Yex in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C eq_refl Alloc)as(base&Ptr&Bound&Limit& -> &Mem&G)end.
change(Yn en base)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in*.
apply Yew in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
assert(K:Ya a(strlit "kc")hp)by apply YaT.
assert(B:Ya a(strlit "klen")bytes)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
destruct(QhT.copy_call_range a after(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)Ca K ltac:(rewrite n2w_w2n;exact B)ltac:(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yac hp bytes));lia)Copy)as(Loc&_).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ YBQ YcyX eq_refl a after _ Ca Copy).
change(globals a=globals en|+(strlit "heap_ptr",ValWord(Yac hp bytes)))in G.
apply(YfVX after u del log count tab hp x y addr de dv dst v);try assumption.
- rewrite Gl,G,FLOOKUP_UPDATE;exact J.
- rewrite Gl,G,FLOOKUP_UPDATE;exact N.
- unfold Ya;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold Ya;rewrite Loc;exact K.
- rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old.
Qed.
End QbIq.
Module QsM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QeB QT Qag Qav QaV Qke QaE Qbg QQ QfT Qaf QJ QN QRk QG Qlq Qae Qad.
Open Scope N_scope.
Local Definition Y3x(p:prog 64):bool:=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get") |_=>false end.
Local Definition YfhT allowed:=filter(fun d=>cut_entry Yd7 Y3x(fun f=>existsb(fun e=>bool_decide(f=fst e))allowed)d)allowed.
Local Fixpoint before_journal_functions fuel allowed:=match fuel with O=>allowed|S n=>before_journal_functions n(YfhT allowed)end.
Local Definition YfhU:=Eval vm_compute in List.map fst(before_journal_functions 12(filter(fun d=>YOC(fst d))(functions guestAst))).
Local Definition YfhV f:=existsb(fun n=>bool_decide(f=n))YfhU.
Local Example journal_entry_checks:forallb(YaG Y3x Qke.writer_family)(functions guestAst)=true/\ forallb(YaG Y3x YjP)(functions guestAst)=true/\ excludes_site Y3x YjP Ygu=true/\ forallb(cut_entry Yd7 Y3x YfhV)(functions guestAst)=true/\ Yft Yd7 Y3x YfhV QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_bodies_marked:Y3x(Yh guestFn_jset)=true/\ Y3x(Yh guestFn_jdel)=true/\ Yft Yd7 Y3x YfhV(Yh guestFn_jset)=false/\ Yft Yd7 Y3x YfhV(Yh guestFn_jdel)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YfhW {F}(start s:state 64 F)body:mapped start ->base_addr start=n2w sourceBase -> (body=Yh guestFn_jset \/body=Yh guestFn_jdel) ->reached QG.entry_call start body s ->exists hp log,Yn s hp/\w2n hp<=w2n Yy/\ w2n log+YP<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)).
Proof.
intros Map Base Kind At.
destruct journal_bodies_marked as(SetMarked&DeleteMarked&SetCut&DeleteCut).
destruct journal_entry_checks as(Writers&Init&First&Closed&Good).
assert(Mark:Y3x body=true)by(destruct Kind as[->| ->];assumption).
assert(Bad:Yft Yd7 Y3x YfhV body=false)by(destruct Kind as[->| ->];assumption).
destruct(Ydad start s Y3x body Map Base Writers Init eq_refl eq_refl First Mark At)as(hp&Heap&_&Hi&_).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 Map)Good Bad At)as(q&st&Q&Prefix&Suffix).
pose proof(Yc3 Yd7 _ _ _ _(proj1 Map)Prefix Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yz5 start st Map Base Prefix)as(buf&log&stop& (_&J&Cap&_) &_&Bounds).
pose proof(YJ _ _(proj1 Map)_ _ Prefix)as Code.
assert(Keep:forall key,Y7r key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yaj _ _ All _ _ _ _ Code Stable Suffix)). }
destruct journal_globals_fixed as[J0 C0].
exists hp,log;rewrite(Keep _ J0),(Keep _ C0);repeat(first[assumption|split]);lia.
Qed.
End QsM.
Module QbIr.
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
Import Qae Qad QU QT QN QJ Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEe Qco Qah QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import SiteTracker Qkz QjZ QCz.
Import QbEr Q1p Qaw Qxe QQ.
Import QbEs.
Import QbEw QEg.
Import QwT Qiq QCA QaE.
Local Opaque evaluate Yi guestAst.
Import Qaxf QaN Qbf QbJ Qaxi.
Import QbIq QsM.
Definition YMt(del:bool):=Yh(if del then guestFn_jdel else guestFn_jset).
Definition YfhX(del:bool):=if del then YeJa else journal_guard.
Definition YfhY del:=Seq(YfhX del)(YfhR del).
Definition YfhZ(del:bool):=if del then Seq Y46(YfhY true)else YfhY false.
Lemma Yfha {F}(en u:state 64 F)del hp log tab x y addr de dv dst v:code en=Yi ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->w2n log+YP<=w2n addr ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfhY del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J Cap Fit T Old L Dest Value.
apply Yew in L;destruct L as[[Eq _]|[L|(after&Guard&L)]];[discriminate Eq|destruct del;sfree L|].
assert(Gr:after=en/\exists n,FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbN).
{ destruct del;[exact(YeJb _ _ _ C Cap Guard)|exact(Yd2R _ _ _ C Cap Guard)]. }
destruct Gr as(-> &n&N&Room).
exact(YfhS en u del hp log n tab x y addr de dv dst v C Hp Hi J N Room Fit T Old L Dest Value).
Qed.
Lemma Yfhb {F}(s t:state 64 F):evaluate(Y46,s)=(None,t) ->t=s.
Proof.
intros G;rewrite evaluate_eqn in G;cbn[Y46 evaluate_body]in G;destruct(eval s YeJc)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G; [rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;discriminate G|rewrite evaluate_eqn in G;now injection G].
Qed.
Theorem Yfhc input ctxt s0 k del en u tab addr de dv dst v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YMt del)en ->Ya en(strlit "t")tab ->scratchStart<=w2n addr ->lreach(YMt del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin T High L Dest Value.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Origin)as C.
destruct(YfhW start en(YMt del)M(Yab _ _ _ D)ltac:(destruct del;[right|left];reflexivity)Origin)as(hp&log&Hp&Hi&Log&J&Cap).
assert(Form:YMt del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get") [Var Local(strlit "t");Var Local(strlit "key")](YfhZ del))by(destruct del;reflexivity).
rewrite Form in L;apply Yf9 in L;destruct L as[[Eq _]|(pc&ls&rt&val&z&Entry&Get&Sh&Got&L)];[discriminate Eq|].
destruct(YIH val Sh)as(x&y& ->).
destruct Entry as(vs&Av&Look&Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in*.
assert(Lex:lreach(YfhY del)a(Store de dv)u).
{ destruct del;[|exact L]. unfold YfhZ in L;apply Yew in L.
destruct L as[[Eq _]|[L|(st&Skip&L)]];[discriminate Eq|sfree L|rewrite(Yfhb _ _ Skip)in L;exact L]. }
apply(Yfha a u del hp log tab x y addr de dv dst v);try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
- unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl;exact Hp.
- change(FLOOKUP(globals z)(strlit "journal")=Some(ValWord log));rewrite Gl;exact J.
- change(FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)));rewrite Gl;exact Cap.
- change(w2n log+YP<=scratchStart)in Log;lia.
- unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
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
Import Qaa QT QN Qbc QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaN QaX QuO QaE QaP Qaa.
Import QDQ QbEx QLx QwT Qiq SiteTracker QjZ Qex QeN Qaq.
  Lemma Yfhd {F}(s u:state 64 F)fields tail slot site f args: (forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot -> (forall(v:state 64 F)off e,locals v=locals s ->List.In(off,e)fields ->exists w,eval v e=Some(Val w)) ->lreach(Yd2L fields tail)s site u ->YN site f args ->exists z,lreach tail z site u/\locals z=locals s/\globals z=globals s/\ memaddrs z=memaddrs s/\be z=be s/\YvP(Yd2N slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e]fs IH];intros s Sizes Bound R Types Path Here.
- exists s;repeat split;try assumption;try reflexivity.
- cbn[Yd2L fold_right]in Path.
apply Yew in Path;destruct Path as[[->_]|[L|(v&Write&Tail)]];[contradiction| |].
{ pose proof(Yf0 _ _ _ _ _ _ L Here)as Bad;contradiction. }
destruct(Types s off e eq_refl(or_introl eq_refl))as(w&Scalar).
pose proof(Yd2O s slot off R)as Addr.
pose proof(Yblr _ _ _ _ _ _ Addr Scalar Write)as(_&_&Away).
assert(Same:locals v=locals s/\globals v=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as<-;auto|discriminate Write]. }
destruct Same as(L&G);destruct(evaluate_invariants _ _ _ _ Write)as(D&_&B&_).
destruct(IH v(fun k x H=>Sizes k x(or_intror H))Bound ltac:(unfold Ya;rewrite L;exact R) (fun z k x Lv H=>Types z k x(eq_trans Lv L)(or_intror H))Tail Here)as(z&At&Lz&Gz&Dz&Bz&Wz).
exists z;split;[exact At|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold Yd2N;specialize(Sizes off e(or_introl eq_refl));rewrite Yo by lia;lia.
Qed.
Import QwG.
Definition publication(del:bool):=if del then YMH else YGG.
Definition Yfhe(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition Yfhf(del:bool):list(exp 64):= [Var Local(strlit "t");Var Local(strlit "key")]++(if del then[]else[Var Local(strlit "value")]).
Lemma Yfhg {F}(s u:state 64 F)del site f args:lreach(publication del)s site u ->YN site f args ->f=Yfhe del/\args=Yfhf del/\memory u=memory s/\locals u=locals s/\ FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros Path Here.
change(lreach(Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])) (Seq(Call(Some(None,None))(Yfhe del)(Yfhf del))(panLang.Return(Const(n2w 0)))))s site u)in Path|| (destruct del;cbn[publication YMH YGG]in Path).
all:apply Yew in Path;destruct Path as[[->_]|[L|(v&Step&Path)]];try contradiction;try solve[pose proof(Yf0 _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(YcLd _ _ _ _ Step)as(val&_& ->);apply Yew in Path;destruct Path as[[->_]|[L|(v&_&L)]];try contradiction;try solve[pose proof(Yf0 _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(? & ? &Edge&_)];[|inversion Edge];destruct Here as[<- <-];cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
Lemma Yfhh {F}(s u:state 64 F)del log n tab key x y site f args:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbN ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfVW del)s site u ->YN site f args ->f=Yfhe del/\args=Yfhf del/\Ya u(strlit "t")tab/\ FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\ YvP(fun a=>w2n log<=w2n a<w2n log+YP)(memory s)(memory u).
Proof.
intros J N Room Fit T K O Path Here.
destruct(YyS log n Room Fit)as(Pos&End).
set(slot:=YhA log n)in*.
set(fields:=if del then Ye2C else Yd2M).
assert(Form:YfVW del=Dec(strlit "r")One Yd2Q(Yd2L fields(publication del)))by(destruct del;reflexivity).
rewrite Form in Path;apply YmB in Path;destruct Path as[[->_]|(v&Read&_&Path)];[contradiction|].
rewrite(Yd2S s log n J N)in Read;injection Read as<-.
set(en:=set_var(strlit "r")(ValWord slot)s)in*.
assert(Sizes:forall off e,List.In(off,e)fields ->off+8<=32)by(unfold fields;destruct del;intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(z:state 64 F)off e,locals z=locals en ->List.In(off,e)fields ->exists w,eval z e=Some(Val w)).
{ unfold fields;destruct del;intros z i e L[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];cbn[eval];rewrite ?L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity]. }
destruct(Yfhd en u fields(publication del)slot site f args Sizes ltac:(lia)ltac:(apply YaT)Types Path Here)as(z&At&L&G&_&_&W).
destruct(Yfhg z u del site f args At Here)as(-> & -> &Mem&Loc&Hp).
split;[reflexivity|split;[reflexivity|split;[|split]]].
- unfold Ya;rewrite Loc,L;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- rewrite Hp,G;reflexivity.
- intros a Out;rewrite Mem;apply(W a);unfold Yd2N;lia.
Qed.
End QbIs.
Module QbIt.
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
Import QhT Qae Qad QU QT QN QJ Qaq Qax.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEe QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QbEn SiteTracker Qch Qkz QjZ QCz.
Import QbEr Q1p Qxe.
Import QbEs.
Import QbEw Qex QEg.
Import QwT Qiq QaZg QCA QaE.
Local Opaque evaluate Yi guestAst.
Import Qk1 Qaxf Qbc Qd8 QaN Qbf QbJ Qaxi QbIs QbIq QbIr Qex QeN.
Definition Yfhi {F}(en u:state 64 F)hp log tab del f args:=f=Yfhe del/\args=Yfhf del/\Ya u(strlit "t")tab/\ exists next,Yn u next/\w2n hp<=w2n next<=w2n Yy/\YSI en u hp next log.
Lemma Yfhj {F}(en u:state 64 F)del hp log count tab x y site f args:code en=Yi ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->w2n count<YbN ->w2n log+YP<=dimword 64 ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfhR del)en site u ->YN site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->Yfhi en u hp log tab del f args.
Proof.
intros C Hp Hi J N Room Fit T Old L Here Kind.
apply YmB in L;destruct L as[[->_]|(vv&Read&Sh&L)];[contradiction|].
destruct(YePz vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in*.
apply Yf9 in L;destruct L as[[->_]|(pc&ls&rt&val&z&Entry&Alloc&Sh1&Got&L)];[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct Entry as(vs&Av&Look&Tick).
assert(Klen:Ya e(strlit "klen")bytes)by apply YaT.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as<-.
change(code e=Yi)in C;unfold lookup_code in Look;rewrite C,Yex in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z bytes val C eq_refl Alloc)as(base&Ptr&Bound&Limit& -> &Mem&G)end.
change(Yn en base)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in*.
apply Yew in L;destruct L as[[->_]|[L|(after&Copy&L)]];[contradiction| |].
{ pose proof(Yf0 _ _ _ _ _ _ L Here)as Inv;destruct Kind as[->| ->];cbv in Inv;contradiction. }
assert(K:Ya a(strlit "kc")hp)by apply YaT.
assert(B:Ya a(strlit "klen")bytes)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
destruct(QhT.copy_call_range a after(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)Ca K ltac:(rewrite n2w_w2n;exact B)ltac:(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yac hp bytes));lia)Copy)as(Loc&CopyFrame).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ YBQ YcyX eq_refl a after _ Ca Copy).
change(globals a=globals en|+(strlit "heap_ptr",ValWord(Yac hp bytes)))in G.
assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G,FLOOKUP_UPDATE;exact J).
assert(Na:FLOOKUP(globals after)(strlit "journal_n")=Some(ValWord count))by(rewrite Gl,G,FLOOKUP_UPDATE;exact N).
assert(Ta:Ya after(strlit "t")tab)by(unfold Ya;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ka:Ya after(strlit "kc")hp)by(unfold Ya;rewrite Loc;exact K).
assert(Oa:FLOOKUP(locals after)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old).
destruct(Yfhh after u del log count tab hp x y site f args Ja Na Room Fit Ta Ka Oa L Here)as(-> & -> &Tu&Hu&W).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]].
exists(Yac hp bytes);split;[unfold Yn;rewrite Hu,Gl,G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
intros addr Outside Away;rewrite(W addr Away);rewrite(CopyFrame addr)by(destruct Outside;[left|right];lia).
change(memory z addr=memory en addr);now rewrite Mem.
Qed.
Import Q7X Qav.
Definition Yfhk(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")|_=>false end.
Definition Yfhl:=Eval vm_compute in fwd_iter 24(callees(YMt false)++callees(YMt true)).
Definition Yfhm f:=existsb(fun k=>bool_decide(f=k))Yfhl.
Example journal_child_checks:forallb(YaG Yfhk Yfhm)(functions guestAst)=true/\ forall del,forallb Yfhm(callees(YMt del))=true.
Proof. split;[vm_compute;reflexivity|destruct del;vm_compute;reflexivity]. Qed.
Theorem Yfhn {F}(en u:state 64 F)del hp log tab site f args:code en=Yi ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->w2n log+YP<=dimword 64 ->Ya en(strlit "t")tab ->reached(YMt del)en site u ->YN site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->Yfhi en u hp log tab del f args.
Proof.
intros C Hp Hi J Cap Fit T Visit Here Kind.
destruct(YfUn _ _ _ _ Visit)as[L|(p&st&g&xs&body&ls&rt&Lex&Call&Entry&Path)].
2:{ destruct journal_child_checks as(Closed&Children).
pose proof((proj1(forallb_forall _ _))(Children del)_(YKs _ _ _ _(lreach_sub _ _ _ _ Lex)Call))as Child.
pose proof(Yda _ _ _ _ C Lex)as Cs.
pose proof(YaS Yfhk Yfhm Closed body(set_locals ls(dec_clock st))_ _ Cs(YeL Yfhk Yfhm Closed _ _ _ _ _ _ Cs Entry Child)Path)as Off.
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];change(bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=false)in Off;assert(On:bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=true)by(apply bool_decide_spec;exact Kind);congruence. }
assert(Form:YMt del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get") [Var Local(strlit "t");Var Local(strlit "key")](YfhZ del))by(destruct del;reflexivity).
rewrite Form in L;apply Yf9 in L;destruct L as[[->_]|(pc&ls&rt&val&z&Entry&Get&Sh&Got&L)]; [destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct(YIH val Sh)as(x&y& ->).
destruct Entry as(vs&Av&Look&Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yb2 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in*.
assert(Guard:lreach(YfhY del)a site u).
{ destruct del;[|exact L]. unfold YfhZ in L;apply Yew in L.
destruct L as[[->_]|[L|(st&Skip&L)]];[contradiction| |rewrite(Yfhb _ _ Skip)in L;exact L].
pose proof(Yf0 _ _ _ _ _ _ L Here)as Bad;destruct Kind as[->| ->];cbv in Bad;contradiction. }
apply Yew in Guard;destruct Guard as[[->_]|[Cut|(st&Check&Cut)]];[contradiction| |].
{ pose proof(Yf0 _ _ _ _ _ _ Cut Here)as Bad;destruct Kind as[->| ->];destruct del;cbv in Bad;contradiction. }
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(CapA:FLOOKUP(globals a)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Cap).
assert(Gr:st=a/\exists n,FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbN).
{ destruct del;[exact(YeJb _ _ _ Ca CapA Check)|exact(Yd2R _ _ _ Ca CapA Check)]. }
destruct Gr as(-> &n&N&Room).
assert(Ha:Yn a hp)by(unfold Yn;unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Hp).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact J).
assert(Ta:Ya a(strlit "t")tab)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yfhj a u del hp log n tab x y site f args Ca Ha Hi Ja N Room Fit Ta ltac:(unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Cut Here Kind)as(-> & -> &Tu&next&Ptr&Bound&Frame).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]];exists next;split;[exact Ptr|split;[exact Bound|]].
intros addr Outside Away;rewrite(Frame addr Outside Away);change(memory z addr=memory en addr);now rewrite Mem.
Qed.
End QbIt.
Module QbIu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ QG Qke Qad Qak Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SiteTracker.
Import extra.
Local Opaque guestAst.
Import alist.
Import Qch Qco QbEs.
Import QOF QCA Qy1 Qnr Qj6 Qx3 Qa7 Qau Q0o QbEr QbEn QaCk.
Example delete_calls_read:forall p,forallb(fun f=>checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f) (callees(Yh guestFn_htab_del))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem Yfho {F}(s:state 64 F)args b ls rt addr r:code s=Yi ->QJ.entry_call s(strlit "htab_del")args b ls rt ->YeUc(set_locals ls(dec_clock s))r ->scratchStart<=w2n addr ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High.
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C YeUe Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
pose proof Ready as(_&T&h&_&_&_&Contents).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Head&Nodes&Ord) &_).
pose proof(Qx3.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply YbeH;intros q u Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(p&st&f&xs&body&loc&sh&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v Dest Value.
match type of L with lreach _ _(Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
*refine(YeTN s u(strlit "htab_del")args _ ls rt(Yq r)addr _ _ dst v ltac:(right;left;reflexivity)C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n Yy)with scratchStart in Ord;lia.
-- pose proof(w2n_lt Yy);lia.
*destruct(YeUd en u r _ _ dst Ready L Hdr Dest)as(Ar&Range).
apply YeTL;[exact(YeTZ(fun d=>negb(hdr_de d))_ _ _ _ _ u v del_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
apply(YeUX(Yq r)_ _ _ addr dst Ar);[unfold YeUJ;change(w2n Yy)with scratchStart in Ord;split;right;lia|exact Range].
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yh guestFn_htab_del))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(delete_calls_read p)f(YKs _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(YfV9(fun _=>false)(fun _ _=>true) (Yh guestFn_htab_del)en addr C ltac:(intros;discriminate)12 p st f xs body loc sh(Yaa _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbIu.
Module QbIv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ QG Qke Qad Qaq Qak Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SiteTracker.
Import extra.
Local Opaque guestAst.
Import alist.
Import Qch Qco QbEs.
Import QOF QCA Qy1 Qnr Qj6 Qx3 Qa7 Qau Q0o QbEr QbEn QaCk QbIg.
Definition Yfhp f:=bool_decide(f=strlit "htab_new_leaf" \/f=strlit "htab_new_internal").
Definition Yfhq {F}(en:state 64 F)addr:=forall p st f xs b loc sh,lreach(Yh guestFn_htab_set)en p st ->YN p f xs ->Yfhp f=true ->QJ.entry_call st f xs b loc sh ->Yfs b(set_locals loc(dec_clock st))addr.
Example insert_calls_read:forall p,forallb(fun f=>Yfhp f||checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f) (callees(Yh guestFn_htab_set))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem Yfhr {F}(s:state 64 F)args b ls rt addr hp r:code s=Yi ->QJ.entry_call s(strlit "htab_set")args b ls rt ->YIb(set_locals ls(dec_clock s))hp r ->scratchStart<=w2n addr ->Yfhq(set_locals ls(dec_clock s))addr ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High Alloc.
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Yfgx Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
pose proof Ready as(_&T&_&_&_&_&_&Contents).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Head&Nodes&Ord) &_).
pose proof(Qx3.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply YbeH;intros q u Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(p&st&f&xs&body&loc&sh&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v Dest Value.
match type of L with lreach _ _(Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
*refine(YeTN s u(strlit "htab_set")args _ ls rt(Yq r)addr _ _ dst v ltac:(left;reflexivity)C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n Yy)with scratchStart in Ord;lia.
-- pose proof(w2n_lt Yy);lia.
*apply YeTL;[exact(YeTZ(fun d=>negb(hdr_de d))_ _ _ _ _ u v set_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
refine(set_sites en u hp r addr _ _ dst Ready Shapes(or_intror High)_ L Hdr Dest).
unfold YeUJ;change(w2n Yy)with scratchStart in Ord;split;right;lia.
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yh guestFn_htab_set))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(insert_calls_read p)f(YKs _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Read.
apply Bool.orb_true_iff in Read;destruct Read as[Writer|Read].
{ pose proof(Alloc _ _ _ _ _ _ _ Lex Here Writer Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)]. }
pose proof(YfV9(fun _=>false)(fun _ _=>true) (Yh guestFn_htab_set)en addr C ltac:(intros;discriminate)12 p st f xs body loc sh(Yaa _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbIv.
Module QbIw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRk QN QT QJ Qaf Qaq QY Qad Qco QG Qy1 QbEn QaCk SiteTracker Qak QbEt Q0o QbEu Qae Qch QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yfhs(q:prog 64):bool:=match q with|Store de _=>hdr_de de|StoreByte _ _=>false|_=>true end.
Lemma Yfht {F}(s:state 64 F)f args b ls rt tab addr:In f hfams ->code s=Yi ->QJ.entry_call s f args b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "t")tab ->w2n tab+88<=scratchStart ->scratchStart<=w2n addr ->forallb Yfhs(subs b)=true -> (forall p st g xs body loc sh,lreach b(set_locals ls(dec_clock s))p st ->YN p g xs ->QJ.entry_call st g xs body loc sh ->Yfs body(set_locals loc(dec_clock st))addr) ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros Family C Enter T Fit High Check Calls.
apply YbeH;intros q u Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(p&st&g&xs&body&loc&sh&Lex&Here&Entry&Path)].
- pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;refine(YeTN s u f args b ls rt tab addr _ _ dst v Family C Enter T _ _ L Site Dest Value).
+right;lia.
+change scratchStart with(w2n Yy)in Fit;pose proof(w2n_lt Yy);lia.
- pose proof(Calls _ _ _ _ _ _ _ Lex Here Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Local Abbreviation YbUR:=(Yh guestFn_htab_grow).
Example grow_writer_checks:forallb Yfhs(subs YbUR)=true/\ forall p,forallb(fun f=>bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)10 p f) (callees YbUR)=true.
Proof. split;[reflexivity|intro p;vm_compute;reflexivity]. Qed.
Theorem Yfhu input ctxt s0 k s args b ls rt(tab keys nodes order:word 64)cap stride addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in QJ.entry_call s(strlit "htab_grow")args b ls rt ->let en:=set_locals ls(dec_clock s)in reached QG.entry_call start b en ->Ya en(strlit "t")tab ->Yj en tab 80=panSem.Word(n2w cap) ->Yj en tab 8=panSem.Word(n2w stride) ->YmQ tab nodes order cap ->w2n keys+(cap+1)*stride<=w2n nodes ->scratchStart<=w2n addr ->Yfs b en addr.
Proof.
intros D start Enter en At T Cap Stride(Head&Nodes&Ord)Keys High.
assert(C:code s=Yi)by exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ en At).
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(YbUR,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
change(w2n Yy)with scratchStart in Ord.
apply(Yfht s(strlit "htab_grow")args _ ls rt tab addr ltac:(cbn;tauto)C Enter T ltac:(lia)High(proj1 grow_writer_checks)).
intros p st g xs body loc sh Lex Here Entry.
pose proof((proj1(forallb_forall _ _))(proj2 grow_writer_checks p)g(YKs _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
apply Bool.orb_true_iff in Mark;destruct Mark as[Copy|Read].
- apply bool_decide_spec in Copy;subst g.
apply(YfVH st xs body loc sh addr(Yda _ en _ st C Lex)Entry);[|exact High].
refine(YfVP en st p xs tab cap stride C T Cap Stride _ _ Lex Here).
+intros w[->|[->| ->]];lia.
+intros nm shape a tail u Alloc.
destruct(Ydae input ctxt s0 k nm shape a tail u D(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Alloc)))as(hp&Ptr&_&Bound&_).
exists hp;auto.
- exact(YfV9(fun _=>false)(fun _ _=>true)YbUR en addr C ltac:(intros;discriminate)10 p st g xs body loc sh(Yaa _ _ _ _ Lex)Here Read Entry).
Qed.
End QbIw.
Module QbIx.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qex QT QU Qrw QqW Qaq QJ QeN SiteTracker QN.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation node_body:=(Yh guestFn_htab_new_node).
Local Abbreviation YbUR:=(Yh guestFn_htab_grow).
Lemma Yfhv {F}(en caller:state 64 F)tab:Ya en(strlit "t")tab ->lreach node_body en Yvb caller ->Ya caller(strlit "t")tab/\memory caller=memory en.
Proof.
intros T At;rewrite Yaba in At.
pose proof(Yjk(strlit "t")node_body en Yvb caller eq_refl ltac:(now rewrite Yaba))as Same.
split;[unfold Ya;now rewrite Same|].
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad&_)|(v&_&Route)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad&_)|[Left|(m&Test&Next)]];[discriminate Bad| |].
{ pose proof(Yf0 _ _ _ _ _ _ Left(conj eq_refl eq_refl:YN Yvb(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(YdNd _ _ _ _ Test)as(w&_& [(_&Free)|(_& ->)]);[exfalso;eapply Yabc;exact Free|].
unfold YabZ in Next;destruct(lreach_dec _ _ _ _ _ _ _ Next)as[(Bad&_)|(u&_&Route2)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route2)as[(Bad&_)|[Left|(z&_&Rest)]];[discriminate Bad| |].
2:{ pose proof(Yf0 _ _ _ _ _ _ Rest(conj eq_refl eq_refl:YN Yvb(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(YdMY _ _ _ _ _ _ Left)as[(Bad&_)|(flag&_&Branch)];[discriminate Bad|].
destruct(negb _)in Branch.
- apply YFo in Branch;destruct Branch as(_& ->);reflexivity.
- pose proof(Yf0 _ _ _ _ _ _ Branch(conj eq_refl eq_refl:YN Yvb(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I).
Qed.
End QbIx.
Module QbIy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaq QY Qad Qco Qy1 SiteTracker Qak Qch QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbIw QCb QbIx Qrw QOF QeN.
Local Abbreviation node_body:=(Yh guestFn_htab_new_node).
Definition Yfhw(p:prog 64):=match p with Call _ _ _|DecCall _ _ _ _ _=>true|_=>false end.
Lemma Yfhx p f xs:In p(subs node_body) ->YN p f xs ->p=Yvb/\f=strlit "htab_grow" /\xs=[Var Local(strlit "t")].
Proof.
intros Site Here;assert(H:Yfhw p=true)by(destruct p;cbn[YN]in Here;try contradiction;reflexivity).
assert(I:In p(filter Yfhw(subs node_body)))by(apply filter_In;auto).
change(In p[Yvb])in I;destruct I as[<-|[]];cbn[YN]in Here;destruct Here as[<- <-];auto.
Qed.
Theorem Yfhy input ctxt s0 k s args b ls rt tab keys nodes order pos size stride cap free next heap addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in QJ.entry_call s(strlit "htab_new_node")args b ls rt ->let en:=set_locals ls(dec_clock s)in reached QG.entry_call start b en ->YeTX en tab keys nodes order pos size stride cap free next heap ->scratchStart<=w2n addr ->Yfs b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C&T& ((Head&NR&Ord) &_&Keys&_) &Header&_).
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C YeTe Look)as ->.
change(w2n Yy)with scratchStart in Ord.
apply(Yfht s(strlit "htab_new_node")args _ ls rt tab addr ltac:(cbn;tauto)C Enter T ltac:(lia)High eq_refl).
intros p st g xs body loc sh Lex Here Entry.
destruct(Yfhx p g xs(lreach_sub _ _ _ _ Lex)Here)as(-> & -> & ->).
destruct(Yfhv en st tab T Lex)as(Tst&Same).
pose proof(Yda _ en _ st C Lex)as Cst.
pose proof(YeTR st(strlit "htab_grow")(strlit "t")[]body loc sh ltac:(cbn;tauto)Cst Entry)as Arg.
assert(Inside:reached QG.entry_call start body(set_locals loc(dec_clock st)))by exact(YTA _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
apply(Yfhu input ctxt s0 k st _ body loc sh tab keys nodes order cap stride addr D Entry Inside).
- unfold Ya in*;now rewrite Arg.
- change(Yj st tab 80=panSem.Word(n2w cap));unfold Yj;rewrite Same;exact(proj2(Header 80 _(or_intror(or_intror(or_introl eq_refl))))).
- change(Yj st tab 8=panSem.Word(n2w stride));unfold Yj;rewrite Same;exact(proj2(Header 8 _(or_intror(or_intror(or_intror eq_refl))))).
- exact(conj Head(conj NR Ord)).
- exact Keys.
- exact High.
Qed.
End QbIy.
Module QbIz.
Import QE7.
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
Import QT QU QN Qib.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qaa Qad QN QT Qa6 Qao Qbb Qgv QdP Qse QhT Qr7 Qbc.
Import Parameters.
Import Qaq QJ SiteTracker QbEZ Q5C QeN Qex Qn5 QiQ.
  Theorem Yfhz {F}(s u:state 64 F)q f args tab size stride pos:Ya s(strlit "t")tab -> (forall b ls rt id z,QJ.entry_call s(strlit "htab_new_node")[Var Local(strlit "t")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return id),z) ->exists actual ks ns ord capacity,id=ValWord actual/\ YAH z tab actual size stride ks ns ord pos capacity) ->lreach(Yh guestFn_htab_new_leaf)s q u ->YN q f args ->bulk_f f=true ->YfTs u f args.
Proof.
intros T Post R Here Bf.
destruct(YfUU f Bf)as[->| ->];[exfalso;pose proof(Yf0 _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
unfold Yh in R;cbn[guestFn_htab_new_leaf body]in R.
  destruct(Yl2 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&id&z&En&Node&Sh&R1)];[notsite Here|].
destruct(Post b ls rt id z En Node)as(actual&ks&ns&ord&capacity& -> &Layout).
set(pre:=set_var(strlit "n")(ValWord actual)(set_locals(locals s)z))in R1.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "n")actual)by exact(YaT _ _ _).
destruct Layout as(Ranges&Ix&Bound&KLow&Room&Small&Len&Str&Key&Nodes&Count&Ord).
  destruct(QE7.tdecl _ _ _ _ _ _ _ _ _(SiteTracker.lr0 _ pre)R1)as[(-> &_)|(v1&E1&_&R2)];[notsite Here|].
change(eval pre(YeX 0)=Some v1)in E1;rewrite(Ydv _ _ _ _ Tp(proj1 Len)(proj2 Len))in E1;injection E1 as<-.
set(one:=set_var(strlit "klen")(ValWord(n2w size))pre)in R2.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact Tp]).
destruct(QE7.tdecl _ _ _ _ _ _ _ _ _(SiteTracker.lr0 _ one)R2)as[(-> &_)|(v2&E2&_&R3)];[notsite Here|].
change(eval one(YeX 8)=Some v2)in E2;rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in E2;injection E2 as<-.
set(two:=set_var(strlit "stride")(ValWord(n2w stride))one)in R3.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")(n2w(w2n actual)))by(rewrite n2w_w2n;repeat(apply Yat;[discriminate|]);exact Ip).
assert(S2:Ya two(strlit "stride")(n2w stride))by exact(YaT _ _ _).
assert(K2:Ya two(strlit "klen")(n2w size))by(apply Yat;[discriminate|exact(YaT _ _ _)]).
  destruct(lreach_seq _ _ _ _ _ R3)as[(-> &_)|[Rl|(w&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
apply YFo in Rl;destruct Rl as(-> & ->).
cbn[YN]in Here;destruct Here as[_<-].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1&_&A3).
cbn[eval]in A3;rewrite K2 in A3;injection A3 as<-.
assert(D:eval two Y1u=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
{ unfold Y1u;cbn[eval extra.OPT_MMAP];rewrite(Ydv _ _ _ _ T2(proj1 Key)(proj2 Key)),I2,S2.
change(Some(ValWord(ks+((n2w(w2n actual)*n2w stride)+n2w 0))%w)=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
change(eval two Y1u=Some(ValWord d))in A1;rewrite D in A1;injection A1 as<-.
destruct Ranges as(NLow&NRoom&ORoom);change(w2n Yy)with 2952790016 in ORoom.
pose proof(w2n_lt ns)as Lns;change(dimword 64)with 18446744073709551616 in*.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia.
Qed.
End QbIz.
Module QbJ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaq QY Qad Qco Qy1 QbEn QaCk SiteTracker Qx3 Qak QbEt Qex Qch.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCb QeN.
Import QbIy QbIz QbEt Qkz QOF.
Definition alloc_name leaf:=if leaf:bool then strlit "htab_new_leaf" else strlit "htab_new_internal".
Definition Yhz leaf:=Yh(if leaf:bool then guestFn_htab_new_leaf else guestFn_htab_new_internal).
Definition Yfi0(q:prog 64):bool:=match q with|Store de _=>hdr_de de||bc_de de|StoreByte _ _=>false|_=>true end.
Lemma Yfi1 leaf:forallb Yfi0(subs(Yhz leaf))=true/\ forall(p:prog 64),forallb(fun f=>bool_decide(f=strlit "htab_new_node") || (leaf&&bool_decide(f=strlit "memcpy"))) (callees(Yhz leaf))=true.
Proof. destruct leaf;split;[reflexivity|intro;reflexivity|reflexivity|intro;reflexivity]. Qed.
Lemma Yfi2 {F} leaf(en st:state 64 F)p xs:lreach(Yhz leaf)en p st ->YN p(strlit "htab_new_node")xs ->st=en/\xs=[Var Local(strlit "t")].
Proof.
intros Lex Here;destruct leaf;cbn[Yhz Yh guestFn_htab_new_leaf guestFn_htab_new_internal body]in Lex;apply Yf9 in Lex;destruct Lex as[[-> ->]|(bd&ls&rt&val&z&_&_&_&_&Tail)];try solve[cbn[YN]in Here;destruct Here as[_<-];split;reflexivity];pose proof(Yf0 _ _ _ _ _ _ Tail Here)as Bad;vm_compute in Bad;contradiction.
Qed.
Theorem Yfi3 input ctxt s0 k leaf s args b ls rt tab keys nodes order pos size stride cap free next heap addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in QJ.entry_call s(alloc_name leaf)args b ls rt ->let en:=set_locals ls(dec_clock s)in reached QG.entry_call start b en ->YeTX en tab keys nodes order pos size stride cap free next heap ->scratchStart<=w2n addr ->Yfs b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C&T& ((Head&NR&Ord) &_) &_).
assert(Fam:In(alloc_name leaf)hfams)by(destruct leaf;cbn;tauto).
assert(B:b=Yhz leaf).
{ destruct(YeTs(alloc_name leaf)ltac:(destruct leaf;[left|right];reflexivity))as(ps&rf&Fn).
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as Eq;rewrite Eq.
destruct leaf;reflexivity. } subst b.
pose proof(YeTd en tab keys nodes order pos size stride cap free next heap addr Ready High)as Layout.
pose proof(Qx3.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply YbeH;intros q u Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(p&st&f&xs&bd&loc&sh&Lex&Here&Entry&Path)].
- pose proof((proj1(forallb_forall _ _))(proj1(Yfi1 leaf))_(lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;apply Bool.orb_true_iff in Site as[Hdr|BC].
+refine(YeTN s u _ args _ ls rt tab addr _ _ dst v Fam C Enter T _ _ L Hdr Dest Value).
*right;change(w2n Yy)with scratchStart in Ord;lia.
*pose proof(w2n_lt Yy);lia.
+destruct leaf;[exact(YeTr en u addr _ _ dst v Layout Shapes L BC Dest Value)|exact(YeTk en u addr _ _ dst v Layout Shapes L BC Dest Value)].
- pose proof((proj1(forallb_forall _ _))(proj2(Yfi1 leaf)p)f(YKs _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
assert(S:Yfs bd(set_locals loc(dec_clock st))addr).
{ apply Bool.orb_true_iff in Mark;destruct Mark as[Node|Copy].
- apply bool_decide_spec in Node;subst f;destruct(Yfi2 leaf en st p xs Lex Here)as(-> & ->).
destruct(YeTf en _ _ _ _ _ _ _ _ _ _ _ bd loc sh Ready Entry)as(_&Child).
exact(Yfhy input ctxt s0 k en _ bd loc sh tab keys nodes order pos size stride cap free next heap addr D Entry(YTA _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Lex))Here Entry _ _(reached_root _ _))Child High).
- apply Bool.andb_true_iff in Copy as[Lf Copy];subst leaf;apply bool_decide_spec in Copy;subst f.
apply(YfVH st xs bd loc sh addr(Yda _ en _ st C Lex)Entry);[|exact High].
refine(Yfhz en st p _ xs tab size stride pos T _ Lex Here eq_refl).
intros node env rt' id z E Run.
destruct(YeTf en _ _ _ _ _ _ _ _ _ _ _ node env rt' Ready E)as(-> &Child).
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Child Run)as(idx&ks&ns&ord&capacity&Ret&Lay&_).
exists idx,ks,ns,ord,capacity;auto. }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbJ0.
Module QbJ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ QY Qco SiteTracker Qx3 Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCb QeN.
Import Qkz QbIv QbJ0 Qnr QbIg.
Theorem Yfi4 input ctxt s0 k s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in QJ.entry_call s(strlit "htab_set")args b ls rt ->let en:=set_locals ls(dec_clock s)in reached QG.entry_call start b en ->scratchStart<=w2n addr -> (exists hp r,YIb en hp r) ->Yfs b en addr.
Proof.
intros D start Enter en At High(hp&r&Ready).
pose proof Ready as(M&T&_).
pose proof(proj1 M)as C.
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Yfgx Look)as ->.
pose proof(Qx3.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply(Yfhr s args _ ls rt addr hp r C Enter Ready High).
intros p st f xs body loc sh Lex Here Writer Entry.
destruct(YeU9 en hp r Ready)as(pos&next&live&slots&Rd&_).
pose proof Rd as(_&_& ((Head&NR&Ord) &_) &_&_&Floor&_).
apply bool_decide_spec in Writer.
destruct(YeUM en st hp r(n2w 0)p f xs body loc sh Ready Shapes ltac:(change(w2n(n2w 0:word 64))with 0;lia)ltac:(unfold YeUJ;change(w2n(n2w 0:word 64))with 0;split;left;lia)Lex Here Writer Entry)as(tab&keys&nodes&order&position&size&stride&capacity&free&n&heap&Child&_).
assert(Origin:reached QG.entry_call start body(set_locals loc(dec_clock st)))by exact(YTA _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
destruct Writer as[->| ->]; [exact(Yfi3 input ctxt s0 k true st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)|exact(Yfi3 input ctxt s0 k false st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)].
Qed.
End QbJ1.
Module QbJ2.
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
Import QT QN QJ Qaq Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEe Qco Qak QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QbEn QaCk QY SiteTracker Qch Qkz QjZ QCz.
Import QbEr Q0o Q1p Qcd Qxe.
Import QbEs.
Import QbEw QEg.
Import Qiq QCA.
Local Opaque evaluate Yi guestAst.
Import Qaxf QaN QbJ.
Import QbIr QbEt Qp6 Qch QbEZ.
Definition journal_name(del:bool):=if del then strlit "jdel" else strlit "jset".
Definition Yfi5 f:=bool_decide(f=strlit "htab_set" \/f=strlit "htab_del").
Definition Yfi6 {F} root(en:state 64 F)addr:=forall site s f args b ls rt,reached root en site s ->YN site f args ->Yfi5 f=true ->QJ.entry_call s f args b ls rt ->Yfs b(set_locals ls(dec_clock s))addr.
Definition Yfi7(del:bool):list(varname*shape):= [(strlit "t",One);(strlit "key",One)]++ (if del then[]else[(strlit "value",One)]).
Example jname_declaration:forall del,FLOOKUP Yi(journal_name del)=Some(Yfi7 del,(YMt del,One)).
Proof. destruct del;vm_compute;reflexivity. Qed.
Example journal_sources:forall del,bodyof(journal_name del)=YMt del/\List.In(journal_name del)bulkF1.
Proof. destruct del;split;[vm_compute;reflexivity|repeat first[left;reflexivity|right]|vm_compute;reflexivity|repeat first[left;reflexivity|right]]. Qed.
Definition Yfi8 f:=Ydx(map strlit["htab_get";"trap_with";"alloc"])f.
Example journal_read_checks:forall p,checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "htab_get")=true/\ checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "trap_with")=true/\ checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "alloc")=true.
Proof. intro p;vm_compute;repeat split;reflexivity. Qed.
Example journal_lexical_calls:forall del,forallb(fun f=>Yfi8 f||Yfi5 f||bool_decide(f=strlit "memcpy"))(callees(YMt del))=true.
Proof. destruct del;vm_compute;reflexivity. Qed.
Theorem Yfi9 input ctxt s0 k del p s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start p s ->YN p(journal_name del)args ->QJ.entry_call s(journal_name del)args b ls rt ->scratchStart<=w2n addr ->Yfi6(YMt del)(set_locals ls(dec_clock s))addr ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Sites.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C0 _ _ At)as C.
destruct args as[|a args].
{ exfalso;destruct Enter as(vs&Av&L&_);injection Av as<-.
unfold lookup_code in L;rewrite C,jname_declaration in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&Shapes);apply bool_decide_spec in Shapes;destruct del;inversion Shapes. }
destruct(Yds s _ _ b ls rt _ _ _ 0%nat(strlit "t")a C Enter(jname_declaration del)eq_refl eq_refl)as(tab& -> &_&T).
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Origin.
set(en:=set_locals ls(dec_clock s))in*.
apply YbeH;intros q u Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(site&st&f&xs&body&loc&sh&Lex&Call&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v;exact(Yfhc input ctxt s0 k del en u tab addr _ _ dst v D Origin T High L).
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(YMt del))=true)by(destruct del;reflexivity).
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(Yaa _ _ _ _ Lex)as Site.
pose proof(YKs _ _ _ _(lreach_sub _ _ _ _ Lex)Call)as In.
pose proof((proj1(forallb_forall _ _))(journal_lexical_calls del)f In)as Class.
assert(S:Yfs body(set_locals loc(dec_clock st))addr).
{ apply orb_true_iff in Class as[Class|Eq].
- apply orb_true_iff in Class as[Read|Table];[|exact(Sites _ _ _ _ _ _ _ Site Call Table Entry)].
refine(YfV9(fun _=>false)(fun _ _=>true) (YMt del)en addr C _ 12 site st f xs body loc sh Site Call _ Entry);[intros;discriminate|].
unfold Yfi8,Ydx in Read;apply existsb_exists in Read as(g&InG&Eq);apply bool_decide_spec in Eq;subst g.
destruct InG as[<-|[<-|[<-|[]]]];apply journal_read_checks.
- apply bool_decide_spec in Eq;subst f;destruct(journal_sources del)as(Bd&G).
exact(YfVI input ctxt s0 k(journal_name del)en site st xs body loc sh addr D G ltac:(now rewrite Bd)ltac:(now rewrite Bd)Call Entry High). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Import QbIu QbJ1 Qnr.
Definition YfiA {F} root(en:state 64 F):=forall site s f args b ls rt,reached root en site s ->YN site f args ->Yfi5 f=true ->QJ.entry_call s f args b ls rt ->if bool_decide(f=strlit "htab_del")then exists r,YeUc(set_locals ls(dec_clock s))r else exists hp r,YIb(set_locals ls(dec_clock s))hp r.
Lemma YfiB input ctxt s0 k root en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root en ->scratchStart<=w2n addr ->YfiA root en ->Yfi6 root en addr.
Proof.
intros D start Origin High Tables site s f args b ls rt Visit Here Kind Enter.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin)as C.
specialize(Tables site s f args b ls rt Visit Here Kind Enter).
destruct(bool_decide(f=strlit "htab_del"))eqn:Del in Tables.
2:{ unfold Yfi5 in Kind;apply bool_decide_spec in Kind;destruct Kind as[->|Eq].
- exact(Yfi4 input ctxt s0 k s args b ls rt addr D Enter(YbI _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Origin Visit)Here Enter)High Tables).
- subst f;discriminate Del. }
apply bool_decide_spec in Del;subst f;destruct Tables as(r&Ready).
exact(Yfho s args b ls rt addr r(YJ _ _ C _ _ Visit)Enter Ready High).
Qed.
Theorem YfiC input ctxt s0 k root en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root en ->scratchStart<=w2n addr ->YfiA root en ->forall site s f args b ls rt,reached root en site s ->YN site f args ->YfVD f=true ->QJ.entry_call s f args b ls rt ->Yfs b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin High Layouts;pose proof(YfiB input ctxt s0 k root en addr D Origin High Layouts)as Tables.
intros site s f args b ls rt Site Here Class Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin Site)as At.
assert(J:forall del,f=journal_name del ->Yfs b(set_locals ls(dec_clock s))addr).
{ intros del ->;apply(Yfi9 input ctxt s0 k del site s args b ls rt addr D At Here Enter High).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof Enter as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ At)(jname_declaration del)Look)as ->.
pose proof(YbI _ _ _ _ _ _ _ _ _ Site Here Enter)as Inside.
intros p u g xs body loc sh Visit Call Kind Entry;exact(Tables _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Inside Visit)Call Kind Entry). }
unfold YfVD,Ydx in Class;apply existsb_exists in Class as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct In as[<-|[<-|[<-|[]]]];[exact(Tables _ _ _ _ _ _ _ Site Here eq_refl Enter)|exact(J false eq_refl)|exact(J true eq_refl)].
Qed.
End QbJ2.
Module QbJ3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIt QbIs QbJ2 QbIr QsM QaE Qiq QG QQ QT Qac Qaw Qah QJ QaL Qbi Qoq Qau Qar Qae Qnr QCA QbIg Qad QU Qp6 Qbj.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfiD {F}(en:state 64 F):=exists hp log r,Yn en hp/\FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Ya en(strlit "t")(Yq r) /\Ybj en hp r/\ forall base size,YV r base size ->YU log YP base size.
Theorem YfiE input ctxt s0 k del en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YMt del)en ->YfiD en ->YfiA(YMt del)en.
Proof.
intros D start Origin(hp&log&r&Hp&J&T&Row&Apart)site s f args b ls rt Visit Here Kind Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(YfhW start en(YMt del)M(Yab _ _ _ D)ltac:(destruct del;[right|left];reflexivity)Origin)as(h&log' &H' &Hi&Log&J' &Cap).
unfold Yn in H',Hp;rewrite Hp in H';injection H' as<-;rewrite J in J';injection J' as<-.
unfold Yfi5 in Kind;apply bool_decide_spec in Kind.
destruct(Yfhn en s del hp log(Yq r)site f args(proj1 Me)Hp Hi J Cap ltac:(pose proof(w2n_lt Yy);lia)T Visit Here Kind)as(-> & -> &Named&next&Ptr&Bound&Frame).
set(entry:=set_locals ls(dec_clock s)).
assert(HereRow:Ybj entry next r).
{ destruct Row as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yl6 en entry hp next(Yq r)(Yav r)(table_stride r)(table_lanes r) (table_arrays_at r)Contents(proj1 Bound)Width eq_refl(eq_trans(proj2 Ms)(eq_sym(proj2 Me))) (reached_byte_order _ _ _ _ Visit)_).
intros base size a Seg Cell;destruct(Apart base size Seg)as[Low|High];pose proof(YcF en hp _ _ _ _ Contents Base Wide base size Seg)as(_&_&End);change(memory s a=memory en a);apply Frame;unfold YA in Cell;[left;lia|lia|left;lia|lia]. }
assert(Name:Ya entry(strlit "t")(Yq r)).
{ destruct del;cbn[Yfhe Yfhf]in Enter; [destruct(Yds s _ _ b ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter YeUe eq_refl eq_refl)as(w&_&V&N)|destruct(Yds s _ _ b ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter Yfgx eq_refl eq_refl)as(w&_&V&N)];change(FLOOKUP(locals s)(strlit "t")=Some(ValWord w))in V;rewrite Named in V;injection V as<-;exact N. }
destruct del.
- change(exists r,YeUc entry r);exists r;split;[exact(proj1 Ms)|split;[exact Name|exists next;exact HereRow]].
- change(exists hp r,YIb entry hp r);exists next,r;split;[exact Ms|split;[exact Name|split;[exact Ptr|exact(conj(proj2 Bound)HereRow)]]].
Qed.
End QbJ3.
Module QbJ4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ2 QbIj Qxe QbIr QcK Qo0 SiteEm SiteTracker Qch QJ Qaf QT QN Qnr.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfiF(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_del") ||match xs with|Var Local t::_=>bool_decide(f=strlit "htab_set") &&bool_decide(t=strlit "t") |_=>false end|_=>false end.
Example delegation_update_scope:forallb(fun f=>memb f YQP)(callees Ycy)=true/\ forallb(fun g=>forallb(fun f=>memb f YQP)(callees(bodyof g)))YQP=true/\ forallb(fun p=>negb(YfiF p))(subs Ycy)=true/\ forallb(fun g=>bool_decide(g=journal_name false \/g=journal_name true) ||forallb(fun p=>negb(YfiF p))(subs(bodyof g)))YQP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfiG {F}(en s:state 64 F)site:code en=Yi ->reached Ycy en site s ->YfiF site=true ->exists del u,reached Ycy en(YMt del)u/\ lreach(YMt del)u site s.
Proof.
intros C Visit Mark;destruct delegation_update_scope as(A&B&No&Class).
pose(YfiH:=fun f I=>Ysh f YQP(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>Ysh f YQP(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YOX _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(YfiF site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YQP).
{ destruct(Ydhm Ycy en YQP C YfiH child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfiH g(YKs _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YKs _ _ _ _ Ip Here)). }
pose proof(YbI _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YJ _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;destruct K as[->| ->];[exists false|exists true];exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(YfiF site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbJ4.
Module QbJ5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ4 QbJ3 QbJ2 QbIj QbIl Qxe QbIr QY QJ Qaq Qaf QG QCA Qnr SiteTracker QT QbEs.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfiI {F}(en:state 64 F):= (forall del u,reached Ycy en(YMt del)u ->YfiD u) /\ forall site s args b ls rt,reached Ycy en site s ->YN site(strlit "htab_set")args ->YfiF site=false ->Yfh9 site=false ->YfhJ site=false ->QJ.entry_call s(strlit "htab_set")args b ls rt ->exists hp r,YIb(set_locals ls(dec_clock s))hp r.
Theorem YfiJ input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->YfiI en ->YfiA Ycy en.
Proof.
intros D start Root(Journal&Other)site s f args b ls rt Visit Here Kind Enter.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(YfiF site)eqn:Forward.
- destruct(YfiG en s site C Visit Forward)as(del&u&At&L).
exact(YfiE input ctxt s0 k del u D(reached_trans _ _ _ _ _ _ Root At)(Journal del u At)site s f args b ls rt(Yaa _ _ _ _ L)Here Kind Enter).
- unfold Yfi5 in Kind;apply bool_decide_spec in Kind;destruct Kind as[->| ->].
+destruct(Yfh9 site)eqn:Sender.
*exact(YfhD input ctxt s0 k en site s args b ls rt D Root Visit Sender Here Enter).
*destruct(YfhJ site)eqn:Recipient;[|exact(Other _ _ _ _ _ _ Visit Here Forward Sender Recipient Enter)].
exact(YfhK input ctxt s0 k en site s args b ls rt D Root Visit Recipient Here Enter).
+destruct site;try contradiction;destruct Here as[->_];discriminate Forward.
Qed.
End QbJ5.
Module QbJ6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJ4 QbIj QbIl Qo0 SiteEm Qch SiteTracker Qxe QJ Qaq QN QT Qam.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfiK(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>if bool_decide(f=strlit "htab_set") &&negb(YfiF p||Yfh9 p||YfhJ p)then[xs]else[] |_=>[]end.
Definition YfiL:=subs Ycy++List.flat_map(fun g=>subs(bodyof g))YQP.
Definition YfiM:=Eval vm_compute in List.flat_map YfiK YfiL.
Definition YfiN(x:exp 64):=x=Var Local(strlit "written") \/x=Var Local(strlit "set_for") \/x=Ybb(strlit "bs")72 \/x=Ybb(strlit "ts")8 \/x=Ybb(strlit "ts")24 \/x=Ybb(strlit "ts")40 \/x=Ybb(strlit "ev")168.
Example delegated_set_arguments_checked:List.Forall(fun xs=>exists x key value,xs=[x;key;value] /\YfiN x)YfiM.
Proof.
repeat(apply List.Forall_cons;[eexists;eexists;eexists;split;[reflexivity|unfold YfiN;repeat first[left;reflexivity|right];reflexivity]|]);apply List.Forall_nil.
Qed.
Lemma YfiO {A B}(f:A->list B)l x y:List.In x l ->List.In y(f x) ->List.In y(List.flat_map f l).
Proof. intros I J;apply List.in_flat_map;exists x;exact(conj I J). Qed.
Theorem YfiP {F}(en s:state 64 F)site xs:code en=Yi ->reached Ycy en site s ->YN site(strlit "htab_set")xs ->YfiF site=false ->Yfh9 site=false ->YfhJ site=false ->exists x key value,xs=[x;key;value] /\YfiN x.
Proof.
intros C Visit H Fw S R;destruct delegation_update_scope as(A&B&_).
assert(Node:List.In site YfiL).
{ destruct(Ydhm Ycy en YQP C(fun f I=>Ysh f YQP(proj1(forallb_forall _ _)A f I)) (fun g f Ig I=>Ysh f YQP(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig)f I))_ _ Visit)as[L|(g&Ig&Ip)];apply List.in_or_app.
- left;exact(lreach_sub _ _ _ _ L).
- right;exact(YfiO(fun n=>subs(bodyof n))YQP g site Ig Ip). }
apply(proj1(List.Forall_forall _ _)delegated_set_arguments_checked).
change(List.In xs(List.flat_map YfiK YfiL));apply(YfiO YfiK YfiL site xs Node).
unfold YfiK;rewrite Fw,S,R;destruct site;try contradiction;destruct H as[-> ->];left;reflexivity.
Qed.
End QbJ6.
Module QbJ7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJ4 QbIj QbJ2 Qaxd QbIr Qaxe Qo0 SiteEm SiteTracker Qch Qxe QJ Qaf QcK QT QN Qnr QcB Qak Qp6 QU QaK.
Open Scope N_scope.
Local Opaque evaluate.
Import lemmas.
Definition YfiQ(args:list(exp 64)):=match args with|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>bool_decide(g=strlit "ts") && ((w2n off=?16) || (w2n off=?48)) |_=>false end.
Lemma YfiR x xs:YfiQ(x::xs)=true ->x=YeJQ 16 \/x=YeJQ 48.
Proof.
cbn[YfiQ];intros K.
repeat lazymatch type of K with(match ?q with _=>_ end=true)=>destruct q;try discriminate end.
apply andb_true_iff in K as[G O];apply bool_decide_spec in G;subst.
apply orb_true_iff in O as[O|O];apply N.eqb_eq in O;[left|right];match type of O with w2n ?off=_=>rewrite<-(n2w_w2n off),O end;reflexivity.
Qed.
Definition YfiS(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>negb(bool_decide(f=strlit "jset")) ||YfiQ xs|_=>true end.
Example delegation_jset_check:forallb YfiS(subs Ycy)=true/\ forallb(fun g=>forallb YfiS(subs(bodyof g)))YQP=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfiT {F}(en u:state 64 F)tx:code en=Yi ->reached Ycy en(YMt false)u ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->exists tab,Ya u(strlit "t")tab/\(Yao u tx 16 tab \/Yao u tx 48 tab).
Proof.
intros C Visit Ts;destruct journal_origin_checks as(Names&Parents&_).
destruct(Ygd YeJT(fun _=>false)Qaxd.journal_name Names Parents Ycy en u(YMt false)C eq_refl eq_refl Visit eq_refl)as(p&s&Prior&_& [Bad|(f&xs&ls&rt&N&Here&Enter& ->)]);[discriminate Bad|].
pose proof(YJ _ _ C _ _ Prior)as Cs.
assert(Name:f=strlit "jset").
{ unfold Qaxd.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[reflexivity|].
pose proof Enter as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs(jname_declaration true)Look)as Bad;discriminate Bad. }
subst f;destruct delegation_update_scope as(A&B&_);destruct delegation_jset_check as(R&All).
assert(Ok:YfiS p=true).
{ destruct(Ydhm Ycy en YQP C(fun f I=>Ysh f YQP(proj1(forallb_forall _ _)A f I)) (fun g f Ig I=>Ysh f YQP(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig)f I))_ _ Prior)as[L|(g&Ig&Ip)].
- exact(proj1(forallb_forall _ _)R _(lreach_sub _ _ _ _ L)).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)All _ Ig)_ Ip). }
assert(K:YfiQ xs=true).
{ destruct p;try contradiction;destruct Here as[-> ->];exact Ok. }
destruct xs as[|x xs];[discriminate K|];apply YfiR in K.
destruct(Yds s _ _ _ ls rt _ _ _ 0%nat(strlit "t")x Cs Enter(jname_declaration false)eq_refl eq_refl)as(tab&_&V&T).
exists tab;split;[exact T|];destruct K as[->| ->];[left|right];apply(YeJV s);assumption.
Qed.
End QbJ7.
Module QbJ8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJ7 QbJ3 QbIr QJ Qxe QaQ Qaxc QaL Qa0 Qad Qae QaT QU Qiq QaE Qnr QT QN Qau.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YfiU {F}(en:state 64 F)bs tx msg fence first owns tab:YZ en bs tx msg fence first owns ->YeJN en bs tx msg tab ->exists hp r,Yn en hp/\w2n hp<=w2n Yy/\Yq r=tab/\Ybj en hp r/\Yau owns r.
Proof.
intros(hp&old&fresh&warm&Ptr&_&Fit&_&_&_&_&_&_&_&B&T&W&Group&_) (base&specs&spec&Which&Member&Slot).
assert(Row:exists r,List.In r((old++fresh)++warm) /\Yq r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(YeJO en bs _ _ spec tab B Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeJO en tx _ _ spec tab T Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeJO en msg _ _ spec tab W Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;auto|exact E]. }
destruct Row as(r&I&Address);destruct(proj1 Group r I)as(Ready&Apart).
exists hp,r;auto.
Qed.
Theorem YfiV {F}(en:state 64 F)bs tx msg fence first owns log tab:YZ en bs tx msg fence first owns ->owns log YP ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "t")tab ->YeJN en bs tx msg tab ->YfiD en.
Proof.
intros Tables Log G T Slot;destruct(YfiU en bs tx msg fence first owns tab Tables Slot)as(hp&r&Ptr&Fit& <- &Ready&Apart).
exists hp,log,r;exact(conj Ptr(conj G(conj T(conj Ready(fun b n S=>Apart _ _ _ _ Log S))))).
Qed.
Theorem YfiW {F}(en u:state 64 F)bs tx msg fence first owns log:code en=Yi ->reached Ycy en(YMt false)u ->YZ u bs tx msg fence first owns ->owns log YP ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YfiD u.
Proof.
intros C Visit Tables O G.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YfiT en u tx C Visit Ts)as(tab&Named&Slots).
apply(YfiV u bs tx msg fence first owns log tab Tables O G Named).
destruct Slots as[Slot|Slot];[exists tx,tx_rows,(Build_record_table 16 20 24 32)|exists tx,tx_rows,(Build_record_table 48 32 32 8)];split;[right;left;auto|split;[cbn;tauto|exact Slot]|right;left;auto|split;[cbn;tauto|exact Slot]].
Qed.
End QbJ8.
Module QbJ9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ6 QbJ8 QbIh QbIj QbIl QbJ4 Qxe Qnr QQ QT QJ Qaq QaQ Qaxc QaC Qa0 QaT QU QaK QbIg Qam Qdo Qbk Qp6 Qac Qlf QG.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfiX {F}(s e:state 64 F)(x:exp 64):=match x with|Var Local name=>exists tab lo,sourceBase<=w2n tab/\Ya s name tab/\YPQ s lo tab 20 24|_=>exists bs tx msg fence first owns,YZ e bs tx msg fence first owns/\ (x=Ybb(strlit "ev")168 ->forall tab,eval s x=Some(ValWord tab) ->Yao e msg 152 tab)end.
Lemma YfiY {F}(s:state 64 F)g p off tab:FLOOKUP(globals s)g=Some(ValWord p) ->eval s(Ybb g off)=Some(ValWord tab) ->Yao s p off tab.
Proof.
intros G Read;destruct(YcNi s g off _ Read)as(holder&w&Gl&Dom&Slot&E).
rewrite G in Gl;injection Gl as<-;injection E as<-;exact(conj Dom Slot).
Qed.
Theorem YfiZ {F}(en s:state 64 F)site xs b ls rt:mapped en ->reached Ycy en site s ->YN site(strlit "htab_set")xs ->YfiF site=false ->Yfh9 site=false ->YfhJ site=false ->QJ.entry_call s(strlit "htab_set")xs b ls rt -> (forall x key value,xs=[x;key;value] ->YfiX s(set_locals ls(dec_clock s))x) ->exists hp r,YIb(set_locals ls(dec_clock s))hp r.
Proof.
intros M Visit Here Fw S R Enter Input;pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YfiP en s site xs(proj1 M)Visit Here Fw S R)as(x&key&value& -> &Cases).
specialize(Input x key value eq_refl).
destruct Cases as[->|[->|Fields]].
- destruct Input as(tab&lo&Base&T&St);exact(Yfh0 s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct Input as(tab&lo&Base&T&St);exact(Yfh0 s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct(Yds s _ _ b ls rt _ _ _ 0%nat(strlit "t")x(proj1 Ms)Enter Yfgx eq_refl eq_refl)as(tab&_&V&T).
set(e:=set_locals ls(dec_clock s))in*.
assert(Facts:exists bs tx msg fence first owns,YZ e bs tx msg fence first owns/\YeJN e bs tx msg tab).
{ destruct Fields as[->|[->|[->|[->| ->]]]];destruct Input as(bs&tx&msg&fence&first&owns&Tables&Warm);exists bs,tx,msg,fence,first,owns;split;try exact Tables;pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
- exists bs,(block_rows++[YaJ]),YaJ;split;[auto|split;[apply List.in_or_app;right;now left|exact(YfiY s _ bs 72 tab Bs V)]].
- exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(YfiY s _ tx 8 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 24 52 56 32);split;[right;left;auto|split;[cbn;tauto|exact(YfiY s _ tx 24 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(YfiY s _ tx 40 tab Ts V)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Warm eq_refl tab V)]]. }
destruct Facts as(bs&tx&msg&fence&first&owns&Tables&Slot).
destruct(YfiU e bs tx msg fence first owns tab Tables Slot)as(hp&r&Ptr&Fit& <- &Ready&Apart).
exists hp,r;exact(conj Ms(conj T(conj Ptr(conj Fit Ready)))).
Qed.
End QbJ9.
Module QbJA.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdu QdM QJ Qaq Qaj QN SiteTracker QfC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfU QpX Qo0 SiteEm Qch.
Section Prefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variables(leaf callee_mark:prog 64->bool)(callee:funname->bool).
Hypothesis same:forall x y,Yx y=Yx x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.QfU.Yxm root start P p.
Hypothesis calls:forall p f xs,callee f=true ->YN p f xs ->YhQ root start P p f xs.
Hypothesis scope:forallb(fun p=>negb(leaf p) ||forallb(fun q=>negb(callee_mark q))(subs p))(subs root)=true.
Theorem Yfia q t:Ye9 leaf callee root=true ->P start ->lreach root start q t ->callee_mark q=true ->P t.
Proof.
intros Check Init At Mark.
assert(Both:forall p s,lreach root start p s ->lreach p s q t ->Ye9 leaf callee p=true/\ P s).
{ intros p s Path;induction Path as[|p s x v Path IH Edge];intros Tail;[auto|].
pose proof(Yqu _ _ _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Edge)Tail)as From.
destruct(IH From)as(Q&Own).
assert(Off:leaf p=false).
{ pose proof(proj1(forallb_forall _ _)scope _(lreach_sub _ _ _ _ Path))as G.
apply orb_true_iff in G as[G|G];[exact(proj1(negb_true_iff _)G)|].
pose proof(proj1(forallb_forall _ _)G _(lreach_sub _ _ _ _ From))as Bad.
change(negb(callee_mark q)=true)in Bad;rewrite Mark in Bad;discriminate. }
clear IH From Tail;rename x into next.
destruct Edge;cbn[Ye9]in Q;rewrite Off in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(Yet5 root start P same leaf callee leaves calls p A s None u(lrs _ _ _ _ _ _ Path(l_seql p q0 s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s(dec_clock s)eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[Ye9];rewrite Off,Ord,B;reflexivity|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+exact(Yet5 root start P same leaf callee leaves calls p B(dec_clock s)None u(lrs _ _ _ _ _ _ Path(l_wbody g p s w H H0 H1))(same s(dec_clock s)eq_refl Own)H2 Logic.I).
+pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u(set_var key val(set_locals(locals s)u))eq_refl).
exact(calls(DecCall key sh f args _)f args Ready(conj eq_refl eq_refl)s body ls rt(Some(panSem.Return val))u Path Own H H0 Logic.I). }
exact(proj2(Both q t At(lr0 _ _))).
Qed.
End Prefix.
End QbJA.
Module QbJB.
Import Base.
Import panLang.
Import panSem panProps.
Import QfU Qdu QJ Qaj QQ QT2 SiteTracker Qaq Qac.
Import QbJA Qo0 SiteEm Qch.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variables(leaf mark:prog 64->bool)(callee:funname->bool).
Theorem Yfib q t:mapped start ->Ye9 leaf callee root=true ->forallb(fun p=>negb(leaf p) ||forallb(fun q=>negb(mark q))(subs p))(subs root)=true -> (forall p,leaf p=true ->ProofBatch0063.QfU.Yxm root start P p) -> (forall p f args,callee f=true ->YN p f args ->YhQ root start P p f args) ->P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Check Scope Leaves Calls Init At Mark.
set(Q:=fun s:state 64 F=>forall u,Yx u=Yx s ->memaddrs u=memaddrs start ->be u=be start ->P u).
assert(Same:forall s t,Yx t=Yx s ->Q s ->Q t).
{ intros s v E Hold u Eu;rewrite E in Eu;exact(Hold u Eu). }
assert(Domain:forall p z,lreach root start p z ->memaddrs z=memaddrs start/\be z=be start).
{ intros p z R;pose proof(Yaa _ _ _ _ R)as Path;split;[rewrite(proj2(path_mapped _ _ _ _ M Path));exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ Path)]. }
assert(Work:forall p f args,callee f=true ->YN p f args ->YhQ root start Q p f args).
{ intros p f args A H s body ls rt r z Site Inv Enter E Flow u Obs Dom Byte.
destruct(Domain _ _ Site)as(D&B).
pose proof(Calls p f args A H s body ls rt r z Site(Inv s eq_refl D B)Enter E Flow)as End.
destruct(evaluate_invariants _ _ _ _ E)as(Dz&_&Bz&_).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
assert(Leaf:forall p,leaf p=true ->ProofBatch0063.QfU.Yxm root start Q p).
{ intros p On s o z Path Live Run Flow u Obs Dom Byte.
destruct(Domain _ _ Path)as(D&B).
pose proof(Leaves p On s o z Path(Live s eq_refl D B)Run Flow)as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz&_&Bz&_).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
pose proof(Yfia root start Q leaf mark callee Same Leaf Work Scope q t Check(fun u MG D B=>locality start u MG D B Init)At Mark)as Finish.
exact(Finish t eq_refl(proj1(Domain _ _ At))(proj2(Domain _ _ At))).
Qed.
End Heap.
End QbJB.
Module QbJC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe QbIj Qnr Qex QG Qaf QJ Qaq SiteTracker QeN QU Qav QE7 Q7X QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIl QGV QbIn QcT QbIp QbJ9 Qlf QbM Qau Qa7.
Definition Yfic(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with Var Local n::_=>bool_decide(f=strlit "htab_set") &&(bool_decide(n=strlit "written")||bool_decide(n=strlit "set_for")) |_=>false end|_=>false end.
Example pair_local_scope:forallb(YaG Yfic YfhA)(functions guestAst)=true/\ (keeps_local(strlit "written")Yj5&&nobind(strlit "written")Yj5=true) /\ (keeps_local(strlit "set_for")Yj5&&nobind(strlit "set_for")Yj5=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfid {F}(s e:state 64 F)written second name tab:YiQ s written second ->(tab=written \/tab=second) ->Ya s name tab ->YfiX s e(Var Local name).
Proof.
intros(hp&a&b&Ptr&Al&Max&Gr)InTab Named.
assert(I:exists ar,List.In(auth_row tab ar)[auth_row written a;auth_row second b]).
{ destruct InTab as[->| ->];[exists a;now left|exists b;right;now left]. }
destruct I as(ar&Member);pose proof(proj1(proj1 Gr _ Member))as Ready.
pose proof Ready as(Base&_&_&Contents).
exists tab,tab;split;[exact Base|split;[exact Named|]].
exists hp,ar;split;[exact Ptr|split;[exact Al|split;[exact Max|split;[exact Contents|]]]].
assert(A:Yau(YtC tab tab)(auth_row tab ar)).
{ intros d len c k(-> & ->)Seg;left;pose proof(proj1(Ydn s hp _ c k Ready Seg))as Low;change(w2n tab<=w2n c)in Low;lia. }
exact(proj1(YfH _ _)A tab(w2n tab-w2n tab)(conj eq_refl eq_refl)).
Qed.
Definition Yfie {F}(en:state 64 F):=forall gate written second site s xs,lreach Ycy en Yj5 gate ->lreach Yj5 gate site s ->Yfic site=true ->YN site(strlit "htab_set")xs ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YiQ gate written second ->YiQ s written second.
Theorem Yfif input ctxt s0 k en site s name key value e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->YfhO en ->Yfie en ->reached Ycy en site s ->YN site(strlit "htab_set")[Var Local name;key;value] ->Yfh9 site=false ->YfhJ site=false ->(name=strlit "written" \/name=strlit "set_for") ->YfiX s e(Var Local name).
Proof.
intros D start Root Keys Carry Visit Here S R Names.
assert(M:Yfic site=true)by(destruct site;try contradiction;destruct Here as[-> ->];destruct Names as[->| ->];reflexivity).
destruct pair_local_scope as(Closed&KW&KS).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
pose proof(YfhB Yfic en s site Closed C Visit M)as Lex.
destruct(YfhQ input ctxt s0 k en site s _ D Root Lex Here S R Keys)as(gate&tab&second&P&Path&Order&Pair&First&Second).
pose proof(Carry gate tab second site s _ P Path M Here Order First Second Pair)as Live.
destruct Names as[->| ->].
- apply(Yfid s e tab second _ tab Live(or_introl eq_refl));unfold Ya;rewrite(Yjk _ _ _ _ _ KW Path);exact First.
- apply(Yfid s e tab second _ second Live(or_intror eq_refl));unfold Ya;rewrite(Yjk _ _ _ _ _ KS Path);exact Second.
Qed.
Lemma Yfig site x key value:YN site(strlit "htab_set")[x;key;value] ->Yfic site=true ->exists name,x=Var Local name/\(name=strlit "written" \/name=strlit "set_for").
Proof.
destruct site;cbn[YN];try contradiction;intros[-> ->];destruct x;try discriminate;match goal with|- context[Var ?sc _]=>destruct sc end;try discriminate;cbn[Yfic];intros P;apply andb_true_iff in P as(_&N);apply orb_true_iff in N;eexists;split;first[reflexivity|destruct N as[N|N];apply bool_decide_spec in N;auto].
Qed.
End QbJC.
Module QbJD.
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
Import QN QT QJ QQ Qac Qab Qbm QdH Qb0l QaP Qad Qae Qlf Q7X Qd8 QU Qaa QaN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qxe Qbj QS8 QqN Qbl Qbb QqB Qao.
Import SiteTracker.
Lemma Yfih {F}(s t:state 64 F)r:mapped s ->evaluate(Ybom,s)=(r,t) ->YaZ r ->exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ let mid:=set_var(strlit "code")val(set_locals(locals s)z)in lchild Ybom s first_tail mid/\ evaluate(first_tail,mid)=(r,last) /\Yl t=Yl last.
Proof.
intros M E Flow;unfold Ybom in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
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
- injection E as<- <-;destruct(YcN s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.
Lemma Yfii {F}(s t:state 64 F)r:mapped s ->evaluate(copy_tail,s)=(r,t) ->YaZ r ->exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")copy_args b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yl mid=Yl z/\ evaluate(Yboj,s)=(None,mid) /\evaluate(YVF,mid)=(r,t).
Proof.
intros M E Flow;unfold copy_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yboj,s))as[o mid]eqn:C in E.
assert(Out:YaZ o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
pose proof C as Run;unfold Yboj in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];injection Run as<- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as<- <-;destruct(YcN s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Lemma Yfij {F}(s t:state 64 F)dst i n tail r:mapped s ->Ya s YWz dst ->i<3 ->w2n dst+23<=dimword 64 ->evaluate(Seq(prefix_byte i n)tail,s)=(r,t) ->YaZ r ->exists u,evaluate(prefix_byte i n,s)=(None,u) /\evaluate(tail,u)=(r,t) /\ locals u=locals s/\globals u=globals s/\YdS s u(w2n dst)23.
Proof.
intros M D Off Fit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(prefix_byte i n,s))as[o u]eqn:B in E.
assert(Out:YaZ o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
assert(Done:o=None).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QS8.YdoK _ _ _ _ _ B).
- change(tag=strlit "EvmErr")in Out;subst tag;exfalso.
exact(Yk2 _(YkB 0) (prefix_byte i n)eq_refl s u _(proj1 M)B). }
subst o.
assert(Addr:eval s(Yboi i)=Some(ValWord(dst+n2w i)%w)).
{ unfold Yboi;destruct(N.eqb_spec i 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact D|exact(Ybh _ _ _ _ D)]. }
exists u;split;[exact B|split;[exact E|]].
apply(YFR(Yboi i) (Const(n2w n))s u(dst+n2w i)%w(w2n dst)23 Addr);[rewrite Yo by lia;lia|exact B].
Qed.
Lemma Yfik {F}(s t:state 64 F)dst:mapped s ->Ya s YWz dst ->w2n dst+23<=dimword 64 ->evaluate(Yboj,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdS s t(w2n dst)23.
Proof.
intros M D Room Run;destruct(Ydi s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
change(extra.OPT_MMAP(eval s)[increment YWz(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Ybh s _ dst _ D)in Args.
destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Addr:w2n(dst+n2w 3)%w=w2n dst+3)by(rewrite Yo by lia;reflexivity).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YXV en z(dst+n2w 3)%w 20 ret eq_refl eq_refl ltac:(reflexivity)ltac:(lia)Body)as Cells;pose proof(YOk en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[exact(eq_trans(f_equal(@globals _ _)Frame)Globals)|]].
intros a Away;change(memory(Yl t)a=memory s a);rewrite Frame;apply Cells;lia.
Qed.
Theorem Yfil {F}(s t:state 64 F)hp r:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Ybom,s)=(r,t) ->YaZ r ->exists mid last,lreach Ybom s YVF mid/\Ya mid YWz hp/\ evaluate(YVF,mid)=(r,last) /\Yl t=Yl last/\ Yn mid(Yac hp(n2w 24)) /\w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\ memaddrs mid=memaddrs s/\be mid=be s/\YdS s mid(w2n hp)23.
Proof.
intros M H Max Eval Flow.
destruct(Yfih s t r M Eval Flow)as(b&ls&rt&val&z&last&En&Alloc&Edge&Tail&End).
destruct(YeiZ s z _ b ls rt val(proj1 M)En Alloc)as(dst&nb&Hd&Arg& -> &Mem&Dom&Byte&Code&Keys&Top&Fit&Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as<-;injection Arg as N;subst nb.
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Room:w2n hp+23<=dimword 64)by(pose proof(w2n_lt(Yac hp(n2w 24)));lia).
set(entry:=set_var YWz(ValWord hp)(set_locals(locals s)z))in*.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Edge)as Lex.
pose proof(Yaa _ _ _ _ Lex)as Path.
change(reached Ybom s first_tail entry)in Path.
assert(Dst:Ya entry YWz hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yfij entry last hp 0 239 Ybol r(path_mapped _ _ _ _ M Path)Dst ltac:(lia)Room Tail Flow)as(u0&B0&R0&L0&G0&F0).
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ B0))as P0.
assert(D0:Ya u0 YWz hp)by(unfold Ya;rewrite L0;exact Dst).
destruct(Yfij u0 last hp 1 1 Ybok r(path_mapped _ _ _ _ M P0)D0 ltac:(lia)Room R0 Flow)as(u1&B1&R1&L1&G1&F1).
pose proof(reached_child _ _ _ _ _ _ P0(seq_right_run _ _ _ _ B1))as P1.
assert(D1:Ya u1 YWz hp)by(unfold Ya;rewrite L1;exact D0).
destruct(Yfij u1 last hp 2 0 copy_tail r(path_mapped _ _ _ _ M P1)D1 ltac:(lia)Room R1 Flow)as(u2&B2&R2&L2&G2&F2).
pose proof(reached_child _ _ _ _ _ _ P1(seq_right_run _ _ _ _ B2))as P2.
assert(D2:Ya u2 YWz hp)by(unfold Ya;rewrite L2;exact D1).
pose proof(path_mapped _ _ _ _ M P2)as Mu.
destruct(Yfii u2 last r Mu R2 Flow)as(p&loc&sh&v&fin&mid&Call&Copy&Fr&Copied&Rest).
pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run _ _ _ _ Copied))as Reached.
destruct(Yfik u2 mid hp Mu D2 Room Copied)as(L&G&Fcopy).
assert(Named:Ya mid YWz hp)by(unfold Ya;rewrite L;exact D2).
assert(Gl:globals mid=globals z)by(rewrite G,G2,G1,G0;reflexivity).
pose proof(reached_byte_order _ _ _ _ Reached)as Order.
exists mid,last;split;[exact(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Lex(l_seqr _ _ _ _ B0))(l_seqr _ _ _ _ B1))(l_seqr _ _ _ _ B2))(l_seqr _ _ _ _ Copied))|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yn;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[rewrite(proj2(path_mapped _ _ _ _ M Reached)),(proj2 M);reflexivity|split;[exact Order|]]].
intros a Away;rewrite(Fcopy a Away),(F2 a Away),(F1 a Away),(F0 a Away);exact(f_equal(fun m=>m a)Mem).
Qed.
Import Qq9 Qfi QgI.
Theorem Yfim {F}(s t:state 64 F)r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbG u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->evaluate(Ybom,s)=(r,t) ->YaZ r ->exists hp mid last,Yn s hp/\lreach Ybom s YVF mid/\ Ya mid YWz hp/\evaluate(YVF,mid)=(r,last) /\Yl t=Yl last/\scan mid/\ Yn mid(Yac hp(n2w 24)) /\w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy/\ YdS s mid(w2n hp)23/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
Proof.
intros scan M Gr Own E Out;pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_).
destruct(Yfil s t hp r M Ptr Cap E Out)as(mid&last&At&Dst&Tail&Frame&Top&Size&Names&Dom&Byte&Mem).
exists hp,mid,last;split;[exact Ptr|split;[exact At|split;[exact Dst|split;[exact Tail|split;[exact Frame|]]]]].
split;[|exact(conj Top(conj Size(conj Mem Names)))].
refine(Yemg s mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp _ 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own Ptr Top(Yl7 _ _)ltac:(lia)_ Dom Byte _).
- intros k InK;apply Names;destruct InK as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- intros a Fit _;exact(Mem a(or_introl Fit)).
Qed.
End QbJD.
Module QUs.
Import Qat.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qae Qa0 Qde QaT Qbk QZ QQ QJ Qab Qac QU QT QN Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt Qawe Qawg QVW QUW Qca Qab.
Import Parameters SourceSemantics.
Import QaP Qawj Qfi Qq9 QgI.
Import QbIM QkV QbIN Qxe QbJ Qli.
Import asm.
Import panLang.
Import Q1M QbIL Qao.
Import extra.
Import QOa QbIi Qlf QbIk QCY QbIm QbIn Qbm QaW.
Local Opaque evaluate Yi.
Definition YgN:prog 64:=match Yj5 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq loop _)))=>loop|_=>Skip end.
Definition Yfin n:exp 64:=panLang.Load One(increment(strlit "te")(n2w n)).
Example authorization_loop_shape:Yj5=Dec(strlit "auths")One(Yfin 144)(Dec(strlit "n")One(Yfin 152)(Dec(strlit "i")One(Const(n2w 0)) (Seq YgN(panLang.Return(Const(n2w 0)))))).
Proof. reflexivity. Qed.
Local Opaque YgN.
Theorem Yfio {F}(s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbG u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y9c=Some(ValWord msg) ->YsE s msg bs ->evaluate(Ycy,s)=(YdK raised ret,t) ->exists written second stop head last te ben auths count r,Yn s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\ YBF head Ym7 written 20 24 second/\Yys head second stop 20 24/\scan head/\YTn s head written/\ reached Ycy s YgN head/\evaluate(YgN,head)=(r,last) /\YaZ r/\clock t<=clock last/\Yl t=Yl last/\ Yj s msg 8=Word te/\Yj s msg 0=Word ben/\Yj head te 144=Word auths/\Yj head te 152=Word count/\ Ya head(strlit "written")written/\Ya head(strlit "set_for")second/\ Ya head(strlit "msg")msg/\Ya head(strlit "te")te/\Ya head(strlit "benv")ben/\ Ya head(strlit "auths")auths/\Ya head(strlit "n")count/\Ya head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(YfhM Ycy s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec(reached_root _ _)Run)as(tab&second&stop&gate&outer&te&ben&H&Base&Order&St&New&Sg&Fg&Site&Tail&Frame&Tv&Bv&W&Sf&Lm&Lt&Lb).
rewrite authorization_loop_shape in Site,Tail.
destruct(Yfh4 _ _ _ _ _ _ _ _ _ Site Tail)as(auths&u&ReadA&At1&R1&F1).
destruct(Yfh4 _ _ _ _ _ _ _ _ _ At1 R1)as(count&v&ReadN&At2&R2&F2).
destruct(Yfh4 _ _ _ _ _ _ _ _ _ At2 R2)as(i&last&I&At3&R3&F3).
injection I as<-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in*end.
assert(At:reached Ycy s YgN head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(YgN,head))as[r z]eqn:E.
assert(Exit:YaZ r/\Yl t=Yl z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first[reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_<=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _<-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow&Finish).
assert(Time:clock t<=clock z)by(pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(YJJ _ _ _ _ ReadA)as(a&La&A);change(Ya gate(strlit "te")a)in La;unfold Ya in La,Lt;rewrite Lt in La;injection La as<-.
destruct(YJJ _ _ _ _ ReadN)as(a&La&Nn);unfold Ya in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as<-.
assert(Sh:scan head)by(exact(Yy2 gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Site)eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold Ya in*;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
End QUs.
Module QbJE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import Qxe.
Import QpX SiteTracker.
Definition Yfip(f:funname):bool:=existsb(fun g=>bool_decide(f=g)) (List.map strlit["recover_authority";"warm_address";"validate_authorization_checks";"account_exists";
"charge_state_gas";"charge_gas";"htab_set";"get_pre_state_account";"get_code";"set_code";"increment_nonce"]).
End QbJE.
Module QbJF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QG QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import Qxe.
Import QbN.
Definition Yfiq:prog 64:=Call(Some(None,None))(strlit "htab_set") [Var Local(strlit "set_for");Var Local(strlit "authority");Const(n2w 1)].
Example publisher_parent:YqB Ybon(Seq Yfiq Ybom).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfir {F}(start s:state 64 F)q:code start=Yi ->reached QG.entry_call start q s ->Ybon q=true ->q=Ybom.
Proof.
intros C At Pass;destruct(YkQ _ _ _ _ _ publisher_parent C At Pass)as(u&Site&Child).
inversion Child;subst;try reflexivity;discriminate Pass.
Qed.
End QbJF.
Module QbJG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qbf Qae Qnr QG QY QJ Qaq SiteTracker QeN QE7 Q7X QQ QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QGV Qlf Qau Qa7.
Import QbJB QbJD QbJE QbJF QcY Qgk Qdu QfU QpX Qaj Qab.
Definition Yfis(q:prog 64):=Ybon q||Yl5 q.
Definition Yfit f:=Yfip f||arithmetic_reader 8 f.
Lemma YZU {F}(s t:state 64 F)written second:w2n written<=w2n second ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YiQ s written second ->YiQ t written second.
Proof.
intros Order Data Dom Byte Pair;pose proof Pair as(hp&a&b&H&A&Cap&_).
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(Top:Yn t hp)by(unfold Yn;rewrite G;exact H).
exact(Yvn s t written second hp hp Pair H Top A ltac:(lia)Dom Byte(fun c _ _=>f_equal(fun m=>m c)(f_equal fst Data))Order).
Qed.
Lemma Yfiu {F}(start en:state 64 F)root written second:mapped start ->reached QG.entry_call start root en ->w2n written<=w2n second ->let P:=fun t:state 64 F=>YiQ t written second in(forall site f xs,Yfip f=true ->YN site f xs ->YhQ root en P site f xs) -> (forall q,Yfis q=true ->ProofBatch0063.QfU.Yxm root en P q) /\ (forall q f args,Yfit f=true ->YN q f args ->YhQ root en P q f args).
Proof.
intros M At Order P Writers;pose proof(path_mapped _ _ _ _ M At)as Mg;split.
- intros q Leaf x o t Lex Live Run Flow;pose proof(Yaa _ _ _ _ Lex)as Visit;pose proof(path_mapped _ _ _ _ Mg Visit)as Mx.
apply orb_true_iff in Leaf as[Code|Pure].
+pose proof(Yfir start x q(proj1 M)(reached_trans _ _ _ _ _ _ At Visit)Code)as ->.
pose proof Live as(hp&a&b&H&Al&Max&_).
destruct(Yfil x t hp o Mx H Max Run Flow)as(mid&last&Sub&Name&Pub&End&Top&Size&_&Dom&Byte&Mem).
assert(Lm:P mid).
{ apply(Yvn x mid written second hp _ Live H Top(Yl7 _ _)ltac:(lia)Dom Byte);[intros;apply Mem;left;lia|lia]. }
pose proof(Yqu _ _ _ _ _ _ Lex Sub)as Within.
assert(Final:P last).
{ refine(YET YVF mid P(fun _=>false)Yfip(path_mapped _ _ _ _ Mx(Yaa _ _ _ _ Sub)) (fun x y _=>YZU x y written second ltac:(lia))_ _ _ o last Lm Pub Flow).
- intros p Bad;discriminate Bad.
- intros p f args Write Call u body loc sh r v V Inv Enter E Out;exact(Writers p f args Write Call u body loc sh r v(Yqu _ _ _ _ _ _ Within V)Inv Enter E Out).
- vm_compute;reflexivity.
}
exact(YZU last t written second ltac:(lia)(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Final).
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YZU x t written second ltac:(lia)(YdA no_reads YhD q Pure x t o(proj1 Mx)Run)D B Live).
- intros q f args Allow Call;apply orb_true_iff in Allow as[Write|Read];[exact(Writers q f args Write Call)|].
intros x body ls rt r z Lex Live(vs&Args&Look&_)Run _;pose proof(Yda _ _ _ _(proj1 Mg)Lex)as C.
rewrite C in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YZU x z written second ltac:(lia)(Yb2 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z r C Run)D B Live).
Qed.
End QbJG.
Module QbJH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qnr QJ SiteTracker QeN QE7 Q7X QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qlf Qau Qa7.
Import QbJB Qdu Qab Qvy QFK Qag QpX.
Example charge_heap_check:forallb(entry_ok(strlit "heap_ptr")fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbJH.
Module QbJI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGV Qau Qa7 Qlf Qad Qae QQ QJ QiQ QaU Q6q Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ.
Import lemmas.
Import QaT Qch.
Import Q7q QbH Qci Qke QaJ Qcg Qaq Qm1 Qfa Qfm QaS Qav QfU SiteTracker Qac QJ.
Example recovery_frontier_checks:check_marks[]Yk6=true/\ Yg2 Yk6=true/\ excludes_site YmN YmT Yk6=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfiv {F}(s t:state 64 F)hp out:code s=Yi ->base_addr s=n2w sourceBase ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yk6,s)=(out,t) ->Y9T out ->exists top,Yn t top/\ aligned 3 top/\ w2n hp<=w2n top<=w2n Yy.
Proof.
intros C Base H Low A Cap Run Resume.
destruct recovery_frontier_checks as(Marks&Pure&No).
assert(Init:YgD s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:YVO Yk6 s 0).
{ apply(Yb2H Yk6 s C Marks);intros lower Old key sh tail st Visit Bound.
exact(YbL3 Yk6 s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(YwY Yk6 s 0 C Base Rel(Yk6,s) (reached_root _ _)Pure _ t Run Resume(N.le_0_l _)Init)as(top&Top&_&_&Al).
assert(Floor:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YNG _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h&Ptr&Size).
rewrite Top in Ptr;injection Ptr as<-;exists top;auto.
Qed.
Definition Yfiw {F} root(gate:state 64 F)site xs written second:=forall u b ls rt out t hp,lreach root gate site u ->QJ.entry_call u(strlit "recover_authority")xs b ls rt ->YiQ u written second ->Yn u hp ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell.
Theorem Yfix {F} root(gate:state 64 F)site xs written second:mapped gate ->base_addr gate=n2w sourceBase ->w2n written<=w2n second ->Yfiw root gate site xs written second ->YhQ root gate(fun t=>YiQ t written second)site(strlit "recover_authority")xs.
Proof.
intros M Base Order Cells u b ls rt out t Path Pair Enter Run Good.
pose proof(Yaa _ _ _ _ Path)as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
change(b=Yk6)in Id;subst b.
pose proof Pair as(hp&a&d&H&A&Cap&Group).
pose proof(proj1(proj1(proj1 Group _(or_introl eq_refl))))as BaseW.
change(sourceBase<=w2n written)in BaseW.
pose proof(Yu7 u written second hp Pair H)as Floor.
assert(Res:Y9T out)by(destruct out as[[| | | |v|tag err|event]|];cbn in*;tauto).
destruct(Yfiv(set_locals ls(dec_clock u))t hp out(proj1 Mu) (eq_trans(YQC _ _ _ _ At)Base)H ltac:(lia)A Cap Run Res)as(top&Top&Al&Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Yvn u t written second hp top Pair H Top Al Size D B(Cells u _ ls rt out t hp Path Enter Pair H Run Good)Order).
Qed.
End QbJI.
Module QbJJ.
Import Qat.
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
Import Qlf Qau Qa7 Qar Qae Qad.
Open Scope N_scope.
Import QT QU QJ Qg0 QQ Qct.
Definition YkI(owns:word 64->N->Prop) (key b:word 64)n:=owns b n \/ (b=key/\ n=24).
Theorem Yfiy {F}(s t:state 64 F)hp owns prefix row suffix key value ret:Yd1 s hp(YkI owns key)(prefix++row::suffix) ->List.NoDup(map Yq(prefix++row::suffix)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n key ->w2n key+24<=w2n hp ->Yav row=20 -> (forall a,YcJ key 20 a ->YA key 24 a) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yd1 t stop(YkI owns key)(prefix++YdN row new::suffix) /\ forall b n a,YnK(YkI owns key)(prefix++suffix)b n ->YA b n a ->memory t a=memory s a.
Proof.
intros Group Unique Bounds Base Room Width Query Hp Al Cap M Tab K V Run.
apply(YcxU s t hp(YkI owns key)prefix row suffix key value ret Group Unique).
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
End QbJJ.
Module QbJK.
Import Qat.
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
Import Qlf Qau QdC Qa7 Qar Qae Qad.
Open Scope N_scope.
Import QT QU QJ QQ Qct.
Import QbJJ QGV.
Theorem Yfiz {F}(s t:state 64 F)hp owns row peer key value ret:Yd1 s hp owns[row;peer] ->Yq row<>Yq peer -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n key ->w2n key+24<=w2n hp ->Yav row=20 -> (forall b n,YV row b n ->YU key 24 b n) -> (forall a,YcJ key 20 a ->YA key 24 a) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top a,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yd1 t top owns[YdN row a;peer] /\ forall b n c,YnK owns[peer]b n ->YA b n c ->memory t c=memory s c.
Proof.
intros(Items&Apart)Ne Bounds Low High Width KeySafe Query Hp Al Cap M Tab K V Run.
set(Y:=YnK owns[peer]).
destruct(Items row(or_introl eq_refl))as(R&Safe).
destruct(Items peer(or_intror(or_introl eq_refl)))as(P&PSafe).
assert(PeerFit:forall b n,YV peer b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n Seg;destruct P as(B&_&S&Ct);exact(YhH _ _ _ _ _ _ Ct B S b n Seg). }
assert(YFit:forall b n,Y b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(p& [<-|[]] &S)];[exact(Bounds b n O)|exact(PeerFit b n S)]. }
assert(Single:Yd1 s hp(YkI Y key) [row]).
{ split;[|intros p q[<-|[]][<-|[]]N;contradiction].
intros p[<-|[]];split;[exact R|];intros b n c k[[O|(p& [<-|[]] &S)]|(-> & ->)]C.
- exact(Safe b n c k O C).
- exact(Apart row peer(or_introl eq_refl)(or_intror(or_introl eq_refl))Ne b n c k S C).
- exact(KeySafe c k C). }
destruct(Yfiy s t hp Y[]row[]key value ret Single ltac:(constructor;[intros[]|constructor])YFit Low High Width Query Hp Al Cap M Tab K V Run)as(top&a&Top&AlTop&Span&G&Keep).
assert(Frame:forall b n c,Y b n ->YA b n c ->memory t c=memory s c).
{ intros b n c O C;exact(Keep b n c(or_introl(or_introl O))C). }
destruct(proj1 G _(or_introl eq_refl))as(New&NewTableApart).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Pnew:YaC t top peer).
{ destruct P as(B&W&S&Ct);split;[exact B|split;[exact W|split;[exact S|]]].
refine(Yf3 s t hp top _ _ _(table_lanes peer)_ Ct(proj1 Span)W eq_refl D Byte _).
intros b n c Seg C;apply(Frame b n c);[right;exists peer;exact(conj(or_introl eq_refl)Seg)|exact C]. }
assert(Cross:Yau(YV peer)(YdN row a)).
{ intros b n c k S C;apply(NewTableApart b n c k);[left;right;exists peer;exact(conj(or_introl eq_refl)S)|exact C]. }
exists top,a;split;[exact Top|split;[exact AlTop|split;[exact Span|split;[|exact Frame]]]].
split.
- intros r[<-|[<-|[]]];[split;[exact New|]|exact(conj Pnew PSafe)].
intros b n c k O C;exact(NewTableApart b n c k(or_introl(or_introl O))C).
- intros p q[<-|[<-|[]]][<-|[<-|[]]]Different;try contradiction;[exact Cross|exact(YCG _ _ Cross)].
Qed.
Lemma Yfj0 {F}(s:state 64 F)hp owns a b:Yd1 s hp owns[a;b] ->Yd1 s hp owns[b;a].
Proof. apply YcxM;cbn;tauto. Qed.
Theorem Yfj1 {F}(s t:state 64 F)hp(X extra:word 64->N->Prop)written second a b tab key ret:let kept:=fun base len=>X base len \/extra base len in Yd1 s hp kept[auth_row written a;auth_row second b] -> (forall p k,kept p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n hp) ->written<>second ->(tab=written \/tab=second) ->88<=w2n key ->w2n key+24<=w2n hp -> (forall row,YaC s hp row ->Yq row=tab ->forall p k,YV row p k ->YU key 24 p k) -> (forall c,YcJ key 20 c ->YA key 24 c) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top a1 b1,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yd1 t top kept[auth_row written a1;auth_row second b1] /\ forall p k c,X p k ->YA p k c ->memory t c=memory s c.
Proof.
intros kept Gr Fits Ne[->| ->]Low High Away Query H Al Cap M Tab K V Run.
- destruct(Yfiz s t hp kept(auth_row written a)(auth_row second b)key(n2w 1)ret Gr Ne Fits Low High eq_refl(Away _(proj1(proj1 Gr _(or_introl eq_refl)))eq_refl)Query H Al Cap M Tab K V Run)as(top&a1&T&A&Bound&Pair&Frame).
exists top,a1,b;split;[exact T|split;[exact A|split;[exact Bound|split;[exact Pair|]]]].
intros p k c O C;exact(Frame p k c(or_introl(or_introl O))C).
- destruct(Yfiz s t hp kept(auth_row second b)(auth_row written a)key(n2w 1)ret(Yfj0 _ _ _ _ _ Gr)ltac:(change(second<>written);congruence)Fits Low High eq_refl(Away _(proj1(proj1 Gr _(or_intror(or_introl eq_refl))))eq_refl)Query H Al Cap M Tab K V Run)as(top&b1&T&A&Bound&Pair&Frame).
exists top,a,b1;split;[exact T|split;[exact A|split;[exact Bound|split;[exact(Yfj0 _ _ _ _ _ Pair)|]]]].
intros p k c O C;exact(Frame p k c(or_introl(or_introl O))C).
Qed.
End QbJK.
Module QbJL.
Import Qat.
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
Import Qlf Qau Qa7.
Open Scope N_scope.
Import QT QU QJ QQ QG.
Import extra.
Import Qak QUs Qjs Qex QcT SiteTracker Qaq.
Definition Yfj2(name:mlstring):list(exp 64):= [Var Local name;Var Local(strlit "authority");Const(n2w 1)].
Example delegation_insert_sites:allcalls(strlit "htab_set")YgN= [Yfj2(strlit "written");Yfj2(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Example delegation_table_locals:forallb(fun k=>keeps_local k YgN&&nobind k YgN) [strlit "written";strlit "set_for"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfj3 {F}(head u:state 64 F)q args body ls rt written second:mapped head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->lreach YgN head q u ->YN q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock u)in body=Yh guestFn_htab_set/\ exists tab key,(tab=written \/tab=second) /\Ya u(strlit "authority")key/\ Ya call(strlit "t")tab/\Ya call(strlit "key")key/\Ya call(strlit "value")(n2w 1).
Proof.
intros M W S Lex Here(vs&Args&Look&Tick)call.
pose proof(Yda _ _ _ _(proj1 M)Lex)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C setter_decl Look)as ->;split;[reflexivity|].
rewrite C in Look;destruct(Y2p _ _ _ Look)as(tab&key&val& -> &T&K&V).
pose proof(Yf0 _ _ _ _ _ _ Lex Here)as In;rewrite delegation_insert_sites in In.
assert(Slots:forall k,List.In k[strlit "written";strlit "set_for"] ->FLOOKUP(locals u)k=FLOOKUP(locals head)k).
{ intros k I;exact(Yjk k _ _ _ _(proj1(forallb_forall _ _)delegation_table_locals k I)Lex). }
assert(Operands:forall name,args=Yfj2 name ->Ya u name tab/\Ya u(strlit "authority")key/\val=n2w 1).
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
End QbJL.
Module QbJM.
Import Qat.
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
Import Qlf Qau QbM Qa7 Qar.
Open Scope N_scope.
Import QT QJ.
Import Qcv Qcy QZ.
Definition YxV {F}(s:state 64 F)tab:=let a:=table_arrays_at(YC0 s tab)in w2n(array_order a)+(Yc9 a+1)*8.
Lemma Yfj4 {F}(s:state 64 F)hp row:YaC s hp row ->YxV s(Yq row)<=w2n hp.
Proof.
intros R;unfold YxV;rewrite(Yrl s hp row(YaQ _ _ _ R)).
destruct R as(_&_&_&_&_&_&_&Bound&_);exact Bound.
Qed.
Lemma Yfj5 {F}(s t:state 64 F)tab:Yj t tab 48=Yj s tab 48 ->Yj t tab 80=Yj s tab 80 ->YxV t tab=YxV s tab.
Proof.
intros Ord Cap;unfold YxV,YC0,YPF;cbn[table_arrays_at array_order Yc9 array_half];now rewrite Ord,Cap.
Qed.
Lemma Yfj6 {F}(s:state 64 F)hp row key:YaC s hp row ->YxV s(Yq row)<=w2n key ->forall p k,YV row p k ->YU key 24 p k.
Proof.
intros R End p k Seg;unfold YxV in End;rewrite(Yrl s hp row(YaQ _ _ _ R))in End.
assert(AtKey:YaC s key row).
{ destruct R as(Base&Width&Stride&Min&Ks&Ns&Ord&Size&Shape).
exact(conj Base(conj Width(conj Stride(conj Min(conj Ks(conj Ns(conj Ord(conj End Shape)))))))). }
right;exact(proj2(Ydn s key row p k AtKey Seg)).
Qed.
End QbJM.
Module QbJN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qam QhI Qc8 QZ QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa6 Qax Qbc QaN.
Import panProps.
Import Ast.
Import Qa0a QxW QQ Qep.
Definition Yfj7:=Op asm.Add[Var Local(strlit "arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Lemma Yfj8 {F}(s:state 64 F)arr idx:Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->eval s Yfj7=Some(ValWord(Yn3 arr idx+n2w 8)%w).
Proof.
intros A I;cbn[Yfj7 eval extra.OPT_MMAP];rewrite A,I;unfold Yn3,YgW.
change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
Qed.
Lemma Yfj9 {F}(s t:state 64 F)arr idx p n width hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->Ya s(strlit "width")width ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->exists address,ret=ValWord address/\w2n p<=w2n address/\w2n address+w2n width<=hi.
Proof.
intros M A I Width(P&N)Fit High Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfj7]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One Yfj7))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(Yhi _ _ _ R)as(a& ->);destruct(Yhi _ _ _ S)as(b& ->).
pose proof(Ym0 _ _ _ _(Yvc s _ _ _ _ 16 A I)R)as W;change(memory s(Yn3 arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(Ym0 _ _ _ _(Yfj8 s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAp p n val hi(YaAo p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YNV _ _ _ _ _ _ _ Body)as(_&Next);destruct(YNV _ _ _ _ _ _ _ Next)as(G&Done).
lazymatch type of Done with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Wi:Ya en(strlit "width")width)by(apply Yat;[discriminate|exact Width]).
pose proof(Yuw _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as<-.
cbn[eval]in G;rewrite It,Wi in G;cbn[ValWord word_cmp]in G;destruct(decide(size=width))as[->|Ne];[exists addr;auto|].
change(Some(ValWord(if negb(bool_decide(size=width))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=width))eqn:Z in G;[apply bool_decide_spec in Z;contradiction|discriminate G].
Qed.
Lemma YfjA {F}(s t:state 64 F)arr count lo hi j(tab:word 64)ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "width")(n2w 20) ->Ysv s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\lo<=w2n key/\w2n key+27<=w2n tab.
Proof.
intros M A I W Rows J End Run;destruct(Rows j J)as(p&n&Row&L&_&Room).
destruct(Yfj9 s t arr _ p n(n2w 20)hi ret M A I W Row Room ltac:(pose proof(w2n_lt tab);lia)Run)as(k& -> &Low&Fit).
change(w2n(n2w 20:word 64))with 20 in Fit;exists k;repeat split;lia.
Qed.
End QbJN.
Module QbJO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qam QhI Qc8 QZ QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa6 Qax QaN.
Import panProps.
Import Ast.
Import Qa0a QxW QQ Qep QbJN.
Lemma YfjB {F}(s t:state 64 F)arr idx p n hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yh guestFn_tx_to_item,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\(key=n2w 0 \/w2n p<=w2n key/\w2n key+20<=hi).
Proof.
intros M A I(P&N)Fit High Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfj7]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One Yfj7))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(Yhi _ _ _ R)as(a& ->);destruct(Yhi _ _ _ S)as(b& ->).
pose proof(Ym0 _ _ _ _(Yvc s _ _ _ _ 16 A I)R)as W;change(memory s(Yn3 arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(Ym0 _ _ _ _(Yfj8 s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAp p n val hi(YaAo p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YNV _ _ _ _ _ _ _ Body)as(_&Next).
lazymatch type of Next with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Next.
assert(Test:eval en(Cmp Equal(RField 2(Var Local(strlit "it")))(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(size=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite It;reflexivity. }
cbn[evaluate_body]in Next;rewrite Test in Next.
destruct(bool_decide(size=n2w 0))eqn:Zero in Next;cbn[ValWord negb]in Next.
- rewrite(evaluate_eqn(panLang.Return _))in Next;cbn[evaluate_body eval]in Next;destruct(_<=?_)in Next;[injection Next as<- _|discriminate];exists(n2w 0);auto.
- rewrite(evaluate_eqn panLang.Skip)in Next;cbn[evaluate_body]in Next.
destruct(YNV _ _ _ _ _ _ _ Next)as(G&Done).
pose proof(Yuw _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as<-.
cbn[eval]in G;rewrite It in G;cbn[ValWord word_cmp]in G.
change(Some(ValWord(if negb(bool_decide(size=n2w 20))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=n2w 20))eqn:W in G;[apply bool_decide_spec in W;subst size|discriminate].
exists addr;split;[reflexivity|right;change(w2n(n2w 20:word 64))with 20 in*;lia].
Qed.
Theorem YfjC {F}(s t:state 64 F)arr count lo hi j(tab:word 64)ret p:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ysv s arr count lo hi ->j<count ->hi+7<=w2n tab -> (p=Yh guestFn_tx_to_item \/(p=Yh guestFn_tx_fixed_bytes/\Ya s(strlit "width")(n2w 20))) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M A I Rows J End[->|(-> &Width)]Run.
- destruct(Rows j J)as(ptr&n&Row&Low&_&Room).
destruct(YfjB s t arr _ ptr n hi ret M A I Row Room ltac:(pose proof(w2n_lt tab);lia)Run)as(key& -> & [Null|(L&Bound)]).
+exists key;auto.
+exists key;split;[reflexivity|right;lia].
- destruct(YfjA s t arr count lo hi j tab ret M A I Width Rows J End Run)as(key& -> &L&Bound);exists key;auto.
Qed.
End QbJO.
Module QbJP.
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
Import QG QJ Qav QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb7.
Import ProtectedGlobal.
Import Qbg Qa3D Qak Qgs Qc4.
Definition YfjD:=Yh guestFn_check_transaction.
Definition YfjE(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "price" /\f=strlit "check_transaction")|_=>false end.
Example admission_after_record:forallb(cut_entry Yig YfjE YvT)(functions guestAst)=true/\ Yft Yig YfjE YvT QG.entry_call=true/\ Yft Yig YfjE YvT Yf1=false/\ forallb(YaG YfjE Qc4.writer_family)(functions guestAst)=true/\ excludes_site YfjE Qc4.writer_family YtA=true/\ forallb(YaG YfjE YP6)(functions guestAst)=true/\excludes_site YfjE YP6 Yqt=true/\ YfjE Yas=false/\YfjE(Seq Yqt YsF)=false/\YfjE Yf1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbJP.
Module QbJQ.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3D Qc4 Qeg QhK Qbb.
Definition price_callees f:=existsb(fun k=>bool_decide(f=strlit k))["_rlp_validate_items_body";"acct_empty";"acct_new";"alloc";"calculate_blob_gas_price";"calculate_total_blob_gas";"check_transaction";"decode_account_from_leaf";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fee_mul";"get_account";"get_account_optional";"get_code";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"is_valid_delegation";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"min";"mpt_fail";"mul64x64";"nlz32";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"taylor_exponential";"trap_with";"trie_lookup";"trie_walk";"u256_add";"u256_add_carry";"u256_div";"u256_divmod";"u256_fits_word";"u256_from_word";"u256_is_zero";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_digits";"udivmod";"ws_account_leaf";"ws_get_account_optional";"ws_get_code"].
End QbJQ.
Module QbJR.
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
Import QJ QN QT.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QV3.
Definition validated_tail:=match Yef3 with Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QbJR.
Module QbJS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ QaP Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qjs Qhl Qyk.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YfjF f:=f=Yti \/f=block_reads \/f=transaction_code.
End QbJS.
Module QbJT.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3D Qak Qc4.
Definition YfjG:=match Ytz with Seq _ q=>q|_=>Skip end.
Definition YfjH:=match YfjG with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QaN.
End QbJT.
Module QbJU.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3D Qc4 QbJP Qeg QhK Qbb QaP Qgq Qyk Qdo Qhl Qjs QbJS.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YfjI {F}(en:state 64 F)bo off:=forall u field holder tab key t rv,reached YfjD en setter u ->YfjF field ->YEK u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return rv),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End QbJU.
Module QbJV.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3D Qc4 Qeg QhK Qbb QaP Qgq Qyk Qhl Qjs QbJT Qdo QbJS QbJU.
Local Abbreviation lookup:= (Yh guestFn_get_account).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YfjJ:=match YfjH with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition lookup_table_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t v,reached lookup en setter u ->YfjF field ->YEK u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End QbJV.
Module QbJW.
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
Import QG QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3D Qc4 QaB.
Lemma YfjK {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->exists body ls rt v z last,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ let ready:=set_var k v(set_locals(locals s)z)in child_run(DecCall k sh f args tail)s tail ready/\evaluate(tail,ready)=(None,last) /\t=YcU s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate];destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Ent:QJ.entry_call s f args b ls rt)by(exists vs;auto).
do 6 eexists;split;[exact Ent|split;[exact R|split;[eapply continuation_run;eassumption|split;[exact E|reflexivity]]]].
Qed.
End QbJW.
Module QbJX.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3D Qc4.
Lemma YfjL {F} g x y(s t:state 64 F):evaluate(If g x y,s)=(None,t) -> (child_run(If g x y)s x s/\evaluate(x,s)=(None,t)) \/ (child_run(If g x y)s y s/\evaluate(y,s)=(None,t)).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| | ]|]eqn:E;try discriminate.
pose proof(branch_run g x y s w E)as Edge;destruct(negb _)in Edge|-*;auto.
Qed.
End QbJX.
Module QbJY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa6 Qbc QaN.
Import panProps.
Import Ast.
Import Qa0a QYB QxW QQ QbJO QYJ Q9j Qdc.
Definition YfjM(fixed:bool):prog 64:=if fixed then YOT(strlit "tx_fixed_bytes")[loc "arr";loc "k";panLang.Const(n2w 20)]else YOT(strlit "tx_to_item")[loc "arr";loc "k"].
Definition YfjN:=panLang.Store(increment(strlit "tx")(n2w 152))(loc "w"):prog 64.
Definition Y4c(p:prog 64):=match p with Seq(If _(panLang.Call _ f _) (panLang.Call _ g _))_=>bool_decide(f=strlit "tx_fixed_bytes") &&bool_decide(g=strlit "tx_to_item")|_=>false end.
Definition recipient_guard:=match prefix_target Y4c[]YzL with Some(Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0)end.
Definition Y9v:=If recipient_guard(YfjM true)(YfjM false).
Definition YfjO:=match prefix_target Y4c[]YzL with Some(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Local Opaque evaluate Yi guestAst YfjO.
Lemma YfjP:FLOOKUP Yi(strlit "tx_to_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yh guestFn_tx_to_item,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfjQ {F}(s t:state 64 F) (fixed:bool)tx arr j count lo hi(tab:word 64):mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "arr")arr ->Ya s(strlit "k")(n2w j) ->Ysv s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(YfjM fixed,s)=(None,t) ->Ya t(strlit "tx")tx/\exists key,Ya t(strlit "w")key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M Tx A K Rows J End;destruct fixed;intro Run;destruct(YbEc _ _ _ _ Run)as(vs&pc&ls&sh&val&z&Args&L&Body& ->);cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as<-.
all:split;[apply Yat;[discriminate|exact Tx]|].
- unfold lookup_code in L;rewrite(proj1 M),Yad0 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YfjC en z arr count lo hi j tab val _ M ltac:(reflexivity)ltac:(reflexivity)Rows J End(or_intror(conj eq_refl eq_refl))Body)as(key& -> &Range).
exists key;exact(conj(YaT _ _ _)Range).
- unfold lookup_code in L.
rewrite(proj1 M),YfjP in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YfjC en z arr count lo hi j tab val _ M ltac:(reflexivity)ltac:(reflexivity)Rows J End(or_introl eq_refl)Body)as(key& -> &Range).
exists key;exact(conj(YaT _ _ _)Range).
Qed.
End QbJY.
Module QbJZ.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaB QaD Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC Qas QtE QbJ.
Import Q9j Q7E Q9z Q1s QaP QZ9 QnP QaXV QaO QahH.
Lemma YfjR {F} (s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbC7,s)=(None,t) ->forall a,w2n a+8<=w2n tx+208 ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbB1,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbBp(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame&p&n&ws& -> &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCB _ _ _ _ _ Tb Pair Body)as(_&_&_&Clean).
change(memory last a=memory s a);rewrite(Clean a);try(intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame(Yi6 a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Theorem YfjS {F}(s t:state 64 F)tx hp fp sp a:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(YEo,s)=(None,t) ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold YEo in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtE.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBN _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YI _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCC bound last _ _ _ _ Mb Pm O Tb Fit Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(YfjR bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_&H&H' &_);lia.
Qed.
Lemma YfjT {F}(s t:state 64 F)auth tx a hp fp sp:mapped s ->Ya s(strlit "tx")tx ->YaH s hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate((if auth:bool then YXp else YP1),s)=(None,t) ->exists next,YaH t next fp sp/\YbA next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,208<=i<400 ->a<>(tx+n2w i)%w)by(intros i R Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia).
destruct auth.
- destruct(YdVv s t(strlit "t")(n2w 4)YbBg Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YbCU s t a tx M Tx Tag(Away 272 ltac:(lia))(Away 280 ltac:(lia))Run hp fp sp P O ltac:(lia)).
- destruct(YdVv s t(strlit "t")(n2w 3)(match YP1 with If _ body _=>body|_=>Skip end)Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YcpT s t a tx M Tx Tag ltac:(intros;apply Away;lia)Run hp fp sp P O ltac:(lia)).
Qed.
Theorem YfjU {F}(s t:state 64 F)tx hp fp sp a rv:mapped s ->Ya s(strlit "tx")tx ->YaH s hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(Seq YEo after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(YaE YEo after_access s t rv eq_refl Run)as(u&Acc&Rest).
destruct(YfjS s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1&P1&O1&G1&E1).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YEo eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(YI _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(YaE YP1(Seq YXp YbBj)u t rv eq_refl Rest)as(v&Blob&R2).
destruct(YfjT u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia)Low Blob)as(h2&P2&O2&G2&E2).
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YP1 eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(YI _ u v _ Blob Mu)as Mv.
destruct(YaE YXp YbBj v t rv eq_refl R2)as(z&Auth&Sign).
destruct(YfjT v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia)Low Auth)as(h3&P3&O3&G3&E3).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaO.Ybf(strlit "tx")YXp eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(YbC3 z t tx rv a ltac:(intros d R Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv))Tz Sign)as(_&E4).
now rewrite E4,E3,E2,E1.
Qed.
End QbJZ.
Module QbJa.
Import Qco.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaB QaZ Q4B Qaa QQ Qaj QcY.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaM QaH Qgv QxW QfC Qas QtE QbJ QnP Q9j Q9z Q1s Qbp Qmr Qa1C QhC Qcz Qf1 QaO.
Import alignment.
Import QaXY QbJY QaX Qb3e Qj6 QqR Q9z.
Section Region.
Variable floor:N.
Hypothesis bound:floor<=400.
Definition YfjV {F}(se:senv)(p:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->sok se s ->w2n tx+400<=w2n hp ->evaluate(p,s)=(None,t) ->YaH t hp fp sp/\ forall a,w2n tx+floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Local Lemma prefix_read se {F} p:Ymo no_reads p=true ->@YfjV F se p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(Ygj _(@YhD F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaH;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store se {F} off e n:vsize se e=Some n ->off+8*n<=floor ->@YfjV F se(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Size Room s t tx hp fp sp M P O T So Lim E;split;[unfold YaH;rewrite(proj2(Ybl _ _ _ _ E));exact P|].
intros a After Before;change(evaluate(Store(increment tx_key(n2w off))e,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybh _ _ _ _ T)in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];cbn[ValWord]in E.
destruct(mem_stores(tx+n2w off)%w(flatten v)(memaddrs s)(memory s))as[m|]eqn:Write;[injection E as<-|discriminate].
eapply YDs;[apply YbBz|exact Write].
intros d D Eq;apply(f_equal w2n)in Eq;rewrite(Ydgv se s e v n So V Size)in D;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma YfjW se {F} off key i:sget se key=Some(Comb[One;One]) -> (i=0 \/i=1) ->off+8<=floor -> @YfjV F se(Store(increment tx_key(n2w off))(RField i(Var Local key))).
Proof.
intros Name I Off s t tx hp fp sp M P O T S Room E.
destruct(S _ _ Name)as(val&V&Sh);destruct(QbJ.YIH val Sh)as(x&y& ->).
assert(Read:exists w,eval s(RField i(Var Local key))=Some(ValWord w)).
{ destruct I as[->| ->];cbn[eval];rewrite V;[exists x|exists y];reflexivity. }
destruct Read as(w&W);destruct(YbS s t _ _ _ _(Ybh _ _ _ _ T)W E)as(_&_&Keep).
split;[unfold YaH;rewrite(proj2(Ybl _ _ _ _ E));exact P|].
intros cell Lo Hi;apply Keep;intro Eq;subst cell;rewrite Yo in Lo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_seq se {F} p q:QaO.framed tx_key p=true -> @YfjV F se p ->@YfjV F se q ->@YfjV F se(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya1 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybf _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YI _ _ _ _ Part M)Pu O Tu(sok_SP se s u A(YGa(p,s)None u Part(or_introl eq_refl)))Room End)as(Pt&Ct).
split;[exact Pt|intros a Low High;rewrite(Ct a Low High);apply Cu;assumption].
Qed.
Local Lemma prefix_decl se {F} key sh e p:key<>tx_key ->@YfjV F((key,sh)::se)p ->@YfjV F se(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;pose proof E as Raw;destruct(YdV _ _ _ _ _ _ E)as(v&u&V&Run& ->).
assert(Sh:shape_of v=sh)by(rewrite evaluate_eqn in Raw;cbn[evaluate_body]in Raw;rewrite V in Raw;destruct(bool_decide _)eqn:B in Raw;[apply bool_decide_spec in B;congruence|discriminate]).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact(YFB _ _ _ _ _ A Sh)|exact Room|exact Run].
Qed.
Local Lemma prefix_if se {F} e p q:@YfjV F se p ->@YfjV F se q ->@YfjV F se(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call se {F} key f args:@frame_call F f -> @YfjV F se(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a Low High;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Lemma prefix_bind se {F} key shape f args q:key<>tx_key ->@frame_call F f -> @YfjV F((key,shape)::se)q ->@YfjV F se(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T S Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Sh&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(z:=set_var key val(set_locals(locals s)mid))in*.
assert(Tz:Ya z tx_key tx)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Sz:sok((key,shape)::se)z)by(unfold z;apply YFB;[exact S|exact Sh]).
destruct(IH z last tx hp fp sp Mm Q O Tz Sz Room Body)as(Pt&Keep).
split;[exact Pt|intros a Lo Hi;change(memory last a=memory s a);rewrite(Keep a Lo Hi);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
End Region.
Definition YfjX {F}:=@YfjV 400 F.
Theorem YfjY {F}:@YfjX F[] (before_mark Y4c YKq).
Proof.
unfold YfjX;cbv[YKq YbD0 YQ3 YbCy YbCz prefix_target Yfu Y4c YzL Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;discriminate]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;first[match goal with|-(_<=_)%N=>lia end|exact(@Ycpf F)|exact(@Ycpe F)]].
Qed.
Theorem YfjZ {F}:@YfjV 208 F[] (before_mark YbC9 YKq).
Proof.
cbv[YKq YbD0 YQ3 YbCy YbCz prefix_target Yfu YbC9 YzL Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|apply YfjW;[lia|reflexivity|solve[left;reflexivity|right;reflexivity]|lia]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|first[exact(@Ycpf F)|exact(@Ycpe F)|exact(@YbBO F)|exact(@Ycpg F)]]|apply prefix_bind;[lia|discriminate|exact(@Ycph F)|]].
Qed.
Definition Yfja:=match YQ3 with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Theorem Yfjb {F}:@YfjV 208 F[] (before_mark(Yfu "lst")Yfja).
Proof.
cbv[Yfja YQ3 YbCy YbCz prefix_target Yfu YzL Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;first[match goal with|-(_<=_)%N=>lia end|exact(@YaHW F)]].
Qed.
Import QxW.
Theorem Yfjc {F}(s t:state 64 F)tx arr n hp fp sp lo hi:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->w2n tx+400<=w2n arr ->w2n arr+n*16<=w2n hp ->Ysv s arr n lo hi ->caller_path Y4c(Seq Y9v(Seq YfjN YfjO))t YKq s ->Ysv t arr n lo hi.
Proof.
intros M P O Tx Base End Rows Path;destruct(YfM _ _ _ _ _ Path)as(z&Run&Same).
destruct(YfjY s z tx hp fp sp M P O Tx ltac:(intros x sh Bad;discriminate)ltac:(lia)Run)as(_&Keep).
assert(Word:forall j k,j<n ->k=0 \/k=8 ->memory t(arr+n2w(j*16+k))%w=memory s(arr+n2w(j*16+k))%w).
{ intros j k J K;rewrite<-(f_equal(fun d=>fst d(arr+n2w(j*16+k))%w)Same:memory z(arr+n2w(j*16+k))%w=memory t(arr+n2w(j*16+k))%w).
apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
intros j J;destruct(Rows j J)as(p&l& (Pointer&Size) &Bounds);exists p,l;split;[|exact Bounds].
unfold descriptor;rewrite(proj2(YAB arr j 8)),(proj1(YAB arr j 8)).
rewrite(Word j 8 J(or_intror eq_refl));replace(j*16)with(j*16+0)by lia;rewrite(Word j 0 J(or_introl eq_refl)),N.add_0_r.
rewrite<-(proj1(YAB arr j 8)),<-(proj2(YAB arr j 8));auto.
Qed.
End QbJa.
Module QbJb.
Import Qac.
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
Import QU QaN QJ.
Local Opaque evaluate Yi.
Import QaB QaZ Q4B Qaa QQ Qfv Qaj QcY.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 QaM Qgv QfC Qas QtE QbJ Q9j Q1s Qbp QhC Qcz Qdx Qf1 QaO.
Import alignment.
Import QaXY QbJY QbJZ Qfv QaX.
Definition Yfjd(lo:N) {F} (pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->YaH t hp fp sp/\ forall a,w2n a+8<=w2n tx+lo ->memory t a=memory s a.
Local Lemma prefix_read(lo:N) {F} p:Ymo no_reads p=true ->@Yfjd lo F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(Ygj _(@YhD F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaH;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store(lo:N) {F} off e:lo<=off<400 -> @Yfjd lo F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold YaH;rewrite(proj2(Ybl _ _ _ _ E));exact P|].
intros a Low;eapply(YsW s t _ _(tx+n2w off)%w(w2n tx+lo)M(Ybh _ _ _ _ T));[rewrite Yo by(pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Local Lemma prefix_seq(lo:N) {F} p q:QaO.framed tx_key p=true -> @Yfjd lo F p ->@Yfjd lo F q ->@Yfjd lo F(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya1 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybf _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YI _ _ _ _ Part M)Pu O Tu A Room End)as(Pt&Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Local Lemma prefix_decl(lo:N) {F} key sh e p:key<>tx_key ->@Yfjd lo F p ->@Yfjd lo F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(YdV _ _ _ _ _ _ E)as(v&u&_&Run& ->).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact A|exact Room|exact Run].
Qed.
Local Lemma prefix_if(lo:N) {F} e p q:@Yfjd lo F p ->@Yfjd lo F q ->@Yfjd lo F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call(lo:N) {F} key f args:lo<=400 ->@frame_call F f -> @Yfjd lo F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Small Pure s t tx hp fp sp M P O T A Room E;destruct(Yqi _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a Low;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Lemma prefix_bind(lo:N) {F} key shape f args q:lo<=400 ->key<>tx_key ->@frame_call F f ->@Yfjd lo F q -> @Yfjd lo F(DecCall key shape f args q).
Proof.
intros Small Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtE.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body)as(Pt&Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Example recipient_to_access:prefix_target YbC9[strlit "tx"]YfjO=Some(Seq YEo after_access).
Proof. reflexivity. Qed.
Theorem Yfje {F}:@Yfjd 160 F(before_mark YbC9 YfjO).
Proof.
cbv[YfjO Y4c prefix_target YzL Yh guestFn_decode_transaction_rlp body before_mark YbC9].
repeat first[apply prefix_read;reflexivity|apply prefix_store;split;vm_compute;discriminate||reflexivity|apply prefix_seq;[reflexivity| |]|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|exact(@Ycpe F)]|apply prefix_bind;[lia|discriminate|exact(@Ycph F)|]].
Qed.
Theorem Yfjf {F}(s t:state 64 F)tx hp fp sp ret:mapped s ->Ya s(strlit "tx")tx ->aligned 3 tx ->YaH s hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->evaluate(YfjO,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tx+160 ->memory t cell=memory s cell.
Proof.
intros M Tx Al P O Fit Run.
destruct(Yg9 _ _ _ _ recipient_to_access _ _ _ _ _(reached_root _ s)Run)as(u&fin&Path&Site&Names&Rest).
destruct(Ysm _ _ _ _ _ Path _ _ Rest)as(exit&Exit&Same).
rewrite Run in Exit;injection Exit as<-.
destruct(YfM _ _ _ _ _ Path)as(z&Prefix&End).
destruct(Yfje s z tx hp fp sp M P O Tx Al Fit Prefix)as(Pz&Keep).
assert(Gu:globals z=globals u)by exact(f_equal snd End).
assert(Pu:YaH u hp fp sp)by(unfold YaH;rewrite<-Gu;exact Pz).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Names by(left;reflexivity);exact Tx).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
intros cell Low;pose proof(YfjU u fin tx hp fp sp cell ret Mu Tu Pu O Fit ltac:(lia)Rest)as Tail.
rewrite(f_equal(fun d=>fst d cell)Same:memory t cell=memory fin cell),Tail,<-(f_equal(fun d=>fst d cell)End:memory z cell=memory u cell);exact(Keep cell Low).
Qed.
End QbJb.
Module QbJc.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QZ QaH QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qaa Qa6 QaM QaN.
Import panProps.
Import Ast.
Import Qa0a QxW QQ QYJ QbJX Qdc QaD QbJY QbJb QaXY QnP Qd1 QaP.
Import alignment.
Local Opaque evaluate Yi guestAst YfjO.
Local Lemma Yfjg {F}:@YcpZ F Y9v.
Proof. unfold Y9v;apply region_if;unfold YfjM,YOT;apply Ycpb;[apply YbBO|apply Ycpg]. Qed.
Local Example returns_tx:YbQD(strlit "tx")YfjO=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfjh {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):mapped b ->evaluate(Seq Y9v(Seq YfjN YfjO),b)=(Some(panSem.Return ret),fin) ->Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->Ysv b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->YaH b hp fp sp ->YbA hp fp sp ->w2n tx+400<=w2n hp ->exists key,ret=ValWord tx/\Yj fin tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaE Y9v _ b fin ret eq_refl Exec)as(c&Read&Rest).
destruct(YaE YfjN _ c fin ret eq_refl Rest)as(after&Put&Tail).
destruct(Yfjg b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc&_).
assert(Q:Ya c(strlit "tx")tx/\exists key,Ya c(strlit "w")key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab)).
{ destruct(YfjL _ _ _ _ _ Read)as[(_&E)|(_&E)];[exact(YfjQ b c true tx arr j count lo hi tab Mb Tx A K Rows J End E)|exact(YfjQ b c false tx arr j count lo hi tab Mb Tx A K Rows J End E)]. }
destruct Q as(T&key&W&Bounds).
destruct(YbS c after _(loc "w")_ key(Ybh c _ tx(n2w 152)T)W Put)as(_&Cell&_).
destruct(Ybl _ _ _ _ Put)as(L&G).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite L;exact T).
assert(Pa:YaH after hp fp sp)by(unfold YaH;rewrite G;exact Pc).
exists key;split;[eapply(YbQE _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yj;exact(eq_trans(Yfjf after fin tx hp fp sp ret(YI _ _ _ _ Put(YI _ _ _ _ Read Mb))Ta Al Pa O Fit Tail(tx+n2w 152)%w ltac:(rewrite Yo by(pose proof(w2n_lt hp);lia);lia))Cell).
Qed.
End QbJc.
Module QbJd.
Import Qbc.
Import alignment.
Import QaX.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QbB QaZ Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ Qmr QbJY QbB QaO QbJX Qaa.
Definition Yfji {F}(s:state 64 F)key(bounds:option(N*N)):=match bounds with|None=>True|Some(lo,hi)=>exists w,Ya s key w/\lo<=w2n w<=hi end.
Definition Yfjj key pre(p:prog 64)post:=forall F(s t:state 64 F),Yfji s key pre ->evaluate(p,s)=(None,t) ->Yfji t key post.
Definition Yfjk(x y:option(N*N)):=match x,y with|Some(l,h),Some(l',h')=>Some(N.min l l',N.max h h')|_,_=>None end.
Lemma Yfjl {F}(s:state 64 F)key x y:Yfji s key x \/Yfji s key y ->Yfji s key(Yfjk x y).
Proof. destruct x as[[l h]|],y as[[m n]|];cbn;auto;intros[(w&K&B)|(w&K&B)];exists w;split;[exact K|lia|exact K|lia]. Qed.
Lemma Yfjm key pre p:QaO.framed key p=true ->Yfjj key pre p pre.
Proof. intros Check F s t B Run;destruct pre as[[lo hi]|];[|exact Logic.I].
destruct B as(w&K&H);exists w;split;[unfold Ya;rewrite(QaO.Ybf _ _ Check _ _ _ Run Logic.I);exact K|exact H]. Qed.
Lemma Yfjn key pre n:Yfjj key pre(Assign Local key(Const(n2w n))) (Some(w2n(n2w n:word 64),w2n(n2w n:word 64))).
Proof. intros F s t _ Run;destruct(YcZ _ _ _ _ Run)as(v& [= <-] & ->);exists(n2w n);split;[apply YaT|lia]. Qed.
Lemma Yfjo key lo hi n:hi+n<dimword 64 ->Yfjj key(Some(lo,hi)) (Assign Local key(increment key(n2w n)))(Some(lo+n,hi+n)).
Proof. intros Fit F s t(w&K&B)Run;destruct(YcZ _ _ _ _ Run)as(v&E& ->);rewrite(Ybh _ _ _ _ K)in E;injection E as<-.
exists(w+n2w n)%w;split;[apply YaT|rewrite Yo by lia;lia]. Qed.
Lemma Yfjp key lo mid hi p q:Yfjj key lo p mid ->Yfjj key mid q hi ->Yfjj key lo(Seq p q)hi.
Proof. intros L R F s t H Run;destruct(Ya1 _ _ _ _ Run)as(u&X&Y);exact(R F u t(L F s u H X)Y). Qed.
Lemma Yfjq key lo a b g p q:Yfjj key lo p a ->Yfjj key lo q b ->Yfjj key lo(If g p q)(Yfjk a b).
Proof. intros L R F s t H Run;apply Yfjl;destruct(YfjL _ _ _ _ _ Run)as[(_&E)|(_&E)];[left;exact(L F s t H E)|right;exact(R F s t H E)]. Qed.
Definition Yfjr key pre mark p target post:=forall F(s t:state 64 F),Yfji s key pre ->caller_path mark target t p s ->Yfji t key post.
Lemma Yfjs key b mark p:mark p=true ->Yfjr key b mark p p b.
Proof. intros Mark F s t B P;inversion P;subst;congruence. Qed.
Lemma Yfjt key pre mid post mark target p q:mark(Seq p q)=false ->Yfjj key pre p mid ->Yfjr key mid mark q target post ->Yfjr key pre mark(Seq p q)target post.
Proof. intros No L R F s t B P;inversion P;subst;try congruence;eapply R;[eapply L;eassumption|eassumption]. Qed.
Lemma Yfju key pre post mark target name sh e q:mark(Dec name sh e q)=false ->key<>name ->Yfjr key pre mark q target post ->Yfjr key pre mark(Dec name sh e q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w&K&B);exists w;split;[apply Yat;[congruence|exact K]|exact B]. Qed.
Lemma Yfjv key pre post mark target n sh q:mark(Dec key sh(Const(n2w n))q)=false ->Yfjr key(Some(w2n(n2w n:word 64),w2n(n2w n:word 64)))mark q target post ->Yfjr key pre mark(Dec key sh(Const(n2w n))q)target post.
Proof. intros No IH F s t B P;inversion P;subst;try congruence;match goal with H:eval _(Const _) =Some _|-_=>injection H as<- end;eapply IH;[|eassumption].
exists(n2w n);split;[apply YaT|lia]. Qed.
Lemma Yfjw key pre post mark target name sh f args q:mark(DecCall name sh f args q)=false ->key<>name ->Yfjr key pre mark q target post ->Yfjr key pre mark(DecCall name sh f args q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w&K&B);exists w;split;[apply Yat;[congruence|exact K]|exact B]. Qed.
Local Ltac solve_interval_step:=first[apply Yfjm;reflexivity|apply Yfjn|apply Yfjo;vm_compute;reflexivity|eapply Yfjp;[solve_interval_step|solve_interval_step]|eapply Yfjq;[solve_interval_step|solve_interval_step]].
Local Ltac solve_interval_path:=first[apply Yfjs;reflexivity|eapply Yfjt;[reflexivity|solve_interval_step|solve_interval_path]|eapply Yfju;[reflexivity|discriminate|solve_interval_path]|eapply Yfjv;[reflexivity|solve_interval_path]|eapply Yfjw;[reflexivity|discriminate|solve_interval_path]].
Theorem Yfjx:exists b,Yfjr(strlit "k")None Y4c YKq(Seq Y9v(Seq YfjN YfjO))b/\ b=Some(3,5).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
Theorem Yfjy:exists b,Yfjr(strlit "nfields")None(Yfu "lst")YQ3 YbD0 b/\ b=Some(9,14).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
End QbJd.
Module QbJe.
Import Qf1 Qaa QbJd Qbc.
Import alignment.
Import QaX.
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
Import QU QaN Qak QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ Q9j Qmr Qa0b QbJX QaZ.
Definition Yfjz:=match prefix_target(YaeT "nfields")[]YQ3 with Some q=>q|None=>Skip end.
Definition field_choice:=match Yfjz with Dec _ _ _(Seq c _)=>c|_=>Skip end.
Definition Yfk0 {F}(s:state 64 F)lo hi:=exists flag addr size tail,FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord tail]) /\ lo<=w2n addr/\w2n addr+w2n size=hi.
Definition Yfk1 es:=Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")es:prog 64.
Lemma Yfk2 {F}(s t:state 64 F)p len es:mapped s ->w2n p+w2n len<dimword 64 ->extra.OPT_MMAP(eval s)es=Some[ValWord p;ValWord len] ->evaluate(Yfk1 es,s)=(None,t) ->Yfk0 t(w2n p)(w2n p+w2n len).
Proof.
intros M End Args Run;destruct(Yqi _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&A&Look&Body& ->).
rewrite Args in A;injection A as<-;rewrite(proj1 M)in Look.
destruct(YaAu _ _ _(YaAt p len pc ls sh(dec_clock s)mid v M Look Body)End)as(f&a&n& -> &Lo&Hi).
exists f,a,n,len;split;[cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Theorem Yfk3 {F}(s t:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->0<w2n len ->w2n p+w2n len<dimword 64 ->evaluate(field_choice,s)=(None,t) ->Yfk0 t(w2n p)(w2n p+w2n len).
Proof.
intros M P Len Positive End Run;destruct(YfjL _ _ _ _ _ Run)as[(_&Typed)|(_&Untyped)].
- destruct(Ya1 _ _ _ _ Typed)as(u&Read&Rest).
assert(Add:w2n(p+n2w 1)%w=w2n p+1)by(apply Yo;lia).
assert(Sub:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
set(es:=[increment(strlit "p")(n2w 1);Op asm.Sub[Var Local(strlit "len");Const(n2w 1)]]:list(exp 64)).
assert(Args:extra.OPT_MMAP(eval s)es=Some[ValWord(p+n2w 1)%w;ValWord(len-n2w 1)%w]).
{ unfold es;cbn[extra.OPT_MMAP];rewrite(Ybh _ _ _ _ P);cbn[eval extra.OPT_MMAP];rewrite Len;reflexivity. }
destruct(Yfk2 s u _ _ es M ltac:(rewrite Add,Sub;lia)Args Read)as(f&a&n&z&Top&Low&High).
lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(QaO.Ybf(strlit "top")q eq_refl _ _ _ Rest Logic.I)as Frame end.
exists f,a,n,z;split;[rewrite Frame;exact Top|rewrite Add in Low,High;rewrite Sub in High;lia].
- destruct(YfjL _ _ _ _ _ Untyped)as[(_&Read)|(_&Bad)].
+exact(Yfk2 s t p len[Var Local(strlit "p");Var Local(strlit "len")]M End ltac:(cbn[extra.OPT_MMAP eval];rewrite P,Len;reflexivity)Read).
+rewrite evaluate_eqn in Bad;cbn[evaluate_body eval]in Bad;repeat match type of Bad with context[match ?x with _=>_ end]=>destruct x in Bad end;discriminate.
Qed.
Local Definition Yfk4:=match Yfjz with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Lemma Yfk5 {F} mark tgt(t:state 64 F)p s keys:caller_path mark tgt t p s ->prefix_target mark keys p=Some tgt ->YB0 keys s t.
Proof.
intros Path;induction Path as[Hit|k sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|k sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];intros Check name InName;[reflexivity|..].
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st st v B name InName).
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(_&&_)%bool eqn:B in Check;[|discriminate].
apply andb_true_iff in B as(_&All);rewrite forallb_forall in All;rewrite(IH Check name InName);exact(QaO.Ybf name a(All name InName)_ _ _ Step Logic.I).
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st mid v B name InName).
Qed.
Local Example top_slot_path:prefix_target(Yfu "lst")[strlit "top"]Yfk4=Some YbD0.
Proof. reflexivity. Qed.
Definition top_at(pr:prog 64):=forall F(s b:state 64 F)p len,mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->0<w2n len ->w2n p+w2n len<dimword 64 ->caller_path(Yfu "lst")YbD0 b pr s ->Yfk0 b(w2n p)(w2n p+w2n len).
Local Lemma Yfk6:top_at(Seq field_choice Yfk4).
Proof.
intros F s b p len M P Len Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(field_choice,s)=(None,?u),Tail:caller_path _ _ _ Yfk4 ?u|-_=>destruct(Yfk3 s u p len M P Len Pos End Run)as(f&a&n&tail&Top&Bounds);exists f,a,n,tail;split;[rewrite(Yfk5 _ _ _ _ _ _ Tail top_slot_path(strlit "top")(or_introl eq_refl));exact Top|exact Bounds]end.
Qed.
Local Lemma Yfk7 p q:QaO.framed(strlit "p")p=true ->QaO.framed(strlit "len")p=true ->top_at q ->top_at(Seq p q).
Proof.
intros PP LL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(p,s)=(None,?u),Tail:caller_path _ _ _ q ?u|-_=>apply(Next F u b addr len(YI _ _ _ _ Run M));[unfold Ya;rewrite(QaO.Ybf _ _ PP _ _ _ Run Logic.I);exact P|unfold Ya;rewrite(QaO.Ybf _ _ LL _ _ _ Run Logic.I);exact L|exact Pos|exact End|exact Tail]end.
Qed.
Local Lemma Yfk8 k sh e q:k<>strlit "p" ->k<>strlit "len" ->top_at q ->top_at(Dec k sh e q).
Proof.
intros NP NL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Tail:caller_path _ _ _ q(set_var k ?v s)|-_=>exact(Next F(set_var k v s)b addr len M(Yat s k v _ _ NP P)(Yat s k v _ _ NL L)Pos End Tail)end.
Qed.
Theorem Yfk9:top_at YQ3.
Proof.
cbv[YQ3 YbCy YbCz prefix_target Yfu YzL Yh guestFn_decode_transaction_rlp body].
repeat first[exact Yfk6|apply Yfk7;[reflexivity|reflexivity|]|apply Yfk8;[discriminate|discriminate|]].
Qed.
End QbJe.
Module QbJf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QqW Qam4 Qch QcT QeN SiteTracker Qex QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QUs QaN QsB QbJe Qaq QpX.
Definition YfkA(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "authority")|_=>false end.
Definition YfkB(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Definition YfkC(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual(Var Local k)_)_ _) (Seq(If _ _ _)_) =>bool_decide(k=strlit "cid_ok")|_=>false end.
Definition YfkD:=match YgN with While _(Dec _ _ _(Dec _ _ _ b))=>b|_=>Skip end.
Definition Y2m:=List.hd Skip(List.filter YfkC(subs YfkD)).
Definition YD5:=match Y2m with Seq q _=>q|_=>Skip end.
Definition YfkE:exp 64:=Cmp asm.NotEqual(Var Local(strlit "authority"))(panLang.Const(n2w 0)).
Definition Yi2:=match Y2m with Seq _(Seq(If _ b _)_)=>b|_=>Skip end.
Definition YfkF:=match Y2m with Seq _(Seq _ b)=>b|_=>Skip end.
Example selection_shapes:inside_mark YfkA YfkB YgN=true/\ List.filter YfkA(subs YgN)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YfkD] /\ first_mark_before_call YfkC(strlit "htab_set")YfkD=Some Y2m/\ prefix_target YfkC[strlit "authority"]YfkD=Some Y2m/\ Y2m=Seq YD5(Seq(If YfkE Yi2 Skip)YfkF) /\ allcalls(strlit "htab_set")YD5=[] /\allcalls(strlit "htab_set")YfkF=[] /\ keeps_local(strlit "authority")Yi2&&nobind(strlit "authority")Yi2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfkG {F} root(head u:state 64 F)q args key:inside_mark YfkA YfkB root=true ->List.filter YfkA(subs root)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YfkD] ->lreach root head q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach root head Y2m before/\ Ya before(strlit "authority")(n2w 0) /\evaluate(YD5,before)=(None,chosen) /\ Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach Yi2 chosen q u.
Proof.
intros Inside Names Site Here Key;destruct selection_shapes as(_&_&Prefix&Slots&Shape&NoSelect&NoBump&Keep).
assert(Mark:YfkB q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y3D _ _ _ _ _ _ Inside Site Mark)as(node&s&I&Scope&Path).
assert(List.In node(List.filter YfkA(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v& [= <-] &Rest)];[contradiction|].
destruct(YuB _ _ _ _ _ _ _ _ Prefix Rest Here)as(before&P&Tail).
pose proof(Yfk5 _ _ _ _ _ _ P Slots(strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
assert(At:lreach root head Y2m before).
{ eapply Yqu;[exact Scope|];eapply Yqu;[eapply lrs;[apply lr0|apply l_dec;reflexivity]|exact(YBN _ _ _ _ _ P)]. }
rewrite Shape in Tail;destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Left|(chosen&E&Next)]];[contradiction| |].
{ pose proof(Yf0 _ _ _ _ _ _ Left Here)as Bad;rewrite NoSelect in Bad;contradiction. }
destruct(lreach_seq _ _ _ _ _ Next)as[(-> &_)|[Gate|(s1&_&Wrong)]];[contradiction| |].
2:{ pose proof(Yf0 _ _ _ _ _ _ Wrong Here)as Bad;rewrite NoBump in Bad;contradiction. }
destruct(YdMY _ _ _ _ _ _ Gate)as[(-> &_)|(w&Test&Body)];[contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Take.
2:{ pose proof(Yf0 _ _ _ _ _ _ Body Here)as Bad;contradiction. }
assert(Actual:Ya chosen(strlit "authority")key)by(unfold Ya in*;rewrite(Yjk _ _ _ _ _ Keep Body)in Key;exact Key).
exists before,chosen;split;[exact At|split;[exact Z|split;[exact E|split;[exact Actual|split;[|exact Body]]]]].
intros ->;cbn[YfkE eval]in Test;rewrite Actual in Test;injection Test as<-;discriminate Take.
Qed.
Theorem YfkH {F}(head u:state 64 F)q args key:lreach YgN head q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach YgN head Y2m before/\ Ya before(strlit "authority")(n2w 0) /\evaluate(YD5,before)=(None,chosen) /\ Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach Yi2 chosen q u.
Proof.
exact(YfkG YgN head u q args key(proj1 selection_shapes)(proj1(proj2 selection_shapes))).
Qed.
End QbJf.
Module Q7a.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QqW QcT QeN SiteTracker QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QUs QaN Qaq QpX.
Import QbJf QaB QaZ Qlf QW7 Qsy QT QQ Qac QN Qab QbEy Q7q Qct Qar.
Import SourceSemantics Parameters.
Definition YfkI(p:prog 64):=match p with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YfkJ(p:prog 64):=match p with If _ b _=>b|_=>Skip end.
Definition YfkK:=YfkJ YD5.
Definition YmD:=YfkJ YfkK.
Definition YfkL:=match YmD with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YRN:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "rec")]:prog 64.
Definition Y64:=match YfkJ YfkL with Seq _ q=>q|_=>Skip end.
Definition YfkM:=match Y64 with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ytm:exp 64:=Var Local(strlit "auth").
Example selection_ast:YD5=If(YfkI YD5)YfkK Skip/\ YfkK=If(YfkI YfkK)YmD Skip/\ YmD=DecCall(strlit "rec")One(strlit "recover_authority")[Ytm]YfkL/\ YfkL=If(YfkI YfkL)(Seq YRN Y64)Skip/\ Y64=DecCall(strlit "ok")One(strlit "validate_authorization_checks")[Ytm;Var Local(strlit "rec")]YfkM/\ YfkM=If(YfkI YfkM)(Assign Local(strlit "authority")(Var Local(strlit "rec")))Skip.
Proof. repeat split;reflexivity. Qed.
Lemma YfkN {F} g body(s t:state 64 F):evaluate(If g body Skip,s)=(None,t) ->s<>t ->lchild(If g body Skip)s body s/\evaluate(body,s)=(None,t).
Proof.
intros E D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as Eq;contradiction.
Qed.
Import Qcg Qm1 QbH Qav QoF Qfm Qfa Qdn QaS Qd4 Qke.
Definition YfkO(p:prog 64):=check_marks[]p&&Yg2 p&&excludes_site YmN YmT p.
Example selection_floors:YfkO YfkL=true/\YfkO Yi2=true/\ forallb(YaG YfkB writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfkP {F}(s t:state 64 F)key:mapped s ->Ya s(strlit "authority")(n2w 0) ->evaluate(YD5,s)=(None,t) ->Ya t(strlit "authority")key ->key<>n2w 0 ->exists ls z,lreach YD5 s YmD s/\ QJ.entry_call s(strlit "recover_authority")[Ytm]Yk6 ls One/\ evaluate(Yk6,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord key)),z) /\ forall low,YaK low(globals z) ->YaK low(globals t).
Proof.
intros M Zero Run Chosen Nz.
destruct selection_ast as(A&B&C&D&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
rewrite A in Run;destruct(YfkN _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(YfkN _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YD5 s YmD s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YHV _ _ _ _ _ s t Capture)as Tick.
destruct(Yhl _ _ _ _ _ _ _ Capture)as(vs&body&ls&rt&val&z&endst&Args&Look&Recover&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Yk6,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as ->_ ->|discriminate].
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof Tail as Save;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Recover)(proj1 M))as CodeZ.
unfold Ya in Chosen;rewrite Yeiq in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros<-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite D in Tail;destruct(YfkN _ _ _ _ Tail Diff2)as(_&Sequence).
destruct(YMR _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall k,FLOOKUP(locals check)k=FLOOKUP(locals mid)k).
{ intro k;exact(YeJ k(YRN,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
rewrite E in Checked;destruct(Yhl _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&_&_&_&Accept& ->).
rewrite Yeiq in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(YfkN _ _ _ _ Accept Diff3)as(_&Assign).
destruct(Ya3s _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
exists ls,z;split;[exact Path|split;[exists vs;auto|split;[exact Recover|]]].
intros low Init;apply(YNG YfkL mid _ low None CodeZ eq_refl eq_refl eq_refl Init Save Logic.I).
Qed.
Import QaJ QG QwC Qke QfT Qav QcK QaW QY Qad Qae.
Definition YfkQ(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")|_=>false end.
Example recovery_caller_sources:forallb(YaG YfkQ writer_family)(functions guestAst)=true/\ forallb(YaG YfkQ YjP)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfkR {F}(start head u:state 64 F)q args key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN head ->lreach YgN head q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before ls z,lreach YgN head YmD before/\ QJ.entry_call before(strlit "recover_authority")[Ytm]Yk6 ls One/\ evaluate(Yk6,set_locals ls(dec_clock before))=(Some(panSem.Return(ValWord key)),z) /\ clock u<=clock z/\Yn before key/\sourceBase<=w2n key/\aligned 3 key/\ Yn z(Yac key(n2w 24)) /\w2n key+24<=w2n(Yac key(n2w 24))<=w2n Yy/\ (forall a,YcJ key 20 a ->YA key 24 a) /\YaK(w2n key+24)(globals u).
Proof.
intros M Base Global Site Here Key.
destruct(YfkH head u q args key Site Here Key)as(before&chosen&Visit&Zero&E&Selected&Nz&Suffix).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Visit)))as Mb.
destruct(YfkP before chosen key Mb Zero E Selected Nz)as(ls&z&Path&En&Recover&Floor).
assert(Caller:lreach YgN head YmD before).
{ refine(Yqu _ _ _ _ _ _ _ Path);rewrite(proj1(proj2(proj2(proj2(proj2 selection_shapes)))))in Visit.
exact(lrs _ _ _ _ _ _ Visit(l_seql _ _ _)). }
pose proof(reached_trans _ _ _ _ _ _ Global(Yaa _ _ _ _ Caller))as At.
assert(HereRec:YN YmD(strlit "recover_authority")[Ytm])by(split;reflexivity).
pose proof(YbI _ _ _ _ _ _ _ _ _ At HereRec En)as GlobalRec.
destruct(YCA YfkQ(proj1 recovery_caller_sources)(proj2 recovery_caller_sources)eq_refl eq_refl eq_refl start before YmD M Base eq_refl At)as(hp&H&Low&Cap&Al).
assert(NZ:ValWord key<>ValWord(n2w 0))by(intro Bad;injection Bad as Eq;contradiction).
destruct(YfVn(set_locals ls(dec_clock before))z hp _ Mb H Al Cap Recover NZ)as(Val&Top&Size).
injection Val as<-.
destruct(YfVi start _ z _ M Base GlobalRec Recover NZ)as(gate&k&_&Val&_&_&_&_&_&Cover).
injection Val as<-.
assert(After:YaK(w2n key+24)(globals chosen))by(apply Floor;exists(Yac key(n2w 24));auto).
assert(Mc:mapped chosen)by(exact(YI _ _ _ _ E Mb)).
assert(HereSet:YfkB q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
assert(AtSetter:YaK(w2n key+24)(globals u)).
{ refine(YnV Yi2 chosen(w2n key+24) (proj1 Mc)_ YfkB(proj2(proj2 selection_floors))eq_refl eq_refl After q u(Yaa _ _ _ _ Suffix)HereSet).
intros p y xs VisitReset Reset;pose proof(YaS _ _(proj1 permanent_sponge_checks)Yi2 chosen p y(proj1 Mc)eq_refl VisitReset)as Off.
destruct p;cbn[YN]in Reset;try contradiction;destruct Reset as[->_];discriminate Off. }
exists before,ls,z;split;[exact Caller|split;[exact En|split;[exact Recover|split;[|exact(conj H(conj Low(conj Al(conj Top(conj Size(conj Cover AtSetter))))))] ]]].
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Suffix))as T.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)HereRec En)as R.
pose proof(YaP _ _ _ _ R)as Time;rewrite E,Recover in Time;cbn[snd]in Time;lia.
Qed.
Theorem YfkS {F}(head before:state 64 F)initial key:mapped head ->Yn head initial ->w2n initial<=w2n Yy ->lreach YgN head YmD before ->Yn before key ->w2n initial<=w2n key.
Proof.
intros M H Cap Path Ptr.
assert(Floor:Yj9(Ylb(w2n initial))head)by(exists initial;exact(conj H(conj(N.le_refl _)Cap))).
assert(Seen:Yj9(Ylb(w2n initial))before).
{ refine(YnV YgN head(w2n initial) (proj1 M)_ YfkQ(proj1 recovery_caller_sources)eq_refl eq_refl Floor YmD before(Yaa _ _ _ _ Path)eq_refl).
intros p y xs Visit Reset;pose proof(YaS _ _(proj1 permanent_sponge_checks)YgN head p y(proj1 M)eq_refl Visit)as Off.
destruct p;cbn[YN]in Reset;try contradiction;destruct Reset as[->_];discriminate Off. }
destruct Seen as(h&P&Bound&_);unfold Yn in Ptr;rewrite Ptr in P;injection P as<-;exact Bound.
Qed.
End Q7a.
Module QbJg.
Import Qat.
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
Import Qlf QOa Qau QdC Qa7 Qae.
Open Scope N_scope.
Import QT QU QJ QQ QG Qac.
Import QGV.
Import QbJK QbJL QUs QbJM QbJf Q7a QbIn QbJC SiteTracker Qam4 Qch Qo0 Qex Qaq QY Qdu Qyi QaU.
Definition YfkT(p:prog 64):=match p with While _ _=>true|_=>false end.
Example direct_loop_checks:inside_mark YfkT YfkB Yj5=true/\ List.filter YfkT(subs Yj5)=[YgN].
Proof. vm_compute;split;reflexivity. Qed.
Import Qcv Qcy.
Theorem YfkU {F}(start gate:state 64 F)site xs written second:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yj5 gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YN site(strlit "htab_set")xs ->forall u body ls rt out t,lreach Yj5 gate site u ->YiQ u written second ->QJ.entry_call u(strlit "htab_set")xs body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(out,t) ->Yah out -> (forall tab key,Ya(set_locals ls(dec_clock u))(strlit "t")tab ->Ya u(strlit "authority")key ->YxV u tab<=w2n key) ->YiQ t written second/\forall peer,(peer=written \/peer=second) -> ~Ya(set_locals ls(dec_clock u))(strlit "t")peer ->YxV t peer=YxV u peer.
Proof.
intros M Base Root Order W S Here u body ls rt out t Lex Pair Enter Run Good Bounds.
assert(Mark:YfkB site=true)by(destruct site;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y3D YfkT YfkB Yj5 gate u site(proj1 direct_loop_checks)Lex Mark)as(loop&head&On&Prior&Path).
assert(In:List.In loop(List.filter YfkT(subs Yj5)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact On]).
rewrite(proj2 direct_loop_checks)in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Prior))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
destruct pair_local_scope as(_&Wk&Sk).
assert(Wh:Ya head(strlit "written")written)by(unfold Ya;rewrite(Yjk _ _ _ _ _ Wk Prior);exact W).
assert(Sh:Ya head(strlit "set_for")second)by(unfold Ya;rewrite(Yjk _ _ _ _ _ Sk Prior);exact S).
destruct(Yfj3 head u site xs body ls rt written second Mh Wh Sh Path Here Enter)as(-> &tab&key&Choice&Auth&Tab&Key&V).
set(e:=set_locals ls(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ Path))as Mu.
destruct(YcNl e t out(proj1 Mu)Run Good)as(rv& ->).
destruct(YfkR start head u site xs key M Base Global Path Here Auth)as(before&rl&z&_&_&_&_&_&Low&_&_&_&Query&ceil&Ptr&High&_).
pose proof(Bounds tab key Tab Auth)as End.
pose proof(Yu7 u written second ceil Pair Ptr)as Below.
destruct Pair as(hp&a&d&H&A&Cap&Group).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
set(X:=YtC Ym7 written).
assert(Gr:Yd1 e hp X[auth_row written a;auth_row second d]).
{ apply(YxZ u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
pose proof(proj1(proj1(proj1 Gr _(or_introl eq_refl))))as WrittenBase.
change(sourceBase<=w2n written)in WrittenBase.
assert(Fits:forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);change(w2n Ym7)with 88;change sourceBase with 2701131776 in WrittenBase;lia. }
assert(KeyLow:88<=w2n key)by(change sourceBase with 2701131776 in Low;lia).
assert(Ne:written<>second)by(intros Eq;rewrite Eq in Order;lia).
assert(Stable:forall r top,YaC u hp r ->YaC t top r ->YxV t(Yq r)=YxV u(Yq r)).
{ intros r top Old New;unfold YxV;rewrite(Yrl _ _ _(YaQ _ _ _ Old)), (Yrl _ _ _(YaQ _ _ _ New));reflexivity. }
destruct Choice as[->| ->].
- pose proof(Yfj6 e hp(auth_row written a)key(proj1(proj1 Gr _(or_introl eq_refl)))End)as Apart.
destruct(Yfiz e t hp X(auth_row written a)(auth_row second d)key(n2w 1)rv Gr Ne Fits KeyLow High eq_refl Apart Query H A Cap Mu Tab Key V Run)as(top&a' &Top&Al&Size&New&_).
split;[exists top,a',d;exact(conj Top(conj Al(conj(proj2 Size)New)))|].
intros peer[->| ->]Other;[contradiction|].
exact(Stable _ top(proj1(proj1 Group _(or_intror(or_introl eq_refl)))) (proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- pose proof(Yfj6 e hp(auth_row second d)key(proj1(proj1 Gr _(or_intror(or_introl eq_refl))))End)as Apart.
destruct(Yfiz e t hp X(auth_row second d)(auth_row written a)key(n2w 1)rv(Yfj0 e hp X _ _ Gr)ltac:(change(second<>written);congruence)Fits KeyLow High eq_refl Apart Query H A Cap Mu Tab Key V Run)as(top&d' &Top&Al&Size&New&_).
split;[exists top,a,d';exact(conj Top(conj Al(conj(proj2 Size)(Yfj0 t top X _ _ New))))|].
intros peer[->| ->]Other;[|contradiction].
exact(Stable _ top(proj1(proj1 Group _(or_introl eq_refl))) (proj1(proj1 New _(or_intror(or_introl eq_refl))))).
Qed.
End QbJg.
Module QbJh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGV QdC Qau QbM Qa7 Qlf Qad Qae QOa QQ QJ QiQ Qoo Q6q QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ.
Import lemmas.
Import Qb7S QaQ QbA QaT Qa0 Qoo Qch.
Definition YfkV {F}(s:state 64 F)written second a d:=exists bs tx msg fence first owns buf,YZ s bs tx msg fence first owns/\ FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) /\w2n buf+52<=w2n tx/\w2n buf+52<=w2n written/\ owns buf 52/\forall peer,List.In peer[auth_row written a;auth_row second d] ->forall c k,YV peer c k ->exists base n,owns base n/\w2n base<=w2n c/\w2n c+k<=w2n base+n.
Theorem YfkW {F}(s t:state 64 F)hp written second a d rv:let pair:=[auth_row written a;auth_row second d]in mapped s ->w2n written<=w2n second ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yd1 s hp(YtC Ym7 written)pair ->YfkV s written second a d ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\Yd1 t top(YtC Ym7 written)pair.
Proof.
intros pair M Order H A Cap Group(bs&tx&msg&fence&first&owns&buf&Tables&Sk&Gap&Old&Buf&Cover)Run.
destruct Tables as(h&os&fs&ws&Hp&_&_&_&Room&_&_&_&_&Ts&_&Tx&_&Rows&_).
unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec Tx I)as(pre&target&post&Where& (Slot&_)).
assert(T:List.In target((os++fs)++ws)).
{ apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left. }
destruct(proj1 Rows target T)as(Ready&Away).
destruct(YexU s t hp tx buf target rv M H A Cap Sk Gap ltac:(pose proof(w2n_lt fence);lia)Ts Slot Ready(fun c k Seg=>Away buf 52 c k Buf Seg)Run)as((top&Top&Al&Size) &_&Keep).
exists top;split;[exact Top|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YxZ s t hp top _ pair Group(proj1 Size)D B).
intros row c k cell In Seg Inside;pose proof(proj1(proj1 Group row In))as R.
pose proof(proj1(Ydn s hp row c k R Seg))as Low.
destruct R as(Base&Width&Wide&Contents).
destruct(YhH s hp _ _ _ _ Contents Base Wide c k Seg)as(L&Len&Hi).
destruct(Cover row In c k Seg)as(base&n&O&Lo&End).
apply(Keep c k cell L Len Hi);[right;destruct In as[<-|[<-|[]]];cbn[auth_row Yq]in Low;lia| |exact Inside].
intros x m Part;destruct(Away base n x m O Part);[left|right];lia.
Qed.
Theorem YfkX {F}(s t:state 64 F)hp written second a d rv:let pair:=[auth_row written a;auth_row second d]in mapped s ->w2n written<=w2n second ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yd1 s hp(YtC Ym7 written)pair ->YfkV s written second a d ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->YiQ t written second.
Proof.
intros pair M Order H A Cap Gr Catalog Run.
destruct(YfkW s t hp written second a d rv M Order H A Cap Gr Catalog Run)as(top&Pt&Al&Size&New);exists top,a,d;auto.
Qed.
Import QfU SiteTracker Qac.
Definition YfkY {F} root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->forall hp a d,Yn u hp ->Yd1 u hp(YtC Ym7 written) [auth_row written a;auth_row second d] ->YfkV(set_locals ls(dec_clock u))written second a d.
Theorem YfkZ {F} root(gate:state 64 F)site xs written second:mapped gate ->w2n written<=w2n second ->YfkY root gate site xs written second ->YhQ root gate(fun t=>YiQ t written second)site(strlit "get_code")xs.
Proof.
intros M Order Catalog u b ls rt out t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
change(b=Yh guestFn_get_code)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mu)in L;exfalso.
exact(Yin(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L e t err(proj1 Mu)Run). }
destruct Ret as(v& ->);destruct Pair as(hp&a&d&H&A&Cap&Gr).
specialize(Catalog u _ ls rt Path Enter hp a d H Gr).
apply(YfkX e t hp written second a d v Mu Order H A Cap);[|exact Catalog|exact Run].
apply(YxZ u e hp hp _ _ Gr ltac:(lia)eq_refl eq_refl);reflexivity.
Qed.
End QbJh.
Module QbJi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QGV QPD QdC Qau Qa7 Qlf QaD Qad Qae QOa QZ QQ QJ QiQ QaU Qoo Q6q Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrW Qjc QaL Qaj Qab Qp6 QN QJ Qoq.
Theorem Yfka {F}(s t:state 64 F)child warm hp written second a b out:let pair:= [auth_row written a;auth_row second b]in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq warm) ->Ybj s hp warm ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yd1 s hp(YtC Ym7 written)pair -> (forall row,List.In row pair ->Yau(YV row)warm) ->evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yah out ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\ Yd1 t top(YtC Ym7 written)pair.
Proof.
intros pair M Ev Slot Ready H Al Lim Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCx(strlit "EvmErr")err _ _ Run)as(label&e&u&At& -> &_).
pose proof(Yayw Y8o Ypr dispatch_nonfee_closed _ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(YaS _ _ dispatch_nonfee_closed _ _ _ _(proj1 M)Ch At)as Bad;discriminate Bad. }
destruct Ret as(v& ->).
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t v Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(body&ls&rt&rv&z&En&Body&Eu).
destruct(Yds s(strlit "htab_set")_ body ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Yds s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Yds s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
assert(Etr:tab=Yq warm).
{ pose proof(Yebt s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Ready2:Ybj e2 hp warm).
{ destruct Ready as(Base&Width&Wide&Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 s e2 hp hp _ _ _(table_lanes warm)_ Contents ltac:(lia)Width eq_refl eq_refl eq_refl);reflexivity. }
destruct(YHv(w2n hp)e2 z _ Me2(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Body Logic.I)as(top&Pt&Size).
destruct(Y0r e2 z _ Me2(ex_intro _ hp(conj H Al))Body Logic.I)as(h&P&At);rewrite Pt in P;injection P as<-.
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists top;split;[unfold Yn;rewrite Gt;exact Pt|split;[exact At|split;[exact(proj2 Size)|]]].
apply(YxZ s t hp top _ pair Group(proj1 Size)Dmt Bmt).
intros row base n cell In Seg Inside;destruct(proj1(proj1 Group row In))as(Base&Width&Wide&Contents).
destruct(YhH s hp _ _ _ _ Contents Base Wide base n Seg)as(L&Len&Hi).
assert(Apart:Yau(fun c k=>c=base/\k=n)warm)by(intros c k x m(-> & ->)Part;exact(Peers row In _ _ _ _ Seg Part)).
rewrite Mt;exact(Yk7 e2 z hp warm kw vw rv Ready2 H Lim Me2 Ht Hk Hv Body base n cell L Len Hi(proj1(YfH _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.
Theorem warm_peer_frame {F}(s t:state 64 F)child warm hp written second a b out:let pair:= [auth_row written a;auth_row second b]in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq warm) ->Ybj s hp warm ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yd1 s hp(YtC Ym7 written)pair -> (forall row,List.In row pair ->Yau(YV row)warm) ->evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yah out ->YiQ t written second.
Proof.
intros pair M Active Slot Ready H A Cap Gr Peers Run Good.
destruct(Yfka s t child warm hp written second a b out M Active Slot Ready H A Cap Gr Peers Run Good)as(top&Pt&Al&Max&Preserved).
exists top,a,b;exact(conj Pt(conj Al(conj Max Preserved))).
Qed.
End QbJi.
Module QbJj.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaN SiteTracker QeN QJ.
Open Scope N_scope.
Import QaV.
Import QcB QI1.
Lemma Yfkb {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->Yjr mark p=true.
Proof.
intros Edge Seen;destruct Edge;cbn[Yjr];try exact Seen;try solve[apply Bool.orb_true_iff;auto].
destruct(negb _)in Seen;apply Bool.orb_true_iff;auto.
Qed.
Theorem lexical_parent {F} mark parent root(s:state 64 F)q u:mark root=false ->forallb parent(collect_sites(Yjr mark)root)=true ->lreach root s q u ->mark q=true ->exists p v,lreach root s p v/\lchild p v q u/\parent p=true.
Proof.
intros Off Parents Visit On;inversion Visit as[|p v q0 u0 Before Edge];subst;[congruence|].
exists p,v;split;[exact Before|split;[exact Edge|]].
rewrite forallb_forall in Parents.
apply Parents;apply(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ _ Before).
exact(Yfkb _ _ _ _ _ Edge On).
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
Import SourceSemantics Parameters.
Import QeN QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcB QaP QbX Qc4 Qgv QaN Qab QWS QI1.
Import QbJj QaV.
Definition address_key(create:bool):=if create then strlit "ct" else strlit "sender".
Definition Yfkc(create:bool):=if create then strlit "compute_contract_address" else strlit "recover_sender_with_chain_id".
Definition address_mark create(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Yfkc create)|_=>false end.
Local Lemma Yfkd {F} mark root(s:state 64 F)q u parent:mark root=false ->collect_sites(Yjr mark)root=[parent] ->lreach root s q u ->mark q=true ->exists v,lreach root s parent v/\lchild parent v q u.
Proof.
intros Off Only At Seen.
destruct(lexical_parent mark(fun p=>true)root s q u Off ltac:(rewrite Only;reflexivity)At Seen)as(p&v&Before&E&_).
pose proof(ProofBatch0073.QI1.selected_lexical_site _ _ _ _ _ Before(Yfkb _ _ _ _ _ E Seen))as Member.
rewrite Only in Member;destruct Member as[<-|[]];eauto.
Qed.
End QbJk.
Module QbJl.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqW QeN SiteTracker QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaN QpX.
Import Qlf QT Qab.
Import SourceSemantics Parameters.
Definition Yfke(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Definition Yfkf(p:prog 64):=match p with Seq a _=>Yfke a|_=>false end.
Definition warm_test(p:prog 64):=match p with If _ a _=>Yfkf a|_=>false end.
Import QcK.
End QbJl.
Module QbJm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QGV QPD QdC Qau Qa7 Qlf QU Qad Qae QOa QZ QQ QJ QcI QaU Qoo Q6q Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Yfkg {F}(s t:state 64 F)child warm hp key written second a b out:let pair:= [auth_row written a;auth_row second b]in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq warm) ->Ya s(strlit "addr")key ->YaR s hp warm ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yav warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->Yau(fun c k=>c=key/\k=24)warm ->Yd1 s hp(YtC Ym7 written)pair -> (forall row,List.In row pair ->Yau(YV row)warm) ->evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yah out ->exists stop moved,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq moved=Yq warm/\YaR t stop moved/\ Yd1 t stop(YtC Ym7 written)pair/\ (forall row,List.In row pair ->Yau(YV row)moved).
Proof.
intros pair M Ev Slot K Tr H Al Lim Width Ak End Apart Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCx(strlit "EvmErr")err _ _ Run)as(label&e&u&At& -> &_).
pose proof(Yayw Y8o Ypr dispatch_nonfee_closed _ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(YaS _ _ dispatch_nonfee_closed _ _ _ _(proj1 M)Ch At)as Bad;discriminate Bad. }
destruct Ret as(v& ->).
destruct(Yebu s t child warm hp key v M Ev Slot K Tr H Al Lim Width Ak End Apart Run)as(stop&moved&Top&Al' &Span&Addr&_&_&Row&Move&Keep&Dom&Byte).
assert(Bounds:forall r,List.In r pair ->forall base n,YV r base n ->88<=w2n base/\24<=n/\w2n base+n<=w2n hp).
{ intros r In;destruct(proj1(proj1 Group r In))as(Base&_&Wide&Contents).
exact(YhH s hp _ _ _ _ Contents Base Wide). }
exists stop,moved;split;[exact Top|split;[exact Al'|split;[exact Span|split;[exact Addr|split;[exact Row|split]]]]].
- apply(YxZ s t hp stop _ pair Group(proj1 Span)Dom Byte).
intros r base n cell In Seg Inside;destruct(Bounds r In _ _ Seg)as(L&Size&Hi).
apply(Keep _ _ _ L Size Hi);[intros c k x m(-> & ->)Part;exact(Peers r In _ _ _ _ Seg Part)|exact Inside].
- intros r In;apply Move;[exact(Peers r In)|intros c k Seg;exact(proj2(proj2(Bounds r In c k Seg)))].
Qed.
End QbJm.
Module QbJn.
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
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qke.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import QbN.
Import panLang.
Import Qacb Qhl Qab Qc7.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>Yd7T a|_=>false end.
Definition Yfkh(f:funname):=bool_decide(f=strlit "warm_address").
Definition Yfki(p:prog 64):=match p with DecCall _ _ f _ _=>Yfkh f|_=>false end.
Local Abbreviation warm_body:=(Yh guestFn_warm_address).
Example warm_entry_origins:YqB Yd7T warm_body/\YAK warm_body_mark Ymm Yfkh/\ forallb(YaG Yfki(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbJn.
Module QbJo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe QOa Qae Qad Qnr QG QY Qaf QJ Qaq SiteTracker QeN QU QE7 Q7X QQ QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QGV QbIn Qlf Qau Qa7.
Import QbJB Qdu Qab QFK QpX QPD QZ QbJn QbN QcB QaV Qhl Qam Qoq QbIg Qnr Qp6 QaL QcK.
Definition Yfkj {F}(en:state 64 F):=forall site u xs b ls rt,reached Ycy en site u ->YN site(strlit "warm_address")xs ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->let e:=set_locals ls(dec_clock u)in exists hp child warm,Yn e hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yj e child 168=Word(Yq warm) /\ Ybj e hp warm/\ (forall gate written second a d,lreach Ycy en Yj5 gate ->lreach Yj5 gate site u ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yd1 u hp(YtC Ym7 written)[auth_row written a;auth_row second d] ->forall row,List.In row[auth_row written a;auth_row second d] ->Yau(YV row)warm).
  Definition Yfkk(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_) |DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ev")&&bool_decide(off=n2w 168) |_=>false end.
Example warm_setter_parent:YqB Yfkk(Yh guestFn_warm_address).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfkl {F}(start en st:state 64 F)site key value b ls rt:mapped start ->reached QG.entry_call start Ycy en ->Yfkj en ->reached Ycy en site st ->YN site(strlit "htab_set")[Ybb(strlit "ev")168;key;value] ->QJ.entry_call st(strlit "htab_set")[Ybb(strlit "ev")168;key;value]b ls rt ->exists hp row,YIb(set_locals ls(dec_clock st))hp row.
Proof.
intros M Root Rows At Here Enter;pose proof(YJ _ _(proj1 M)_ _ Root)as Ce.
assert(Mark:Yfkk site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct warm_setter_parent as((D&P) &Only&_).
destruct(Ygd _ _ _ D P Ycy en st site Ce eq_refl eq_refl At Mark)as(q&s&R&Edge& [Match|(f&args&loc&sh&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _(proj1 M) (reached_trans _ _ _ _ _ _ Root R)Match)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(child_run(Seq(panLang.Call(Some(None,None))(strlit "htab_set")(YnY warm_addresses))(panLang.Return(Const(n2w 0))))s site st)in Edge.
inversion Edge;subst;try discriminate Mark.
destruct warm_entry_origins as(_& (Db&Pb) &_).
destruct(Ygd _ _ _ Db Pb Ycy en st(Yh guestFn_warm_address)Ce eq_refl eq_refl R eq_refl)as(caller&u&Visit&_& [Bad|(f&args&loc&sh&Name&Call&In&Est)]);[discriminate Bad|].
unfold Yfkh in Name;apply bool_decide_spec in Name;subst f.
destruct(Rows _ _ _ _ _ _ Visit Call In)as(hp&child&row&H&Max&Ev&Slot&Ready&_).
subst st;set(x:=set_locals loc(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root R))as Mx.
destruct(Yds x _ _ b ls rt _ _ _ 0%nat(strlit "t")(Ybb(strlit "ev")168)(proj1 Mx)Enter Yfgx eq_refl eq_refl)as(tab&_&Rd&T).
pose proof(Yebt x _ child 168 tab Ev Rd)as WordAt;rewrite Slot in WordAt;injection WordAt as<-.
exists hp,row;split;[exact Mx|split;[exact T|split;[exact H|split;[exact Max|]]]].
destruct Ready as(Base&Width&Wide&Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 x(set_locals ls(dec_clock x))hp hp _ _ _(table_lanes row)_ Contents ltac:(lia)Width eq_refl eq_refl eq_refl);reflexivity.
Qed.
Import QaT.
End QbJo.
Module QbJp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq Qad Qco QG SiteTracker Qae Qex Qch QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QEQ QiQ QeN QEg Qkz Qao QHq Qex Qax Qdl QcT QeZ Qc4 QaS Qam4 Qav Q7q.
Inductive recovery_buffer:=signing_buffer|hash_buffer|point_buffer|address_buffer.
Definition Yfkm which:=strlit(match which with signing_buffer=>"buf"|hash_buffer=>"h"|point_buffer=>"pt"|address_buffer=>"addr" end).
Definition Yfkn which:N:=match which with signing_buffer=>128|hash_buffer=>32|point_buffer=>64|address_buffer=>24 end.
Definition Yfko(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Definition Yfkp which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=Yfkm which)&&bool_decide(f=strlit "alloc")|_=>false end.
Definition Yfkq which(p:prog 64):=match p with|StoreByte _ _=>match which with signing_buffer=>true|_=>false end|Call _ f _|DecCall _ _ f _ _=>match which with|signing_buffer=>existsb(fun n=>bool_decide(f=strlit n))["rlp_put_u256";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header"] |hash_buffer=>bool_decide(f=strlit "keccak256") |point_buffer=>bool_decide(f=strlit "secp256k1_recover") |address_buffer=>bool_decide(f=strlit "memcpy")end|_=>false end.
Definition buffer_tail which:=match List.find(Yfkp which)(subs Yk6)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yfkr which:=DecCall(Yfkm which)One(strlit "alloc")[panLang.Const(n2w(Yfkn which))](buffer_tail which).
Example buffer_checks which:inside_mark(Yfkp which)(Yfkq which)Yk6=true/\ filter(Yfkp which)(subs Yk6)=[Yfkr which] /\ keeps_local(Yfkm which)(buffer_tail which)&&nobind(Yfkm which)(buffer_tail which)=true/\ Yfkq which(Yfkr which)=false.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Example alloc_floor_checks:YDZ Yk6=true/\ forallb(YaG Yfko Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfks {F} which(en u:state 64 F)q low:code en=Yi ->YaK low(globals en) ->lreach Yk6 en q u ->Yfkq which q=true ->exists buf,Ya u(Yfkm which)buf/\ low<=w2n buf/\ w2n buf+Yfkn which<=w2n Yy.
Proof.
intros C Floor Lex Use;destruct(buffer_checks which)as(Inside&Sites&Safe&Off).
destruct(Y3D _ _ _ _ _ _ Inside Lex Use)as(bind&pre&Mark&Visit&Tail).
assert(I:In bind(filter(Yfkp which)(subs Yk6)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[->_]|(b&ls&rt&val&z&Entry&Run&_&_&Rest)];[change(Yfkq which(Yfkr which)=true)in Use;congruence|].
destruct(YpF Yfko Yk6 en pre _ low(proj2 alloc_floor_checks)C(proj1 alloc_floor_checks)Floor(Yaa _ _ _ _ Visit)eq_refl)as(hp&H&Low&Cap).
pose proof(Yda _ _ _ _ C Visit)as Cp.
destruct(Yor pre _ _ b ls rt _ _ _[ValWord(n2w(Yfkn which))]Cp Yex Entry eq_refl)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdU st z(n2w(Yfkn which))val Cp eq_refl Run)as(base&V&Room&Limit& -> &_)end.
change(Yn pre base)in V;unfold Yn in V;rewrite H in V;injection V as<-.
exists hp;split;[unfold Ya;rewrite(Yjk _ _ _ _ _ Safe Rest);apply YoO|].
specialize(Room Cap);assert(Fit:Yfkn which<dimword 64)by(destruct which;vm_compute;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Import Q6s Qp6 Qco.
Theorem Yfkt {F}(en u:state 64 F)q xs b ls rt cell:code en=Yi ->YaK(w2n cell+8)(globals en) ->lreach Yk6 en q u ->YN q(strlit "memcpy")xs ->QJ.entry_call u(strlit "memcpy")xs b ls rt ->Yfs b(set_locals ls(dec_clock u))cell.
Proof.
intros C Floor Lex Here Entry.
assert(Use:Yfkq address_buffer q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Yfks address_buffer en u q _ C Floor Lex Use)as(dst&D&Low&Cap).
pose proof(Yf0 _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "addr");Op asm.Add[Var Local(strlit "h");Const(n2w 12)];Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yda _ _ _ _ C Lex)as Cu.
destruct(Yds u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry Fn eq_refl eq_refl)as(w& -> &Ew&W).
destruct(Yds u _ _ _ _ _ _ _ _ 2%nat _ _ Cu Entry Fn eq_refl eq_refl)as(n&_&Ev&Nw).
change(Ya u(strlit "addr")w)in Ew;change(Ya u(strlit "addr")dst)in D.
unfold Ya in D,Ew;rewrite D in Ew;injection Ew as<-.
change(Some(ValWord(n2w 20))=Some(ValWord n))in Ev;injection Ev as<-.
apply(YdMP _ dst 20 cell W Nw);[vm_compute;reflexivity| |now left].
change(w2n dst+24<=w2n Yy)in Cap;pose proof(w2n_lt Yy);lia.
Qed.
End QbJp.
Module QbJq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf Qaq QY Qad QQ QG SiteTracker Qex QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq QbEd Qex Qc4 QaS Qav Qbo Q7q Qlq QtB QG Qan QlJ Qcm QoF Qfm.
Definition Yfku(p:prog 64):=match p with|Call _ f _=>bool_decide(f=strlit "keccak256") |DecCall k _ f _ _=>bool_decide(f=strlit "keccak256")||(bool_decide(k=strlit "written")&&bool_decide(f=strlit "htab_new")) |_=>false end.
Lemma Yfkv:forallb(YaG Yfku YKB)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfkw:forallb(YaG Yfku Qke.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfkx {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site Yfku YKB a=true ->Yfku p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaS _ _ Yfkv _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Yfky {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Yfku p=true ->reached QG.entry_call s p u ->YaK(w2n YG)(globals u) /\Yb5 u Yc2 Yc1 YG.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yfkx Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yfkx Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yfkx YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwq entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
split;[|exact(Y9K entry a b c M Base Mem Sha Sponge p u T3)].
refine(YnV YE8 c(w2n YG)Cc _ Yfku Yfkw Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaS _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Import QbJp Qp6 QCG Qf7 QeT QaP QaU QlN QaEl.
Definition Yfkz(xs:list(exp 64)):=match nth_error xs 2 with|Some(Var Local k)=>bool_decide(k=strlit "h")|_=>false end.
Example recovery_hash_output_check:forallb Yfkz(allcalls(strlit "keccak256")Yk6)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfl0 {F}(start en u t:state 64 F)q xs b ls rt out cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yk6 en ->YaK(w2n cell+8)(globals en) ->w2n YG<=w2n cell ->lreach Yk6 en q u ->YN q(strlit "keccak256")xs ->QJ.entry_call u(strlit "keccak256")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros M Base Root Floor Above Lex Here Entry Run Flow.
pose proof(YJ _ _(proj1 M)_ _ Root)as Ce.
pose proof(Yda _ _ _ _ Ce Lex)as C.
assert(Use:Yfkq hash_buffer q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
assert(Mark:Yfku q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Yfks hash_buffer en u q _ Ce Floor Lex Use)as(dst&D&Low&Cap).
destruct(proj2(Yfky start u q M Base Mark(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ Lex))))as(St&Pad&Al&Ap&Sr&Pr).
pose proof(proj1(forallb_forall _ _)recovery_hash_output_check xs(Yf0 _ _ _ _ _ _ Lex Here))as Arg.
assert(Third:nth_error xs 2=Some(Var Local(strlit "h"))).
{ clear -Arg;unfold Yfkz in Arg;destruct(nth_error xs 2)as[e|];try discriminate Arg;destruct e;try discriminate Arg.
lazymatch goal with|- Some(Var ?sc _)=_=>destruct sc end;try discriminate Arg;apply bool_decide_spec in Arg;congruence. }
pose proof Entry as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite C in Look;exfalso.
exact(YnQ 6 _ QaEl.hash_avoids_evm_error _ _ _ _ Look(set_locals ls(dec_clock u))t err C Run). }
destruct(Yds u _ _ _ _ _ _ _ _ 2%nat _ _ C Entry k_decls eq_refl Third)as(w& -> &Ew&W).
change(Ya u(strlit "h")w)in Ew;change(Ya u(strlit "h")dst)in D.
unfold Ya in D,Ew;rewrite D in Ew;injection Ew as<-.
destruct(QbEd.entry3 u _ _ _ _ _ _ _ _ _ _ C k_decls Av Entry)as(ptr&nw&hash&_&_&Loc).
set(e:=set_locals ls(dec_clock u))in*.
assert(Nw:Ya e(strlit "n")(n2w(w2n nw)))by(unfold e;rewrite n2w_w2n,Loc;reflexivity).
change(w2n dst+32<=w2n Yy)in Cap.
refine(Ybmo e t Yc2 Yc1 dst(w2n nw)rv C St Pad W Nw(w2n_lt _)Al Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yy);lia)Run(Yi6 cell(memory u cell))_ eq_refl).
unfold YyR,Yiy,Yn5;repeat split;intros x Cell Over;change(x=cell)in Cell;subst x;lia.
Qed.
End QbJq.
Module QbJr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qav Qpx QaV QT QU QG QJ Qj6 QuT QAw Qgp QQ Qac Qaq Qyv QbCA QE6 SiteTracker Qao.
Open Scope N_scope.
Definition Yfl1:=Yh guestFn_u256_mulmod.
Definition division_boundary(f:funname):=bool_decide(f=strlit "divmnu").
Definition Yfl2:=map strlit["u256_to_digits";"u256_mul_full";"u256_mod";"udivmod";"u256_divmod";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"mul64x64";"nlz32";"trap_with";"u256_lt";"u256_limb";"u256_is_zero";"u256_sub"].
Definition Yfl3 f:=existsb(fun k=>bool_decide(k=f))Yfl2.
Definition Yfl4:=fcheck division_boundary wreq1 spT Yfl3 statT.
Definition Yfl5 f:=division_boundary f||Yfl3 f.
Definition Yfl6(p:prog 64):=match p with|Store de _=>match YjY de with Some _=>true|_=>false end|StoreByte _ _=>true|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc") |_=>false end.
Example product_checked:chk division_boundary wreq1 spT Yfl3 statT[] [] []Yfl1=true/\ forallb Yfl4 Yfl2=true/\ root_keeps Yfl1=true/\ excludes_site Yfl6 Yfl5 Yfl1=true/\ forallb(YaG Yfl6 Yfl5)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example product_division_route:route_root_ok Yfl1 YdxV YdxW QE6.scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfl7 {F}(start en s:state 64 F)p xs:mapped start ->reached QG.entry_call start Yfl1 en ->okG scratchStart statT en ->reached Yfl1 en p s ->YN p(strlit "divmnu")xs ->p=YZm/\xs=division_args/\exists mm n,Ya s(strlit "mm")mm/\Ya s(strlit "n")n/\1<=w2n n<=8/\w2n n<=w2n mm/\w2n mm<=16.
Proof.
intros M Origin Rooms At Here.
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(proj1 Me)as C.
assert(Sel:YdxW p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YdxW];apply bool_decide_spec;reflexivity).
pose proof(Yc3 YdxW _ _ _ _ C At Sel)as I.
assert(G:YeI YdxW Yfl1=[YZm])by(exact(proj1 dv_sites_eq)).
rewrite G in I;destruct I as[<-|[]];split;[reflexivity|split;[destruct Here as[_<-];reflexivity|]].
destruct(recover_route_at _ _ _ _ _ _ _(proj1 div_route_ok)product_division_route C At)as(scan&R&Route).
destruct(YfH9 true en scan C R)as(buf&k&_&K&K16).
pose proof(YfHB true start en scan(proj1 M)Origin R)as Nz.
refine(Ydxb Yfl1 en scan s k C(path_mapped _ _ _ _ Me R)R _ K K16 Nz Route).
intros ws W;pose proof(okG_reached scratchStart Yfl1 en C ltac:(vm_compute;reflexivity)Rooms _ _ R(strlit "u256_ws")640 ws(or_introl eq_refl)W);change scratchStart with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbJr.
Module QbJs.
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
Import QMe Qch QE6 Qyv QU QN QT QJ Qj6 QuT QDt Qpx QxJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yfl8 {F}(s u:state 64 F)bd ls rt de dv dst v mm n:code s=Yi ->okG scratchStart statT s ->Ya s(strlit "mm")mm ->Ya s(strlit "n")n ->1<=w2n n<=8 ->w2n n<=w2n mm ->w2n mm<=16 -> (forall x span a,In(x,span)[(local_arg "q",128);(local_arg "r",64)] ->eval s x=Some(ValWord a) ->w2n a+span<=scratchStart) ->QJ.entry_call s(strlit "divmnu")division_args bd ls rt ->reached bd(set_locals ls(dec_clock s))(Store de dv)u ->YjY de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->w2n dst+8*LENGTH(flatten v)<=scratchStart.
Proof.
intros Cs G Hmm Hn N18 Nm M16 Rooms En Rs K D V.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct En as(vs&Args&L&Cl).
unfold division_args in Args;cbn[List.map QE6.local_arg extra.OPT_MMAP eval]in Args.
unfold Ya in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r"))as[vr|]eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u"))as[vu|]eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v"))as[vv|]eqn:Vv;[|discriminate Args].
injection Args as<-.
assert(Dd:FLOOKUP Yi(strlit "divmnu")=Some(Yazg,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite Cs in L;destruct(Ycr7 _ _ _ _ Dd _ _ _ _ L)as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st)in*end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY|++ZIP(MAP fst Yazg,[vq;vr;vu;ValWord mm;vv;ValWord n]))x)by reflexivity.
assert(O:okH scratchStart dv_env e).
{ intros x c p0[Eq|[Eq|[]]]Lx;injection Eq as<- <-;rewrite Le in Lx;cbn[Yazg List.map list.MAP list.ZIP]in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm))by(rewrite Le;cbn[Yazg List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n))by(rewrite Le;cbn[Yazg List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as<- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as<-;injection Lb as<-;exact Nm. }
exact(Ydhn e u scratchStart de dv dst v Cs ltac:(vm_compute;reflexivity)O Oi Rl So G Rs K D V).
Qed.
End QbJs.
Module QbJt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qrl QNs QuT Qj6 Qut QG Qaw QtD Qav Qbo QJ QT QQ Qad Qah.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfl9(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_mulmod")|_=>false end.
Example product_after_setup:forallb(YaG Yfl9 YRo)(functions guestAst)=true/\ init_spine Yfl9 YRo 14 Yp4=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YflA input ctxt s0 k p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p s ->Yfl9 p=true ->okG scratchStart statT s.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
pose proof(YeOE _ _ D)as Init.
destruct(Ya4 _ _ _ _ Site)as[(<- & <-)|(body&main&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&Time);unfold lookup_code in Lookup;rewrite(proj1 M),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
destruct product_after_setup as(Closed&Scan).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in*end.
destruct(Ybd1 Yfl9 YRo 14 Yp4 main p s Closed(proj1 M)Scan Mark Within)as(ready&Boot&At).
pose proof(YeOC main ready M Base Init Boot)as Rooms.
pose proof(YI _ _ _ _ Boot(M:mapped main))as Ready.
exact(okG_reached(w2n Yy)YD0 ready(proj1 Ready)(proj2(proj2 portable_precompiles_after_startup))Rooms p s At).
Qed.
End QbJt.
Module QbJu.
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
Import Qak QbJr QbJs QbJt Qj6 QAw Qgp Qyv QuT Qav QG Qaq QJ Qaf QQ QN QT QaCk Qco Q8o Qpx QCb Qah.
Open Scope N_scope.
Local Opaque evaluate Yi fcheck.
Theorem YflB {F}(start en:state 64 F)addr:mapped start ->reached QG.entry_call start Yfl1 en ->okG scratchStart statT en ->scratchStart<=w2n addr ->Yfs Yfl1 en addr.
Proof.
intros M Origin Rooms High.
pose proof(YJ _ _(proj1 M)_ _ Origin)as C.
destruct product_checked as(Root&All&Stable&Ex&Cl).
assert(HG:forall p s,reached Yfl1 en p s ->okG scratchStart statT s)by(exact(okG_reached scratchStart Yfl1 en C Stable Rooms)).
assert(Fall:forall f,Yfl3 f=true ->Yfl4 f=true).
{ intros f Good;unfold Yfl3 in Good;apply existsb_exists in Good as(k&K&Eq);apply bool_decide_spec in Eq;subst k;exact((proj1(forallb_forall Yfl4 Yfl2))All f K). }
assert(Empty:okH scratchStart[]en)by(intros x c a[]).
assert(Shapes:sok[]en)by(intros x sh G;discriminate G).
assert(Stop:forall p s,reached Yfl1 en p s ->Yfl6 p=false)by(intros;eapply YaS;eassumption).
assert(Alloc:forall y sh args tl s,reached Yfl1 en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s At;pose proof(Stop _ _ At)as Bad;discriminate Bad. }
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
apply YbeH;intros q u Visit;pose proof(Stop _ _ Visit)as No;destruct q;try exact Logic.I.
2:{ discriminate No. }
intros dst v Dest Value.
cbn[Yfl6]in No;destruct(YjY e)eqn:Off;[discriminate No|].
assert(Bound:w2n dst+8*LENGTH(flatten v)<=scratchStart).
{ destruct(reached_split division_boundary Yfl1 en _ _ Visit)as[(b0&u0&A)|(b0&u0&p&st&f&xs&b&ls&rt&A&Here&W&Entry&Path)].
- exact(YdhI division_boundary wreq1 spT Yfl3 statT scratchStart Yfl1 en[] []C Hd(N.le_refl _)Alloc Root HG Empty Shapes Fall b0 u0 _ _ u dst v A Off Dest Value).
- unfold division_boundary in W;apply bool_decide_spec in W;subst f.
pose proof(YkE _ _ _ _ _ _ _ A)as At;pose proof(YJ _ _ C _ _ At)as Cs.
destruct(Yfl7 start en st p xs M Origin Rooms At Here)as(-> & -> &mm&n&Hmm&Hn&N18&Nm&M16).
destruct(YdhK division_boundary wreq1 spT Yfl3 statT scratchStart Yfl1 en[] []C Hd(N.le_refl _)Alloc Root HG Empty Shapes Fall b0 u0 _ st _ _ A Here eq_refl)as(rs&Req&Ranges).
rewrite divmnu_req in Req;injection Req as<-.
exact(Yfl8 st u b ls rt _ _ dst v mm n Cs(HG _ _ At)Hmm Hn N18 Nm M16 Ranges Entry Path Off Dest Value). }
rewrite LENGTH_length in Bound;apply YdHV;[lia|right;lia].
Qed.
Local Transparent Yi.
Theorem YflC input ctxt s0 k p st xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start p st ->YN p(strlit "u256_mulmod")xs ->QJ.entry_call st(strlit "u256_mulmod")xs b ls rt ->scratchStart<=w2n addr ->Yfs b(set_locals ls(dec_clock st))addr.
Proof.
intros D start At Here Entry High.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mark:Yfl9 p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(YflA input ctxt s0 k p st D At Mark)as Rooms.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yfl1,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Entry as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)Fn Look)as ->.
exact(YflB start _ addr M(YTA _ _ _ _ _ _ _ _ _ At Here Entry _ _(reached_root _ _))Rooms High).
Qed.
End QbJu.
Module QbJv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaf Qaq QN QT QU Qj6 QAw QbEX QNf Qav Qpx QJ Qco QEg Qp6 SiteTracker.
Open Scope N_scope.
Definition YflD:=["alloc";"bit_length64";"bswap64";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"secp256k1_decompress_r";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_sub"].
Definition YflE:=map strlit YflD.
Definition YflF f:=existsb(fun k=>bool_decide(k=f))YflE.
Definition YflG f:=bool_decide(f=strlit "u256_mulmod") ||bool_decide(f=strlit "u256_to_be32").
Definition YflH f(xs:list(exp 64)):=if bool_decide(f=strlit "u256_mulmod")then Some[]else wreq1 f xs.
Definition YflI f:=gspec f.
Definition YflJ:=Yh guestFn_secp256k1_recover.
Definition YflK:=fcheck YflG YflH YflI YflF[].
Definition YflL:=YflE++map strlit["u256_to_be32";"st_be32";"st_be64";"u256_mulmod";"u256_mul_full";"u256_to_digits";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"mul64x64";"nlz32";"u256_divmod";"u256_mod";"udivmod"].
Definition YflM f:=existsb(fun k=>bool_decide(k=f))YflL.
Definition ev_store(p:prog 64):=match p with Store de _=>match YjY de with Some _=>true|_=>false end|_=>false end.
Example curve_rooms_checked:chk YflG YflH YflI YflF[] [] [(strlit "out",64)] []YflJ=true/\ forallb YflK YflE=true/\ excludes_site ev_store YflM YflJ=true/\forallb(YaG ev_store YflM)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YflN {F}(en:state 64 F)addr:=forall p s xs b ls rt,reached YflJ en p s ->YN p(strlit "u256_mulmod")xs ->QJ.entry_call s(strlit "u256_mulmod")xs b ls rt ->Yfs b(set_locals ls(dec_clock s))addr.
Local Opaque fcheck Yi guestAst.
Theorem YflO {F}(en:state 64 F)out addr:code en=Yi ->Ya en(strlit "out")out ->w2n out+64<=scratchStart ->scratchStart<=w2n addr -> (forall y sh xs tl s,reached YflJ en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->YflN en addr ->Yfs YflJ en addr.
Proof.
intros C O Room High Alloc Mul;destruct curve_rooms_checked as(Root&All&Ex&Cl).
apply(YfTp YflG YflH YflI YflF YflJ en[(strlit "out",64)]addr C Root).
- intros f Good. unfold YflF in Good. apply existsb_exists in Good as(k&K&Eq). apply bool_decide_spec in Eq;subst k. exact((proj1(forallb_forall YflK YflE))All f K).
- intros x c p[Eq|[]]V;injection Eq as<- <-;unfold Ya in O;rewrite O in V;injection V as<-;exact Room.
- exact Alloc.
- intros de dv u At;pose proof(YaS ev_store YflM Cl _ _ _ _ C Ex At)as No;cbn[ev_store]in No;destruct(YjY de);[discriminate No|reflexivity].
- intros b0 u p s f xs b ls rt A Here W Enter(rs&Req&Ranges).
pose proof(YkE _ _ _ _ _ _ _ A)as At;pose proof(YJ _ _ C _ _ At)as Cs.
apply orb_true_iff in W as[W|W];apply bool_decide_spec in W;subst f;[exact(Mul p s xs b ls rt At Here Enter)|].
destruct xs as[|a[|d[|extra tl]]];cbn[YflH wreq1]in Req;try discriminate Req.
injection Req as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
destruct(Yds s _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(w&_&Ew&_).
exact(YfTq s _ b ls rt addr Cs Enter d w eq_refl Ew(Ranges d 32 w(or_introl eq_refl)Ew)High).
- exact High.
Qed.
End QbJv.
Module QbJw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRk QN QT QJ Qaf QY Qad QG SiteTracker Qx3 Qak Qae Qaa Qex Qch QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QEQ QiQ QeN QoK QEg Qkz Qao QHq Qayd Qex Qax.
Definition no_byte p:=match p:prog 64 with StoreByte _ _=>false|_=>true end.
Lemma YflP {F}(en u:state 64 F)root de dv:lreach root en(StoreByte de dv)u ->forallb no_byte(subs root)=true ->False.
Proof. intros L Check;pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad. Qed.
Ltac byte_next P L:=let P' :=fresh "P" in let L':=fresh "L" in lazymatch type of L with|lreach(DecCall _ _ _ _ _)_ _ _=>destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & ? & ? & ? & ? &_&_&_&P' &L')];[discriminate Bad|] |lreach(Dec _ _ _ _)_ _ _=>destruct(tdecl _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? &_&P' &L')];[discriminate Bad|] |lreach(Seq _ _)_ _ _=>destruct(tseq _ _ _ _ _ _ _ P L)as[[Bad _]|[Left|(? &_&P' &L')]]; [discriminate Bad|exfalso;exact(YflP _ _ _ _ _ Left eq_refl)|]end;clear P L;rename P' into P;rename L' into L.
Lemma YflQ {F}(s z:state 64 F)xs b ls rt val:code s=Yi ->QJ.entry_call s(strlit "rlp_list_header_len")xs b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->exists n,1<=n<=9/\val=ValWord(n2w n).
Proof.
intros C E Run;pose proof(Qx3.entry_sok s _ xs b ls rt C E)as Sh.
destruct(Sh(strlit "payload_len")One ltac:(vm_compute;reflexivity))as(v&Lv&Sv).
destruct(YePz _ Sv)as[len ->].
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
pose proof E as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(YbEj(set_locals ls(dec_clock s))z len val C Lv Run).
Qed.
Theorem YflR input ctxt s0 k en u de dv dst addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YLP en ->lreach YLP en(StoreByte de dv)u ->eval u de=Some(ValWord dst) ->scratchStart<=w2n addr ->addr<>byte_align dst.
Proof.
intros D start Origin L Dest High.
assert(C:code en=Yi)by exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
pose proof(lreach_sub _ _ _ _ L)as Full.
pose proof(SiteTracker.lr0 YLP en)as P.
unfold YLP,Yh in L;cbn[guestFn_recover_authority body]in L.
match type of L with lreach ?bd _ _ _=>change(lreach YLP en bd en)in P end.
do 11 byte_next P L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b&ls&rt&val&z&Entry&Alloc&Sh&Got&Tail)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(pre:=st)in*end.
pose proof(Yda _ _ _ _ C P)as Cp.
destruct(Ydae input ctxt s0 k _ _ _ _ pre D(reached_trans _ _ _ _ _ _ Origin(Yaa _ _ _ _ P)))as(hp&Ptr&Low&Ceiling&Al).
destruct(Yor pre _ _ b ls rt _ _ _[ValWord(n2w 128)]Cp Yex Entry eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z(n2w 128)val Cp eq_refl Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(Yn pre base)in Hp;unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 128:word 64))with 128 in Room.
set(sbuf:=set_var(strlit "buf")_ _)in Got,Tail.
assert(Buf:Ya sbuf(strlit "buf")hp)by(unfold Ya;apply YoO).
clear P L;rename Tail into L.
lazymatch type of L with lreach ?rest _ _ _=>pose proof(SiteTracker.lr0 rest sbuf)as P end.
repeat lazymatch type of L with|lreach(DecCall _ _(strlit "rlp_list_header_len")_ _)_ _ _=>fail|_=>byte_next P L end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(hd&env&sh&v&last&E&Run&_&Ph&Lh)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(prior:=st)in*end.
assert(B:Ya prior(strlit "buf")hp)by(unfold Ya;lazymatch type of P with lreach ?root ?e _ _=>rewrite(Yjk(strlit "buf")root e _ _ eq_refl P)end;exact Buf).
pose proof(Yda _ _ _ _(Yda _ _ _ _ C Got)P)as Ch.
destruct(YflQ prior last _ hd env sh v Ch E Run)as(n&Bound& ->).
set(after:=set_var(strlit "hl")_ _)in Ph,Lh.
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Lh)as[[Bad _]|(ptr&Eval&Ps&Rest)];[discriminate Bad|].
assert(Hb:Ya after(strlit "buf")hp)by(unfold Ya,after;rewrite Ykn by discriminate;exact B).
assert(Hn:Ya after(strlit "hl")(n2w n))by(unfold Ya;apply YoO).
cbn[eval extra.OPT_MMAP]in Eval;rewrite Hb,Hn in Eval;cbn in Eval;injection Eval as<-.
lazymatch type of Rest with lreach _ ?st _ _=>set(at_start:=st)in*end.
lazymatch type of Rest with lreach ?root ?e _ _=>pose proof(Yjk(strlit "start")root e _ _ eq_refl Rest)as Keep end.
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs YLP)))by(apply filter_In;split;[exact Full|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op Galette.cakeml.compiler.encoders.asm.asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as<- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Keep in Dest;unfold at_start in Dest;rewrite YoO in Dest;cbn in Dest;injection Dest as<-.
intro Eq;subst addr.
match type of High with _<=w2n(byte_align ?x)=>pose proof(YeNx x)as Align end.
change(w2n Yy)with scratchStart in Limit.
change(dimword 64)with 18446744073709551616 in*.
change scratchStart with 2952790016 in*.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Add:w2n(hp+n2w 10)%w=w2n hp+10)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n(hp+n2w 10-n2w n)%w=w2n hp+10-n)by(rewrite YeT1 by(rewrite Add,Nval;lia);rewrite Add,Nval;reflexivity).
assert(Bv:w2n(hp+n2w 10-n2w n-n2w 1)%w=w2n hp+10-n-1).
{ rewrite YeT1 by(change(w2n(n2w 1:word 64))with 1;lia);rewrite A;reflexivity. }
replace(n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)in Align,High by reflexivity.
rewrite Bv in Align;lia.
Qed.
End QbJw.
Module QbJx.
Import alist.
Import Qj6 QbJ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qdc QU QN QT QYJ QYI QP1 QfB QD8 QbB Qex QeN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YflS {F} (s z t:state 64 F)buf p k:Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros B P A;split;[|exact(proj1(YbEd s z t p k P A))].
destruct(YcZ _ _ _ _ A)as(v&_& ->).
unfold Ya;rewrite Yt0,Ykn by discriminate;exact B.
Qed.
Lemma YflT {F} (s u t:state 64 F)buf p src:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->w2n p+56<=dimword 64 ->evaluate(YOT(strlit "rlp_encode_bytes")[loc "p";src;panLang.Const(n2w 20)],s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists k,1<=k<=21/\Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(YbEc _ _ _ _ E)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEI entry z p(n2w 20)val C D N ltac:(change(20<=55);lia)Fit Run)as(k&Bound& -> &_).
exists k;split;[exact Bound|eapply YflS;eassumption].
Qed.
Lemma YflU {F} (s u t:state 64 F)buf p src:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->evaluate(YOT(strlit "rlp_encode_word")[loc "p";src],s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists k,1<=k<=9/\Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(YbEc _ _ _ _ E)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Acc in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Acc as(_&Rel);apply bool_decide_spec in Rel.
assert(Sh:shape_of sv=One)by(exact(eq_sym(YdhE _ _ 1%nat _ _ Rel eq_refl eq_refl))).
destruct(YfC _ Sh)as(w& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbDm entry z p w val C D W Fit Run)as(k&Bound& -> &_).
exists k;split;[exact Bound|eapply YflS;eassumption].
Qed.
End QbJx.
Module QbJy.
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
Import QbJw QEQ Qaq QE7 QbJx SiteTracker Qex Qdc QU QiQ Qaa QHq QeN QN QT QEg.
Import finite_map.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac next_hash_seq P R Here result:=let Left:=fresh "Left" in let P':=fresh "P" in let R':=fresh "R" in destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(? &result&P' &R')]]; [notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Left Here)as Impossible;exact Impossible|];clear P R;rename P' into P;rename R' into R.
Theorem YflV {F}(en u:state 64 F)q args:code en=Yi -> (forall y sh xs tl s,lreach YLP en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach YLP en q u ->YN q(strlit "keccak256")args -> (exists payload,Ya u(strlit "payload")payload/\w2n payload<=63) /\ (exists h,Ya u(strlit "hl")(n2w h) /\1<=h<=9).
Proof.
intros C HA R Here.
pose proof(SiteTracker.lr0 YLP en)as P.
unfold YLP,Yh in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach YLP en bd en)in P end.
do 14 adv P R Here.
next_hash_seq P R Here Init.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes.
destruct(YfUc en _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_&buf&p&off&B&Pc&Fit&Offset&Small).
pose proof(Yda _ _ _ _ C P)as Cb.
next_hash_seq P R Here CallB.
next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit.
destruct(YflT _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&B1&P1).
pose proof(Yda _ _ _ _ C P)as Cw.
next_hash_seq P R Here CallW.
next_hash_seq P R Here AdvW.
assert(S1:w2n(p+n2w k)%w=w2n p+k)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(YflU _ _ _ buf _ _ Cw B1 P1 ltac:(change(dimword 64)with 18446744073709551616;lia)CallW AdvW)as(j&J&B2&P2).
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(payloadv&V&PP&RR)];[notsite Here|].
destruct(YdGl _ _ _ _ V)as(p2&b10&Ep&Eb& ->).
destruct(YJw _ _ _ _ Eb)as(bufv&ten&Ebuf&Eten&Sum);injection Sum as ->.
cbn[eval]in Ep,Ebuf,Eten;rewrite P2 in Ep;rewrite B2 in Ebuf;injection Ep as<-;injection Ebuf as<-;injection Eten as<-.
split.
2:{ destruct(tdec _ _ _ _ _ _ _ _ _ _ PP RR)as[(-> &_)|(hdr&hls&hrt&hv&hz&He&Hr&_&HP&HR)];[notsite Here|].
destruct(YflQ _ hz _ hdr hls hrt hv(Yda _ _ _ _ C PP)He Hr)as(h&Bound& ->).
exists h;split;[|exact Bound]. unfold Ya.
lazymatch type of HR with lreach ?root ?s _ _=>rewrite(Yjk(strlit "hl")root s _ _ eq_refl HR)end;apply YqC. }
eexists;split.
- unfold Ya;lazymatch type of RR with lreach ?root ?s _ _=>rewrite(Yjk(strlit "payload")root s _ _ eq_refl RR)end;apply YoO.
- assert(S2:w2n(p+n2w k+n2w j)%w=w2n(p+n2w k)%w+j)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(B10:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
rewrite YeT1 by lia;lia.
Qed.
Theorem YflW {F}(en u:state 64 F)q args a n out:code en=Yi -> (forall y sh xs tl s,lreach YLP en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach YLP en q u ->YN q(strlit "keccak256")args ->extra.OPT_MMAP(eval u)args=Some[ValWord a;ValWord n;ValWord out] ->w2n n<=73.
Proof.
intros C HA R Here Av.
destruct(YflV en u q args C HA R Here)as[(pay&Pay&S) (h&Hl&H)].
pose proof(Yf0 _ _ _ _ _ _ R Here)as I.
change(In args[[Op asm.Sub[loc "start";panLang.Const(n2w 1)];Op asm.Add[loc "payload";loc "hl";panLang.Const(n2w 1)];loc "h"]; [loc "pt";panLang.Const(n2w 64);loc "h"]])in I.
destruct I as[<-|[<-|[]]];destruct(mmap3 _ _ _ _ _ _ _ Av)as(_&Len&_).
- cbn[eval loc extra.OPT_MMAP]in Len;rewrite Pay,Hl in Len;injection Len as<-.
change(w2n(pay+(n2w h+(n2w 1+n2w 0)))%w<=73).
rewrite(proj1 WORD_ADD_0).
assert(B:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Yo;change(dimword 64)with 18446744073709551616 in*;rewrite ?Yo,?B;try lia;change(dimword 64)with 18446744073709551616;lia.
- cbn[eval]in Len;injection Len as<-;vm_compute;discriminate.
Qed.
End QbJy.
Module QbJz.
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
Import QbJy QbJw QbJx QE7 QEQ Qaq SiteTracker Qex QU QiQ Qaa QHq QeN QN QT QEg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YflX {F}(en:state 64 F):=forall y sh xs tl s,lreach YLP en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Ltac to_address C HA R Here P buf p off B Pc Fit Offset OffBound:=lazymatch type of R with lreach YLP ?en _ _=>pose proof(SiteTracker.lr0 YLP en)as P end;unfold YLP,Yh in R;cbn[guestFn_recover_authority body]in R;lazymatch type of R with lreach ?bd ?en _ _=>change(lreach YLP en bd en)in P end;do 14 adv P R Here;let Init:=fresh in next_hash_seq P R Here Init;let Bytes:=fresh in pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes;destruct(YfUc _ _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_&buf&p&off&B&Pc&Fit&Offset&Small).
Theorem nonce_destination {F}(en st:state 64 F)q xs dst nonce:code en=Yi ->YflX en ->lreach YLP en q st ->YN q(strlit "rlp_encode_word")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(Yda _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(YflT _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&_&P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(Yf0 _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YFo in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with Ya ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;destruct(eval _ _)in Av;[injection Av as<- _|discriminate Av].
rewrite Yo;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YflY {F}(en st:state 64 F)q xs dst payload:code en=Yi ->YflX en ->lreach YLP en q st ->YN q(strlit "rlp_encode_list_header")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord payload] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
lazymatch type of R with lreach ?root ?e _ _=>pose proof(SiteTracker.lr0 root e)as Loc end.
do 4(let I:=fresh in next_hash_seq Loc R Here I).
destruct(tdecl _ _ _ _ _ _ _ _ _ Loc R)as[(-> &_)|(pay&_&Pp&Rp)];[notsite Here|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pp Rp)as[(-> &_)|(hd&env&sh&hv&hz&Entry&Run&_&Ph&Rh)];[notsite Here|].
destruct(YflQ _ hz _ hd env sh hv(Yda _ _ _ _(Yda _ _ _ _ C P)Pp)Entry Run)as(h&Bound& ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Rh)as[(-> &_)|(ptr&Value&Ps&Rest)];[notsite Here|].
lazymatch type of Ph with lreach ?root ?e _ ?prior=>assert(Bh:Ya prior(strlit "buf")buf)by(unfold Ya;rewrite(Yjk(strlit "buf")root e _ _ eq_refl Ph);exact B)end.
destruct(YdGl _ _ _ _ Value)as(b10&hword&E10&Eh& ->).
destruct(YJw _ _ _ _ E10)as(bv&ten&Eb&Et&Sum);injection Sum as ->.
cbn[eval]in Eb,Et,Eh;rewrite Bh in Eb;rewrite YqC in Eh;injection Eb as<-;injection Et as<-;injection Eh as<-.
destruct(tseq _ _ _ _ _ _ _ Ps Rest)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(Yf0 _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YFo in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP eval]in Av;rewrite YoO in Av;destruct(FLOOKUP _ _)in Av;[injection Av as<- _|discriminate Av].
change scratchStart with 2952790016 in Fit|-*.
assert(HeaderWidth:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(BufferOffset:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
rewrite YeT1 by lia;lia.
Qed.
End QbJz.
Module QbK0.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QbJu QbJv QbJy QbJz QG QRk QN QT QJ QY Qaq Qad SiteTracker QE7 QEQ QeN Qex QU QCb Qp6 Qco Qax.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YflZ {F}(en st:state 64 F)q xs b ls rt:code en=Yi ->YflX en ->lreach YLP en q st ->YN q(strlit "secp256k1_recover")xs ->QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->b=YflJ/\exists out,Ya(set_locals ls(dec_clock st))(strlit "out")out/\w2n out+64<=scratchStart.
Proof.
intros C HA R Here Entry;pose proof(Yda _ _ _ _ C R)as Cs.
pose proof(SiteTracker.lr0 YLP en)as P.
unfold YLP,Yh in R;cbn[guestFn_recover_authority body]in R.
lazymatch type of R with lreach ?bd _ _ _=>change(lreach YLP en bd en)in P end.
repeat lazymatch type of R with|lreach(DecCall(strlit "pt")_ _ _ _)_ _ _=>fail|lreach(Seq _ _)_ _ _=>let E:=fresh in next_hash_seq P R Here E|_=>adv P R Here end.
destruct(HA _ _ _ _ _ P)as(hp&Ptr&Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(ba&la&ra&av&az&Ea&Alloc&_&P1&R1)];[notsite Here|].
pose proof(Yda _ _ _ _ C P)as Ca.
destruct(Yor _ _ _ ba la ra _ _ _[ValWord(n2w 64)]Ca Yex Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(YdU s0 az(n2w 64)av Ca ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(w2n Yy)with scratchStart in Room,Limit;lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 64:word 64))with 64 in Room.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & ->)|(bb&lb&rb&vb&zb&_&_&_&_&Rest)].
2:{ pose proof(Yf0 _ _ _ _ _ _ Rest Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_<-].
assert(Fn:FLOOKUP Yi(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(YflJ,One)))by(vm_compute;reflexivity).
destruct(Yds _ _ _ b ls rt _ _ _ 4%nat _ _ Cs Entry Fn eq_refl eq_refl)as(out& -> &E&Out).
cbn[eval]in E;rewrite YqC in E;injection E as<-;split;[reflexivity|exists hp;split;[exact Out|lia]].
Qed.
Theorem Yfla input ctxt s0 k en st p xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YLP en ->code en=Yi ->YflX en ->lreach YLP en p st ->YN p(strlit "secp256k1_recover")xs ->QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->scratchStart<=w2n addr ->Yfs b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C HA Lex Here Entry High.
destruct(YflZ en st p xs b ls rt C HA Lex Here Entry)as(-> &out&O&Room).
refine(YflO _ out addr _ O Room High _ _).
- exact(Yda _ _ _ _ C Lex).
- intros y sh args tl u Alloc.
pose proof(reached_trans _ _ _ _ _ _ Origin(Yaa _ _ _ _ Lex))as At.
pose proof(YTA _ _ _ _ _ _ _ _ _ At Here Entry _ _ Alloc)as Site.
destruct(Ydae input ctxt s0 k _ _ _ _ u D Site)as(hp&Ptr&_&Low&_);exists hp;auto.
- intros mp ms mx mb ml mr Within Call Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin(Yaa _ _ _ _ Lex))as At.
exact(YflC input ctxt s0 k mp ms mx mb ml mr addr D(YTA _ _ _ _ _ _ _ _ _ At Here Entry _ _ Within)Call Enter High).
Qed.
End QbK0.
Module QbK1.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qak Qr0 QN QT QU QbEn QaCk Qco Qch QEQ QE7 SiteTracker QjZ QHq QJ Qex QeN QiQ Q0o.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store {F}(en st:state 64 F)out de dv d:code en=Yi ->Ya en(strlit "out")out ->lreach YbE3 en(StoreByte de dv)st ->eval st de=Some(ValWord d) ->w2n out+32<=dimword 64 ->w2n d<w2n out+32.
Proof.
intros C O L Dest Fit.
assert(Os:Ya st(strlit "out")out)by(unfold Ya;rewrite(Yjk(strlit "out")YbE3 en _ _ eq_refl L);exact O).
pose proof(SiteTracker.lr0 YbE3 en)as P.
unfold YbE3,Yh in L;cbn[guestFn_u256_to_be_min body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b&ls&rt&val&z&Entry&Run&_&P1&R1)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YbE2(set_locals ls(dec_clock en))z val C Run)as(n& -> &Small).
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[[Bad _]|(i0&_&P2&R2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ P2 R2)as[[Bad _]|[Left|(w&_&_&Right)]];[discriminate Bad| |].
2:{ pose proof(Qch.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(YeNm _ _ _ _ _ Left)as(head&Wi& [[Bad _]|(g&G&Nz&_&Body)]);[discriminate Bad|].
assert(Ln:Ya head(strlit "len")n).
{ unfold Ya;rewrite(YeT2 _ YbE4 _ _(strlit "len")eq_refl Wi);rewrite Yt0 by discriminate;apply YqC. }
cbn[eval]in G;rewrite Ln in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[idx]| |]|]eqn:I in G;try discriminate G.
injection G as<-;cbn[asm.word_cmp]in Nz;destruct(word_lo idx n)eqn:Less;[|contradiction Nz;reflexivity].
apply WORD_LO in Less.
lazymatch type of Body with lreach ?p ?s _ _=>pose proof(SiteTracker.lr0 p s)as B end.
destruct(tdecl _ _ _ _ _ _ _ _ _ B Body)as[[Bad _]|(pos&_&B1&L1)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ B1 L1)as[[Bad _]|(hd&env&sh&v&last&_&_&_&B2&L2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ B2 L2)as[[Bad _]|[Leaf|(s3&_&_&Right)]];[discriminate Bad| |].
2:{ pose proof(Qch.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_first _ _ _ _ Leaf)as[(Eq& ->)|(p&s&Edge&_)];[injection Eq as -> ->|inversion Edge].
destruct(YJw _ _ _ _ Dest)as(a&j&Ea&Ej&Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Os in Ea;injection Ea as<-;rewrite Ykn,Yt0 in Ej by discriminate;change(FLOOKUP(locals head)(strlit "i")=Some(ValWord j))in Ej;rewrite I in Ej;injection Ej as<-.
rewrite wadd;lia.
Qed.
Theorem YbWb {F}(en:state 64 F)out addr:code en=Yi ->Ya en(strlit "out")out ->w2n out+32<=w2n addr ->Yfs YbE3 en addr.
Proof.
intros C O After;apply YbeH;intros q st Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YbE3)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(Qch.lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+intros d Dest;pose proof(scalar_store en st out _ _ d C O L Dest ltac:(pose proof(w2n_lt addr);lia)).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n d/8*8)in Eq;lia.
- assert(Check:forallb(checked_writer_sites(fun _=>false)(fun _ _=>true)5 p)(callees YbE3)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check f(YKs _ _ _ _(Qch.lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(YfV9(fun _=>false)(fun _ _=>true)YbE3 en addr C ltac:(intros;discriminate)5 p s f xs b ls rt(Yaa _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbK1.
Module QbK2.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaCk QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yflb {F}(en:state 64 F)dst len addr:Ya en(strlit "dst")dst ->Ya en(strlit "n")len ->w2n len<=55 ->w2n dst<w2n addr ->YM3 addr(Yh guestFn_rlp_write_header)en.
Proof.
intros D Len Small After.
unfold Yh;cbn[guestFn_rlp_write_header body];apply Y8z.
- apply YbeI.
+apply Y8z.
*apply Y2g;[|intros q t Step;inversion Step].
intros actual Dest;cbn[eval]in Dest;rewrite D in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
*intros;apply Y2g;[exact Logic.I|intros q t Step;inversion Step].
+apply Y2g;[exact Logic.I|intros q t Step;inversion Step].
- intros u E;exfalso.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55<? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(Ya1 _ _ _ _ E)as(z&_&Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
Qed.
End QbK2.
Module QbK3.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qch Qdc QP1 QbK2 QN QT QU QJ SiteTracker Qex QiQ QEQ QeN Qaa QbEd Qco QaCk QyF QbEn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yflc {F}(s:state 64 F)dst len b ls rt:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->entry_call s(strlit "rlp_write_header")[loc "dst";panLang.Const(n2w 128);loc "n"]b ls rt ->b=Yh guestFn_rlp_write_header/\Ya(set_locals ls(dec_clock s))(strlit "dst")dst/\ Ya(set_locals ls(dec_clock s))(strlit "n")len.
Proof.
intros C D N Entry.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
destruct(Yor s _ _ b ls rt _ _ _[ValWord dst;ValWord(n2w 128);ValWord len]C Fn Entry ltac:(cbn[OPT_MMAP eval loc];rewrite D,N;reflexivity))as(-> & ->).
split;[reflexivity|split];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yfld {F}(en:state 64 F)dst len addr:code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "n")len ->w2n len<=55 ->w2n dst+1+w2n len<=w2n addr ->Yfs YNk en addr.
Proof.
intros C D N Small Room.
assert(Keep:forall p s,lreach YNk en p s ->Ya s(strlit "dst")dst/\Ya s(strlit "n")len).
{ intros p s R;split;unfold Ya;[rewrite(Yjk(strlit "dst")YNk en p s eq_refl R);exact D|rewrite(Yjk(strlit "n")YNk en p s eq_refl R);exact N]. }
apply YbeH;intros q u Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- pose proof(lreach_sub _ _ _ _ L)as Sub;destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YNk)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ Sub)as Bad;discriminate Bad.
+assert(I:In(StoreByte e e0)(filter(fun x=>match x with StoreByte _ _=>true|_=>false end)(subs YNk)))by(apply filter_In;auto).
change(In(StoreByte e e0)[StoreByte(loc "dst")(loc "b")])in I;destruct I as[Eq|[]];injection Eq as<- <-.
intros d E;cbn[eval loc]in E;rewrite(proj1(Keep _ _ L))in E;injection E as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
- pose proof(SiteTracker.lr0 YNk en)as P.
unfold YNk,Yh in Lex;cbn[guestFn_rlp_encode_bytes body]in Lex.
destruct(tseq _ _ _ _ _ _ _ P Lex)as[(-> &_)|[Left|(m&_&Pm&Rm)]];[notsite Here| |].
{ pose proof(YKs _ _ _ _(lreach_sub _ _ _ _ Left)Here)as Bad;exact(False_ind _ Bad). }
destruct(Keep _ _ Pm)as(Dm&Nm);pose proof(Yda _ _ _ _ C Pm)as Cm.
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pm Rm)as[(-> & ->)|(hd&env&sh&v&z&He&Run&_&Pb&Rb)].
+destruct Here as[<- <-];destruct(Yflc m dst len b ls rt Cm Dm Nm Entry)as(-> &Db&Nb).
exact(Yflb _ dst len addr Db Nb Small ltac:(lia)_ _ Path).
+destruct(Yflc m dst len hd env sh Cm Dm Nm He)as(-> &Dh&Nh).
destruct(YbEC _ z dst len v Dh Nh Small Run)as(-> &_).
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Left|(w&_&_&Right)]];[notsite Here| |].
2:{ pose proof(YKs _ _ _ _(lreach_sub _ _ _ _ Right)Here)as Bad;exact(False_ind _ Bad). }
apply YFo in Left;destruct Left as(-> & ->);destruct Here as[<- <-].
pose proof Entry as(vs&Av&_).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
destruct(QbEd.entry3 _ _ _ _ _ _ _ vs b ls rt(Yda _ _ _ _ C Pb)Fn Av Entry)as(d&src&n& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ad&_&An).
destruct(YJw _ _ _ _ Ad)as(a&h&Ea&Eh&Sum);injection Sum as ->.
cbn[eval]in Ea,Eh,An;rewrite Ykn in Ea,An by discriminate;rewrite Dm in Ea;rewrite Nm in An;rewrite YqC in Eh;injection Ea as<-;injection An as<-;injection Eh as<-.
lazymatch type of Path with reached _ ?s0 _ _=>set(copy:=s0)in*end.
assert(Dc:Ya copy(strlit "dst")(dst+n2w 1)%w)by(unfold copy,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:Ya copy(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;unfold copy,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(w2n_lt addr)as Limit.
pose proof(YbeP copy _(w2n len)addr Dc Nc ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Yo by lia;lia))as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbK3.
Module QbK4.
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
Import QE7 QbK1 QbK3 QP1 Qr0 Qp6 QN QT QU QbEn QaCk Qco Qch QEQ SiteTracker Qaq QJ Qex QeN Qad Qax Qak Q0o QbEd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yfle:=Yh guestFn_rlp_put_u256.
Definition Yflf {F}(en:state 64 F):=forall y sh xs tl s,lreach Yfle en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma Yflg {F}(en st:state 64 F)dst addr q f xs b ls rt:code en=Yi ->Ya en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->Yflf en ->lreach Yfle en q st ->YN q f xs ->QJ.entry_call st f xs b ls rt -> (f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes") ->Yfs b(set_locals ls(dec_clock st))addr.
Proof.
intros C D Fit High HA L Here Enter Kind.
pose proof(Yda _ _ _ _ C L)as Cs.
assert(Ds:Ya st(strlit "dst")dst)by(unfold Ya;rewrite(Yjk(strlit "dst")Yfle en _ _ eq_refl L);exact D).
pose proof(SiteTracker.lr0 Yfle en)as P.
unfold Yfle,Yh in L;cbn[guestFn_rlp_put_u256 body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[(-> &_)|(bm&lm&rm&mv&mz&_&_&_&P1&R1)]; [destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
destruct(HA _ _ _ _ _ P1)as(hp&Ptr&Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> &_)|(ba&la&ra&av&az&Ea&Alloc&_&P2&R2)]; [destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
pose proof(Yda _ _ _ _ C P1)as Ca.
destruct(Yor _ _ _ ba la ra _ _ _[ValWord(n2w 32)]Ca Yex Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(YdU s0 az(n2w 32)av Ca ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(w2n Yy)with scratchStart in Room,Limit;lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 32:word 64))with 32 in Room.
assert(Fn:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(YbE3,One)))by(vm_compute;reflexivity).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & ->)|(bt&lt0&rt0&nv&nz&Et&Run&_&P3&R3)].
- destruct Here as[<- <-];destruct(Yds _ _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(out& -> &E&Out).
cbn[eval]in E;rewrite YqC in E;injection E as<-.
apply(YbWb _ hp addr);[exact Cs|exact Out|lia].
- pose proof(Yda _ _ _ _ C P2)as Ct;pose proof Et as(vs&Av&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Ct Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s0)=_=>destruct(YfUW s0 nz nv Ct Run)as(n& -> &Small)end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> & ->)|(bb&lb&rb&vb&zb&_&_&_&_&Rest)].
2:{ pose proof(YKs _ _ _ _(Qch.lreach_sub _ _ _ _ Rest)Here)as Bad;destruct Kind as[->| ->];cbn in Bad;destruct Bad as[Bad|[]];discriminate Bad. }
destruct Here as[<- <-];pose proof Enter as(vs2&Av2&_).
assert(Fb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
destruct(QbEd.entry3 _ _ _ _ _ _ _ vs2 b ls rt Cs Fb Av2 Enter)as(d&src&k& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av2)as(Ed&_&Ek).
cbn[eval]in Ed,Ek;rewrite Ds in Ed;rewrite YqC in Ek;injection Ed as<-;injection Ek as<-.
apply(Yfld _ dst n addr);[exact Cs| | |lia|lia];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yflh {F}(en:state 64 F)dst addr:code en=Yi ->Ya en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->Yflf en ->Yfs Yfle en addr.
Proof.
intros C D Fit High HA;apply YbeH;intros q u Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- assert(Check:forallb(fun x=>match x with Store _ _|StoreByte _ _=>false|_=>true end)(subs Yfle)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(Qch.lreach_sub _ _ _ _ L))as Ok;destruct q;try exact Logic.I;discriminate Ok.
- assert(Check:forallb(fun f=>bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes") ||checked_writer_sites(fun _=>false)(fun _ _=>true)6 p f)(callees Yfle)=true)by(vm_compute;reflexivity).
pose proof((proj1(forallb_forall _ _))Check f(YKs _ _ _ _(Qch.lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:Yfs b(set_locals ls(dec_clock s))addr).
{ destruct Mark as[Kind|Read].
- apply(Yflg en s dst addr p f xs b ls rt C D Fit High HA Lex Here Entry);destruct Kind as[K|K];apply bool_decide_spec in K;auto.
- exact(YfV9(fun _=>false)(fun _ _=>true)Yfle en addr C ltac:(intros;discriminate)6 p s f xs b ls rt(Yaa _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbK4.
Module QbK5.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa7a QaCk QJ Qbo QU QT QN QEh QbB QwB Qex QiQ QHq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac plain:=apply Y2g;[exact Logic.I|intros child child_state Edge0;inversion Edge0].
Lemma Yfli {F}(s:state 64 F)dst i size addr:Ya s(strlit "dst")dst ->Ya s YbDL i ->0<w2n i<=size ->w2n dst+size<=w2n addr ->YM3 addr YbDM s.
Proof.
intros D I Range After;apply Y8z;[plain|];intros mid Down.
destruct(YcZ _ _ _ _ Down)as(v&V& ->).
cbn[eval OPT_MMAP]in V;rewrite I in V;injection V as<-.
apply Y8z;[|intros;plain].
apply Y2g;[|intros child child_state Edge0;inversion Edge0];intros d E.
destruct(YJw _ _ _ _ E)as(a&j&Ea&Ej&Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Yt0 in Ea by discriminate;rewrite D in Ea;rewrite YoO in Ej;injection Ea as<-;injection Ej as<-.
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite YeT1;change(w2n(n2w 1:word 64))with 1;lia).
assert(B:w2n(dst+(i-n2w 1))%w<w2n addr)by(rewrite wadd;pose proof(w2n_lt addr);lia).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+(i-n2w 1))%w/8*8)in Eq;lia.
Qed.
Lemma loop_writes {F} dst size addr:w2n dst+size<=w2n addr ->forall(s:state 64 F)i,Ya s(strlit "dst")dst ->Ya s YbDL i ->w2n i<=size ->YM3 addr(While(positive_guard YbDL)YbDM)s.
Proof.
intros After s i;remember(w2n i)as rank eqn:Rank;revert s i Rank.
induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s i ->D I Bound q t At;destruct(Ya4 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
assert(Go:forall w,eval s(positive_guard YbDL)=Some(ValWord w) ->w<>n2w 0 ->0<w2n i).
{ intros w G NZ;destruct(Ya7c _ _ _ G NZ)as(j&J&Pos);unfold Ya in J;rewrite I in J;injection J as<-;exact Pos. }
inversion Edge;subst.
- exact(Yfli(dec_clock s)dst i size addr D I(conj(Go _ ltac:(eassumption)ltac:(eassumption))Bound)After _ _ More).
- assert(Pos:0<w2n i)by(eapply Go;eassumption).
match goal with Run:evaluate(YbDM,dec_clock s)=(?r,?mid),Allowed:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(YbDM,dec_clock s)=(None,mid))by(destruct Allowed as[->| ->];[exact Run|pose proof(Y2U YbDM eq_refl _ _ _ Run);contradiction])end.
destruct(YbDN(dec_clock s)u dst i size D I(conj Pos Bound)ltac:(pose proof(w2n_lt addr);lia)Done)as(Du&Iu&_).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite YeT1;change(w2n(n2w 1:word 64))with 1;lia).
exact(IH(w2n(i-n2w 1)%w)ltac:(rewrite Pred;lia)_ _ eq_refl Du Iu ltac:(lia)_ _ More).
Qed.
Theorem Yflj {F}(s:state 64 F)dst len addr:Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+w2n len<=w2n addr ->YM3 addr(Yh guestFn_rlp_put_be)s.
Proof.
intros D N After q t At;destruct(Ya4 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
unfold Yh in Edge;cbn[guestFn_rlp_put_be body]in Edge;inversion Edge;subst.
match goal with V:eval s _=Some _|- _=>cbn[eval]in V;rewrite N in V;injection V as<- end.
lazymatch type of More with reached(Seq ?l ?r) ?st _ _=>refine(Y8z addr l r st _ _ q t More)end.
apply(loop_writes dst(w2n len)addr After _ len);[unfold Ya;rewrite Yt0 by discriminate;exact D|apply YoO|lia].
intros;plain.
Qed.
End QbK5.
Module QbK6.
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
Import Qdc QbK5 QfB Qa7a QD8 QaCk QJ Qbo QN QT QU Qaa QaZ Qco QbEd QeN Qec Q0o.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac plain_leaf:=apply Y2g;[exact Logic.I|intros edge_p edge_s edge;inversion edge].
Lemma Yflk {F}(s:state 64 F)dst addr val:Ya s(strlit "dst")dst ->w2n dst<w2n addr ->YM3 addr(StoreByte(loc "dst")val)s.
Proof.
intros D After;apply Y2g;[|intros q t Edge;inversion Edge].
intros d E;cbn[eval loc]in E;rewrite D in E;injection E as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
Qed.
Lemma Yfll {F}(s:state 64 F)dst addr guard v tail:Ya s(strlit "dst")dst ->w2n dst<w2n addr ->YM3 addr tail s ->YM3 addr(Seq(If guard(Seq(StoreByte(loc "dst")v)(panLang.Return(panLang.Const(n2w 1))))Skip)tail)s.
Proof.
intros D After Rest;apply Y8z.
- apply YbeI;[apply Y8z;[exact(Yflk s dst addr v D After)|intros;plain_leaf]|plain_leaf].
- intros u E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _).
+destruct(Ya1 _ _ _ _ E)as(z&_&Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
+rewrite evaluate_eqn in E;injection E as<-;exact Rest.
Qed.
Lemma Yflm {F} prefix key(s:state 64 F)dst len addr:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w len) ->len<=8 ->w2n dst+9<=w2n addr ->YM3 addr(YbDh prefix key)s.
Proof.
intros C D Ll Bound After;apply Y8z;[apply(Yflk _ dst _ _ D);lia|].
intros u Write;pose proof(Yb8y _ _ _ _ Write)as Lu.
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Lu;exact D).
assert(Lu':Ya u(strlit "ll")(n2w len))by(unfold Ya;rewrite Lu;exact Ll).
apply Y8z;[|intros;plain_leaf].
intros q t At;destruct(Ya4 _ _ _ _ At)as[(<- & <-)|(body&state0&Edge&More)];[exact Logic.I|].
unfold YbDg in Edge;inversion Edge;subst.
match goal with Entry:entry_call u _ _ _ _ _|- _=>pose proof Entry as(vs&Av&_);assert(Fn:FLOOKUP Yi(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_rlp_put_be,One)))by(vm_compute;reflexivity);destruct(QbEd.entry3 u _ _ _ _ _ _ vs _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Write)C)Fn Av Entry)as(d&v&n& -> & -> & ->)end.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed&_&En);rewrite(Ybh _ _ _ _ Du)in Ed;injection Ed as<-.
change(eval u(loc "ll")=Some(ValWord(n2w len)))in Lu';rewrite Lu' in En;injection En as<-.
lazymatch type of More with reached _ ?s0 _ _=>set(en:=s0)in*end.
refine(Yflj en(dst+n2w 1)%w(n2w len)addr _ _ _ _ _ More).
- unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- pose proof(w2n_lt addr);rewrite Yo by lia;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma Yfln {F} prefix key(s:state 64 F)dst w addr:code s=Yi ->Ya s(strlit "dst")dst ->Ya s key w ->w2n dst+9<=w2n addr ->YM3 addr(YbDi prefix key)s.
Proof.
intros C D W After q t At;destruct(Ya4 _ _ _ _ At)as[(<- & <-)|(body&state0&Edge&More)];[exact Logic.I|].
unfold YbDi in Edge;inversion Edge;subst.
- match goal with Entry:entry_call s _ _ ?pc ?ls ?rt|- _=>pose proof(YfV9(fun _=>false)(fun _ _=>true) (YbDi prefix key)s addr C ltac:(intros;discriminate)2(YbDi prefix key)s _ _ pc ls rt(reached_root _ _)(conj eq_refl eq_refl)eq_refl Entry)as Safe end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 Safe _ _ _ d v More)|exact(fun d=>proj2 Safe _ _ _ d More)].
- assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call s _ _ ?pc ?ls ?rt,Run:evaluate(?pc,_)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yor s _ _ pc ls rt _ _ _[ValWord w]C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite W;reflexivity))as(-> & ->);lazymatch type of Run with evaluate(_,?en)=_=>destruct(YbDR en z w v ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Run)as(n& -> &Small)end;assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C)end.
lazymatch type of More with reached _ ?st _ _=>refine(Yflm prefix key st dst n addr Cz _ _ Small After q t More)end.
+unfold Ya;rewrite Ykn by discriminate;exact D.
+unfold Ya;apply YqC.
Qed.
Theorem Yflo {F}(en:state 64 F)dst w addr:code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "w")w ->w2n dst+9<=w2n addr ->Yfs YYY en addr.
Proof.
intros C D W After;apply YbeH;do 2(apply(Yfll en dst addr);[exact D|lia|]).
exact(Yfln(Op asm.Add[panLang.Const(n2w 128);loc "ll"])(strlit "w")en dst w addr C D W After).
Qed.
Theorem header_writes {F}(en:state 64 F)dst n addr:code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "n")n ->w2n dst+9<=w2n addr ->Yfs(Yh guestFn_rlp_write_header)en addr.
Proof.
intros C D N After;apply YbeH;apply(Yfll en dst addr);[exact D|lia|].
exact(Yfln(Op asm.Add[loc "base";panLang.Const(n2w 55);loc "ll"])(strlit "n")en dst n addr C D N After).
Qed.
End QbK6.
Module QbK7.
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
Import QbK6 QbJz QD8 QE7 SiteTracker Qaq QJ Qbo QaCk Qco QEg QeN QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac param_word:=unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Lemma Yflp {F}(en:state 64 F)dst n addr:code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "payload_len")n ->w2n dst+9<=w2n addr ->Yfs(Yh guestFn_rlp_encode_list_header)en addr.
Proof.
intros C D N Room;apply YbeH;intros q t At.
destruct(Ya4 _ _ _ _ At)as[(<- & <-)|(body&x&Edge&More)];[exact Logic.I|].
unfold Yh in Edge;cbn[guestFn_rlp_encode_list_header panLang.body]in Edge;inversion Edge;subst.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call en _ _ ?pc ?ls ?rt|- _=>destruct(Yor en _ _ pc ls rt _ _ _[ValWord dst;ValWord(n2w 192);ValWord n]C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite D,N;reflexivity))as(-> & ->)end.
lazymatch type of More with reached _ ?s0 _ _=>pose proof(header_writes s0 dst n addr C ltac:(param_word)ltac:(param_word)Room)as S end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v More)|exact(fun d=>proj2 S _ _ _ d More)].
Qed.
Theorem Yflq {F}(en st:state 64 F)p f xs b ls rt addr:code en=Yi ->YflX en ->lreach YLP en p st ->YN p f xs ->QJ.entry_call st f xs b ls rt ->(f=strlit "rlp_encode_word" \/f=strlit "rlp_encode_list_header") ->scratchStart<=w2n addr ->Yfs b(set_locals ls(dec_clock st))addr.
Proof.
intros C HA Lex Here Entry Kind High;pose proof(Yda _ _ _ _ C Lex)as Cs;pose proof Entry as(vs&Av&_).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
destruct(QEg.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst&w& -> & -> & ->).
pose proof(nonce_destination en st p xs dst w C HA Lex Here Av).
apply(Yflo _ dst w addr);[exact Cs|param_word|param_word|lia].
- assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(QEg.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst&n& -> & -> & ->).
pose proof(YflY en st p xs dst n C HA Lex Here Av).
apply(Yflp _ dst n addr);[exact Cs|param_word|param_word|lia].
Qed.
End QbK7.
Module QbK8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRk QN QT QJ Qaf Qaq QY Qco QG QbEn QaCk SiteTracker QbEt Q0o Qex Qch QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QiQ QeN QEg Qkz Qao QHq QbEd Qgp Qex.
Import alist.
Import QbK0 QCb QbK4 Qp6 QbK7 QbK3 QP1 QbJw QbJy QbEv QbEa QbEs.
Example recovery_calls_checked:forall p,forallb(fun f=>bool_decide(f=strlit "secp256k1_recover") ||bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||bool_decide(f=strlit "rlp_encode_list_header")) ||bool_decide(f=strlit "rlp_encode_bytes") ||bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f)(callees YLP)=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Lemma Yflr {F}(en st:state 64 F)p xs b ls rt addr:code en=Yi ->lreach YLP en p st ->YN p(strlit "rlp_encode_bytes")xs ->QJ.entry_call st(strlit "rlp_encode_bytes")xs b ls rt ->rlp_only st(strlit "rlp_encode_bytes")xs ->scratchStart<=w2n addr ->Yfs b(set_locals ls(dec_clock st))addr.
Proof.
intros C Lex Here Entry Room High.
pose proof(Yf0 _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]];pose proof Entry as(vs&Av&_).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
pose proof(Yda _ _ _ _ C Lex)as Cs.
destruct(QbEd.entry3 st _ _ _ _ _ _ vs b ls rt Cs Fn Av Entry)as(dst&src&n& -> & -> & ->).
pose proof(Room eq_refl dst src n Av)as Bound.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(_&_&Len);cbn[eval]in Len;injection Len as<-.
apply(Yfld _ dst(n2w 20)addr);[exact Cs| | | |].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change(20<=55);lia.
- lia.
Qed.
Lemma Yfls input ctxt s0 k en st p xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YLP en ->code en=Yi ->lreach YLP en p st ->YN p(strlit "rlp_put_u256")xs ->QJ.entry_call st(strlit "rlp_put_u256")xs b ls rt ->YfUa st(strlit "rlp_put_u256")xs ->scratchStart<=w2n addr ->Yfs b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C Lex Here Entry Room High.
pose proof(Yf0 _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 0)])]])in I.
destruct I as[<-|[]];pose proof(Yda _ _ _ _ C Lex)as Cs.
assert(Fn:FLOOKUP Yi(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Yfle,One)))by(vm_compute;reflexivity).
destruct(Yds st _ _ b ls rt _ _ _ 0%nat _ _ Cs Entry Fn eq_refl eq_refl)as(dst& -> &E&Dst).
pose proof Entry as(vs&Av&_);cbn[OPT_MMAP]in Av;rewrite E in Av;destruct(eval st _)as[v|]eqn:V in Av;[injection Av as<-|discriminate Av].
assert(Bound:w2n dst+41<=scratchStart)by(apply(Room eq_refl dst v);cbn[OPT_MMAP];rewrite E,V;reflexivity).
apply(Yflh _ dst addr);[exact Cs|exact Dst|exact Bound|exact High|].
intros y sh args tl u Alloc.
assert(At:reached QG.entry_call start p st)by(exact(reached_trans _ _ _ _ _ _ Origin(Yaa _ _ _ _ Lex))).
pose proof(YTA _ _ _ _ _ _ _ _ _ At Here Entry _ _(Yaa _ _ _ _ Alloc))as Site.
destruct(Ydae input ctxt s0 k _ _ _ _ u D Site)as(hp&Ptr&_&Low&_);exists hp;auto.
Qed.
Theorem Yflt input ctxt s0 k en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YLP en ->scratchStart<=w2n addr ->Yfs YLP en addr.
Proof.
intros D start Origin High.
assert(C:code en=Yi)by exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
assert(HA:forall y sh args tl u,lreach YLP en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=scratchStart).
{ intros y sh args tl at_alloc Alloc.
destruct(Ydae input ctxt s0 k y sh args tl at_alloc D(reached_trans _ _ _ _ _ _ Origin(Yaa _ _ _ _ Alloc)))as(hp&Ptr&_&Bound&_).
exists hp;auto. }
apply YbeH;intros q u Visit.
destruct(YfUn _ _ _ _ Visit)as[L|(p&st&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YLP)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+intros dst Dest;exact(YflR input ctxt s0 k en u _ _ dst addr D Origin L Dest High).
- pose proof((proj1(forallb_forall _ _))(recovery_calls_checked p)f(YKs _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:Yfs b(set_locals ls(dec_clock st))addr).
{ destruct Mark as[[[[[[Writer|Put]|Measured]|Bytes]|Hash]|Copy]|Read].
- apply bool_decide_spec in Writer;subst f;exact(Yfla input ctxt s0 k en st p xs b ls rt addr D Origin C HA Lex Here Entry High).
- apply bool_decide_spec in Put;subst f;exact(Yfls input ctxt s0 k en st p xs b ls rt addr D Origin C Lex Here Entry(proj2(proj2(YfUf en p st _ xs C HA Lex Here)))High).
- apply(Yflq en st p f xs b ls rt addr C HA Lex Here Entry);[destruct Measured as[M|M];apply bool_decide_spec in M;auto|exact High].
- apply bool_decide_spec in Bytes;subst f;exact(Yflr en st p xs b ls rt addr C Lex Here Entry(YfUd en st p xs C HA Lex Here)High).
- apply bool_decide_spec in Hash;subst f;pose proof Entry as(vs&Av&_).
destruct(QbEd.entry3 st _ _ _ _ _ xs vs b ls rt(Yda _ _ _ _ C Lex)k_decls Av Entry)as(a&n&out& -> &_&_).
refine(YfVQ input ctxt s0 k p st xs b ls rt addr D(reached_trans _ _ _ _ _ _ Origin(Yaa _ _ _ _ Lex))Entry _ n out Av eq_refl eq_refl _ _ High).
+pose proof(YflW en st p xs a n out C HA Lex Here Av);change(dimword 64)with 18446744073709551616;lia.
+destruct(YfUf en p st _ xs C HA Lex Here)as(_& (Hash&_) &_);exact(Hash eq_refl _ _ _ Av).
- apply bool_decide_spec in Copy;subst f.
destruct(YfUf en p st _ xs C HA Lex Here)as(Bulk&_).
exact(YfVH st xs b ls rt addr(Yda _ _ _ _ C Lex)Entry Bulk High).
- exact(YfV9(fun _=>false)(fun _ _=>true)YLP en addr C ltac:(intros;discriminate)12 p st f xs b ls rt(Yaa _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbK8.
Module QbK9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qad SiteTracker Qaa Qex Qch QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QEQ QiQ QeN QEg Qkz Qao QHq Qex QcT Qc4 QaS Qam4 Q7q.
Import QbJp QbJw.
Definition Yflu(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "hl")&&bool_decide(f=strlit "rlp_list_header_len")|_=>false end.
Definition Yflv(p:prog 64):=match p with StoreByte _ _=>true|Call _ f _=>bool_decide(f=strlit "rlp_encode_list_header")|_=>false end.
Definition Yflw:=match List.find Yflu(subs Yk6)with|Some(DecCall _ _ _ _(Dec _ _ _ tail))=>tail|_=>Skip end.
Definition Yflx:exp 64:=Op asm.Sub[Op asm.Add[Var Local(strlit "buf");Const(n2w 10)];Var Local(strlit "hl")].
Definition Yb6D:=Dec(strlit "start")One Yflx Yflw.
Definition YcUF:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local(strlit "payload")]Yb6D.
Example header_position_checks:inside_mark Yflu Yflv Yk6=true/\ filter Yflu(subs Yk6)=[YcUF] /\ keeps_local(strlit "buf")Yflw&&nobind(strlit "buf")Yflw=true/\ keeps_local(strlit "start")Yflw&&nobind(strlit "start")Yflw=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfly {F}(en u:state 64 F)q low:code en=Yi ->YaK low(globals en) ->lreach Yk6 en q u ->Yflv q=true ->exists ptr,Ya u(strlit "start")ptr/\ low+1<=w2n ptr/\ w2n ptr+9<=w2n Yy.
Proof.
intros C Floor Lex Use.
assert(Sign:Yfkq signing_buffer q=true).
{ clear -Use;destruct q;try discriminate Use;try reflexivity.
cbn[Yflv]in Use;apply bool_decide_spec in Use;subst;reflexivity. }
destruct(Yfks signing_buffer en u q low C Floor Lex Sign)as(buf&Buf&Lo&Hi).
destruct header_position_checks as(Inside&Sites&SafeBuf&SafePtr).
destruct(Y3D _ _ _ _ _ _ Inside Lex Use)as(bind&pre&Mark&Visit&Tail).
assert(I:In bind(filter Yflu(subs Yk6)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[->_]|(b&ls&rt&val&z&Entry&Run&_&P&Rest)];[discriminate Use|].
destruct(YflQ pre z _ b ls rt val(Yda _ _ _ _ C Visit)Entry Run)as(n&Size& ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ P Rest)as[[->_]|(ptr&Value&_&Body)];[discriminate Use|].
pose proof(Yjk _ _ _ _ _ SafeBuf Body)as Bk.
change(Ya u(strlit "buf")buf)in Buf;unfold Ya in Buf;rewrite Bk in Buf.
cbn[set_var set_locals locals]in Buf;rewrite !FLOOKUP_UPDATE in Buf.
change(FLOOKUP(locals pre)(strlit "buf")=Some(ValWord buf))in Buf.
cbn[Yflx eval extra.OPT_MMAP set_var set_locals locals]in Value;rewrite !FLOOKUP_UPDATE in Value.
cbn in Value;rewrite Buf in Value;injection Value as<-.
eexists;split;[unfold Ya;rewrite(Yjk _ _ _ _ _ SafePtr Body);apply YoO|].
change(w2n buf+128<=w2n Yy)in Hi.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(A:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yo;pose proof(w2n_lt Yy);lia).
replace(n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)by reflexivity.
rewrite YeT1 by lia;lia.
Qed.
Theorem Yflz {F}(en u:state 64 F)de dv dst cell:code en=Yi ->YaK(w2n cell+8)(globals en) ->lreach Yk6 en(StoreByte de dv)u ->eval u de=Some(ValWord dst) ->cell<>byte_align dst.
Proof.
intros C Floor Lex Dest.
destruct(Yfly en u _ _ C Floor Lex eq_refl)as(ptr&Start&Low&High).
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs Yk6)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Lex)|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as<- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Start in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n cell=w2n(ptr-n2w 1)%w/8*8)in Eq;rewrite YeT1 in Eq by(change(w2n(n2w 1:word 64))with 1;lia).
change(w2n(n2w 1:word 64))with 1 in Eq;lia.
Qed.
End QbK9.
Module QbKA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf Qaq Qco QQ QG SiteTracker Q0o Qch.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 QaS Qbo Q7q QG Qan Qdu QfU QpX Qaj QaU Qbm QbK8 QbK9 QbJp QbJq QDB Qbz.
Definition Yfm0(q:prog 64):=Yp5 q||match q with StoreByte _ _=>true|_=>false end.
Definition Yfm1 f:=bool_decide(f=strlit "secp256k1_recover") ||bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||bool_decide(f=strlit "rlp_encode_list_header")) ||bool_decide(f=strlit "rlp_encode_bytes").
Example recovery_control_checked:Ye9 Yfm0(fun _=>true)Yk6=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfm2 {F}(start en:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yk6 en ->YaK(w2n cell+8)(globals en) ->w2n YG<=w2n cell -> (forall q f xs u b ls rt out t,Yfm1 f=true ->lreach Yk6 en q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell) ->forall out t,evaluate(Yk6,en)=(out,t) ->YaZ out ->memory t cell=memory en cell.
Proof.
intros M Base Root Floor Above Pending out t Run Flow.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
set(P:=fun u:state 64 F=>memory u cell=memory en cell).
assert(Move:forall x y:state 64 F,Yx y=Yx x ->P x ->P y).
{ intros x y Eq H;injection Eq as Mem _;unfold P in*;now rewrite Mem. }
refine(Yet5 Yk6 en P Move Yfm0(fun _=>true)_ _ _ recovery_control_checked en out t ltac:(constructor)eq_refl Run Flow).
- intros q Leaf;unfold Yfm0 in Leaf;apply Bool.orb_true_iff in Leaf as[N|B].
+exact(ProofBatch0063.QfU.Ydfz _ _ P Move C q N).
+destruct q;try discriminate B;intros u result v Lex Old Eval _.
assert(S:Yfs(StoreByte e e0)u cell).
{ split;intros a val s dst;intro H.
- intros R;exfalso;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(? & ? &Bad&_)];inversion Bad.
- destruct(Ya4 _ _ _ _ H)as[(Eq& ->)|(p&st&Bad&_)];[injection Eq as<- <-|inversion Bad].
exact(Yflz en _ _ _ dst cell C Floor Lex). }
exact(eq_trans(proj1(Yawo _ _ _ S) (StoreByte e e0)eq_refl _ _ _(reached_root _ _)Eval)Old).
- intros q f xs _ Here u b ls rt result v Lex Old Enter Ev Good.
refine(eq_trans _ Old).
pose proof((proj1(forallb_forall _ _))(recovery_calls_checked q)f(YKs _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
change(Yfm1 f||bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)12 q f=true)in Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(Cu:code u=Yi)by exact(Yda _ _ _ _ C Lex).
assert(Cell:Yfs b(set_locals ls(dec_clock u))cell ->memory v cell=memory u cell).
{ intros[Ws Bs];refine(YcLa b(set_locals ls(dec_clock u))cell 0 Cu _(b,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ Cu Enter)_ v Ev(N.le_0_l _)).
split;[intros a val st dst vv R _;exact(Ws _ _ _ _ _ R)|intros a val st dst R _;exact(Bs _ _ _ _ R)]. }
destruct Mark as[[[Rest|Hash]|Copy]|Read].
+exact(Pending _ _ _ _ _ _ _ _ _ Rest Lex Here Enter Ev Good).
+apply bool_decide_spec in Hash;subst f;exact(Yfl0 _ _ _ _ _ _ _ _ _ _ _ M Base Root Floor Above Lex Here Enter Ev Good).
+apply bool_decide_spec in Copy;subst f;apply Cell;exact(Yfkt _ _ _ _ _ _ _ _ C Floor Lex Here Enter).
+apply Cell;exact(YfV9(fun _=>false)(fun _ _=>true)Yk6 en cell C ltac:(intros;discriminate)12 q u f xs b ls rt(Yaa _ _ _ _ Lex)Here Read Enter).
Qed.
End QbKA.
Module QbKB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq Qad QG SiteTracker Qex Qch.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qex Qc4 QaS Q7q.
Import QbJp QbJw.
Import alist.
Import QbK9 Qb1C QlN QaU Qbb QbK7.
Definition Yfm3(p:prog 64):=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "rlp_encode_list_header"))|_=>true end.
Example header_site_forms:forallb Yfm3(subs Yk6)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfm4 {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yi ->YaK(w2n cell+8)(globals en) ->lreach Yk6 en q u ->YN q(strlit "rlp_encode_list_header")xs ->QJ.entry_call u(strlit "rlp_encode_list_header")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Yda _ _ _ _ C Lex)as Cu.
pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(YnQ 6(strlit "rlp_encode_list_header")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:Yflv q=true).
{ pose proof(proj1(forallb_forall _ _)header_site_forms q(lreach_sub _ _ _ _ Lex))as Form.
clear -Here Form;destruct q;try contradiction;destruct Here as[->_];[reflexivity|discriminate Form]. }
destruct(Yfly en u q _ C Floor Lex Use)as(ptr&Start&Low&High).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(QEg.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst&n& -> & -> & ->).
pose proof(Yf0 _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "start");Var Local(strlit "payload")]])in I.
destruct I as[<-|[]];cbn[OPT_MMAP eval]in Av;rewrite Start in Av;destruct(FLOOKUP _ _)in Av;[injection Av as<- _|discriminate Av].
lazymatch type of Run with evaluate(_,?s)=_=>destruct(Yedv s t ptr n rv Cu ltac:(param_word)ltac:(param_word)ltac:(pose proof(w2n_lt Yy);lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);left;lia.
Qed.
End QbKB.
Module QbKC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq QG SiteTracker Qex QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QiQ QeN QEg Qkz Qao QHq QbEd Qex Qdl Qc4 QaS Q7q.
Import QbJp QbJw.
Import alist.
Import QlN QaU Qbb QbK7 QbJz QP1 QbEd.
Lemma Yfm5 {F}(en:state 64 F)low:code en=Yi ->YaK low(globals en) ->YflX en.
Proof.
intros C Floor y sh xs tl s At.
destruct(YpF Yfko Yk6 en s(DecCall y sh(strlit "alloc")xs tl)low(proj2 alloc_floor_checks)C(proj1 alloc_floor_checks)Floor(Yaa _ _ _ _ At)eq_refl)as(h&H&_&Cap).
exists h;split;assumption.
Qed.
Theorem Yfm6 {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yi ->YaK(w2n cell+8)(globals en) ->lreach Yk6 en q u ->YN q(strlit "rlp_encode_bytes")xs ->QJ.entry_call u(strlit "rlp_encode_bytes")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Yda _ _ _ _ C Lex)as Cu;pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(YnQ 8(strlit "rlp_encode_bytes")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:Yfkq signing_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Yfks signing_buffer en u q _ C Floor Lex Use)as(base&Buf&Low&High).
destruct(YfUc en u q xs C(Yfm5 _ _ C Floor)Lex Here)as(_&buf&p&off&B&Pc&Fit&Offset&Small).
change(Ya u(strlit "buf")base)in Buf;unfold Ya in Buf,B;rewrite B in Buf;injection Buf as<-.
pose proof(Yf0 _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YNk,One)))by(vm_compute;reflexivity).
destruct(QbEd.entry3 u _ _ _ _ _ _ vs b ls rt Cu Fn Av Enter)as(dst&src&n& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed&_&Len);cbn[eval]in Len,Ed;rewrite Pc in Ed;injection Ed as<-;injection Len as<-.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbEI s t p(n2w 20)rv Cu ltac:(param_word)ltac:(param_word)ltac:(change(20<=55);lia)ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);left;lia.
Qed.
End QbKC.
Module QbKD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq QG SiteTracker Qaa Qex QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QEQ QiQ QeN QEg Qkz Qao QHq Qex Qc4 QaS Q7q.
Import QbJp QbJw.
Import alist.
Import QlN QaU Qbb QbK7 QD8 QbKC QbJx QbJz QbJy QfB.
Theorem Yfm7 {F}(en st:state 64 F)q xs dst nonce low:code en=Yi ->YaK low(globals en) ->lreach YLP en q st ->YN q(strlit "rlp_encode_word")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->low<=w2n dst/\ w2n dst+9<=scratchStart.
Proof.
intros C Floor R Here Av;pose proof(Yfm5 _ _ C Floor)as HA;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as AtBytes.
destruct(Yfks signing_buffer en _ _ low C Floor AtBytes eq_refl)as(base&Buf&Lo&_).
change(Yfkm signing_buffer)with(strlit "buf")in Buf;unfold Ya in B,Buf;rewrite B in Buf;injection Buf as<-.
pose proof(Yda _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(YflT _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&_&P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(Yf0 _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YFo in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with Ya ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;destruct(eval _ _)in Av;[injection Av as<- _|discriminate Av].
rewrite Yo;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yfm8 {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yi ->YaK(w2n cell+8)(globals en) ->lreach Yk6 en q u ->YN q(strlit "rlp_encode_word")xs ->QJ.entry_call u(strlit "rlp_encode_word")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Yda _ _ _ _ C Lex)as Cu;pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(YnQ 6(strlit "rlp_encode_word")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(YYY,One)))by(vm_compute;reflexivity).
destruct(QEg.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst&w& -> & -> & ->).
destruct(Yfm7 en u _ _ _ _ _ C Floor Lex Here Av)as(Lo&Hi).
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbDm s t dst w rv Cu ltac:(param_word)ltac:(param_word)ltac:(change scratchStart with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);now left.
Qed.
End QbKD.
Module QbKE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qad SiteTracker QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qax Qc4.
Import QbJp QbJw.
Import alist.
Import Qbb QbK7 QbJz QP1.
Import list.
Import QTi QaP QP1 Qr0 QfB QaD.
Lemma Yfm9 {F}(s t:state 64 F)(d hp cell:word 64)ret:code s=Yi ->Ya s(strlit "dst")d ->w2n d+56<=dimword 64 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n cell+8<=w2n hp ->w2n cell+8<=w2n d ->evaluate(Yh guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros C D Fit Hp Hl HpLo DLo E;unfold Yh in E;cbn[guestFn_rlp_put_u256 body]in E.
change(w2n Yy)with 2952790016 in Hl.
  destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs1&pc1&ls1&sh1&mk&z1&u1&Args1&Look1&B1&E1& ->).
cbn[extra.OPT_MMAP]in Args1;injection Args1 as<-.
assert(Fm:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C,Fm in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as<- <- <-|discriminate Look1].
unfold Yh in B1;cbn[guestFn_heap_mark body]in B1.
lazymatch type of B1 with evaluate(_,?st)=_=>assert(V1:eval st(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by(cbn[eval];exact Hp)end.
destruct(Ymd _ _ _ _ _ V1 B1)as(-> & ->).
set(s1:=set_var(strlit "mark")_ _)in E1.
assert(C1:code s1=Yi)by exact C.
  destruct(Ybd _ _ _ _ _ _ _ _ E1)as(vs2&pc2&ls2&sh2&tv&z2&u2&Args2&Look2&B2&E2& ->).
cbn[extra.OPT_MMAP eval]in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite C1,Yex in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of B2 with evaluate(_,?st)=_=>destruct(YdU st z2(n2w 32)tv C1 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)B2)as(p0&Hp0&_&_& -> &AllocMem&_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
set(s2:=set_var(strlit "tmp")_ _)in E2.
assert(C2:code s2=Yi)by(unfold s2;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B2);exact C1).
  destruct(Ybd _ _ _ _ _ _ _ _ E2)as(vs3&pc3&ls3&sh3&nv&z3&u3&Args3&Look3&B3&E3& ->).
assert(Lt2:FLOOKUP(locals s2)(strlit "tmp")=Some(ValWord hp))by(unfold s2;exact(YqC _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Lt2 in Args3.
destruct(FLOOKUP(locals s2)(strlit "v"))as[vv|]in Args3;[|discriminate Args3];injection Args3 as<-.
assert(Ftb:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look3;rewrite C2,Ftb in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of B3 with evaluate(_,?st)=_=>destruct(YbE9 st z3 hp nv C2 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)B3)as(len& -> &Len&_&ScalarMem)end.
set(s3:=set_var(strlit "n")_ _)in E3.
assert(C3:code s3=Yi)by(unfold s3;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B3);exact C2).
  destruct(Ybd _ _ _ _ _ _ _ _ E3)as(vs4&pc4&ls4&sh4&wv&z4&u4&Args4&Look4&B4&E4& ->).
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(ValWord d))by(unfold s3,s2,s1;rewrite !Ykn by discriminate;exact D).
assert(Lt3:FLOOKUP(locals s3)(strlit "tmp")=Some(ValWord hp))by(unfold s3;rewrite Ykn by discriminate;exact Lt2).
assert(Ln3:FLOOKUP(locals s3)(strlit "n")=Some(ValWord len))by(unfold s3;exact(YqC _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Ld3,Lt3,Ln3 in Args4;injection Args4 as<-.
assert(Frb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look4;rewrite C3,Frb in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- <- <-|discriminate Look4].
lazymatch type of B4 with evaluate(_,?st)=_=>destruct(YbEI st z4 d len wv C3 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Fit B4)as(k&Kb& -> &_&BytesMem)end.
  set(s4:=set_var(strlit "w")_ _)in E4.
pose proof(fun H=>QaD.YaE _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5&Rel&Ret).
destruct(call_none _ _ _ _ Rel)as(b5&ls5&rt5&v5&z5&En5&Eb5& ->).
pose proof En5 as(vals&_&Lookup&_).
assert(C4:code s4=Yi)by(unfold s4;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B4);exact C3).
rewrite C4 in Lookup.
assert(Rm:memory z5 cell=memory s4 cell)by exact(YdVd b5(set_locals ls5(dec_clock s4)) (Yi6 cell(memory s4 cell))3 C4(strlit "heap_release")vals b5 ls5 rt5 ltac:(vm_compute;reflexivity)Lookup _ _ _(reached_root _ _)Eb5 eq_refl).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _<-.
change(memory z5 cell=memory s cell);rewrite Rm.
change(memory z4 cell=memory s cell);rewrite(BytesMem cell(or_introl DLo)).
change(memory z3 cell=memory s cell);rewrite(ScalarMem cell(or_introl HpLo)).
change(memory z2 cell=memory s cell);rewrite AllocMem;reflexivity.
Qed.
End QbKE.
Module QbKF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq Qad QG SiteTracker Qex QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QE7 QEQ QiQ QeN QEg Qkz Qao QHq Qex Qax Qdl Qc4 QaS Q7q.
Import QbJp QbJw.
Import alist.
Import QlN QaU Qbb QbK7 QbJz Qp6.
Import list.
Import QaP QbKE QbK4 QbJp.
Theorem YfmA {F}(e u t:state 64 F)q args b ls rt out cell:code e=Yi ->YaK(w2n cell+8)(globals e) ->lreach Yk6 e q u ->YN q(strlit "rlp_put_u256")args ->QJ.entry_call u(strlit "rlp_put_u256")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros Ce Floor R Here Entry Run Flow;pose proof(Yda _ _ _ _ Ce R)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Entry as(vs&_&Look&_);rewrite Cu in Look;exfalso.
exact(YnQ 9(strlit "rlp_put_u256")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
unfold Yk6 in R.
pose proof(SiteTracker.lr0(Yh guestFn_recover_authority)e)as P.
unfold Yh in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_recover_authority)e bd e)in P end.
do 11 adv P R Here.
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(b12&ls12&rt12&v12&z12&En12&E12&Sh12&P12&R12)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?st=>set(s11:=st)in*end.
destruct(YpF Yfko Yk6 e s11 _(w2n cell+8) (proj2 alloc_floor_checks)Ce(proj1 alloc_floor_checks)Floor(Yaa _ _ _ _ P)eq_refl)as(hp&Hp&Earlier&Hle).
assert(C11:code s11=Yi)by exact(Yda _ _ _ _ Ce P).
destruct(Yor s11 _ _ b12 ls12 rt12 _ _ _[ValWord(n2w 128)]C11 Yex En12 eq_refl)as(-> & ->).
lazymatch type of E12 with evaluate(_,?st)=_=>destruct(YdU st z12(n2w 128)v12 C11 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)E12)as(p0&Hp0&Room&Lim& -> &_&Glob)end.
change(FLOOKUP(globals s11)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
change(w2n Yy)with 2952790016 in Room,Lim;change(w2n Yy)with 2952790016 in Hle.
specialize(Room ltac:(lia));change(w2n(n2w 128:word 64))with 128 in Room.
set(q0:=Yac hp(n2w 128))in Room,Lim,Glob.
set(s12:=set_var(strlit "buf")_ _)in P12,R12.
  destruct(tdecl _ _ _ _ _ _ _ _ _ P12 R12)as[(-> &_)|(vp&Evp&P13&R13)];[notsite Here|].
destruct(YJw _ _ _ _ Evp)as(aa&bb&La&Lb& ->).
cbn[eval]in La;unfold s12 in La;rewrite YqC in La;injection La as<-;cbn[eval]in Lb;injection Lb as<-.
set(s13:=set_var(strlit "p")_ _)in P13,R13.
assert(C13:code s13=Yi)by exact(Yda _ _ _ _ Ce P13).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> & ->)|(subbody&sublocals&subshape&subvalue&substate&_&_&_&_&Tail)].
2:{ pose proof(Yf0 _ _ _ _ _ _ Tail Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_<-].
assert(Fn:FLOOKUP Yi(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Yfle,One)))by(vm_compute;reflexivity).
destruct(Yds s13 _ _ b ls rt _ _ _ 0%nat _ _ C13 Entry Fn eq_refl eq_refl)as(dst& -> &E&D).
cbn[eval]in E;unfold s13 in E;rewrite YoO in E;injection E as<-.
assert(Off:w2n(hp+n2w 10)%w=w2n hp+10)by(rewrite wadd;[reflexivity|change(dimword 64)with 18446744073709551616;change(w2n(n2w 10:word 64))with 10;lia]).
refine(Yfm9(set_locals ls(dec_clock s13))t _ q0 cell rv C13 D _ _ _ _ _ Run).
- change(dimword 64)with 18446744073709551616;lia.
- unfold s13,s12;cbn[set_var set_locals dec_clock set_clock globals];rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- lia.
- lia.
Qed.
End QbKF.
Module QbKG.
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
Import QG QJ Qav Qbo QQ QlJ Qlq QaX QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY Qel Qlh QdV QaS Qfm Qaq QoF QY.
Definition before_digit_output_calls(f:funname):=YHG f||bool_decide(f=strlit "u256_ws_init").
Definition YfmB(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "written" /\ f=strlit "htab_new")|_=>false end.
Example written_workspace_exclusion:forallb(YaG YfmB before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_floor_writers:forallb(YaG YfmB Qke.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfmC {F} a b(s dest:state 64 F)p:code s=Yi ->YfmB(Seq a b)=false ->excludes_site YfmB before_digit_output_calls a=true ->YfmB p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaS _ _ written_workspace_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YfmD {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yh2=Some(ValWord(n2w 0)) ->YfmB p=true ->reached QG.entry_call s p u ->exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)Yh2=Some(ValWord ws)) /\YaK(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YfmC Ygu _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfmC Yne _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfmC YnI _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(YfmC(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(YfmC(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(YfmC Ybed _ e u p Ce eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y0L,a)=(None,e))by(unfold Y0L;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(Ybeh _ _ None Ma(YyQ entry a M Base Mem)Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yh2=Some(ValWord(n2w 0))).
{ rewrite(Ybei Y0L _ _(proj1 Ma)eq_refl Before), (Ybei Ygu entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybef e f ws Ce H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split;[intros q t R;exact(Stable q t(reached_trans _ _ _ _ _ _ T6 R))|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed&_).
refine(YnV after_workspace f(w2n ws+640)Cf _ YfmB workspace_floor_writers ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yac ws(n2w 640));auto)p u T6 Mark).
intros q y args Visit Here;pose proof(YaS _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QbKG.
Module QbKH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIh QbIM Q1M Qxe Qca Qae Qnr Qex QG QY QJ SiteTracker QeN QU QE7 QEQ Q7X QQ QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIn Qlf Qau Qa7.
Import QbJB Qdu Qab QFK QpX QRk.
Definition YfmE:=DecCall(strlit "written")One(strlit "htab_new")Yfg0 Yfh2.
Theorem YfmF {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->lreach Ycy en Yj5 gate ->Ya gate(strlit "written")written ->exists pre,reached QG.entry_call start YfmE pre/\Yn pre written/\reached YfmE pre Yj5 gate.
Proof.
intros M Base Root Path W;pose proof(lr0 Ycy en)as P.
rewrite written_prefix_shape in Path;rewrite written_prefix_shape in P at 2.
do 3(let T:=fresh in let R:=fresh in destruct(tdecl _ _ _ _ _ _ _ _ _ P Path)as[(T&_)|(? &_&R&T)]; [discriminate T|clear Path P;rename R into P;rename T into Path]).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P Path)as[(Bad&_)|(b&ls&rt&val&z&Entry&Run&_&_&Tail)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ P))as At.
lazymatch type of At with reached _ _ _ ?u=>set(pre:=u)in*end.
set(binding:=DecCall(strlit "written")One(strlit "htab_new")Yfg0 Yfh2).
destruct constructor_heap_checks as(Wr&Init&End).
destruct(Ydad start pre Yfgy binding M Base Wr Init eq_refl eq_refl End eq_refl At)as(tab&Ptr&Low&High&Align).
pose proof(path_mapped _ _ _ _ M At)as Mp.
destruct(Yfg1 _ _ _ _(proj1 Mp)Entry)as(-> &K&Cap).
destruct(Y4l(set_locals ls(dec_clock pre))z tab 20 24 4 val Mp Ptr Low High Align ltac:(vm_compute;reflexivity)K Cap Run)as(-> &_).
unfold Ya in W;rewrite(Yjk(strlit "written")Yfh2 _ _ _ ltac:(vm_compute;reflexivity)Tail)in W.
rewrite YoO in W;injection W as<-.
exists pre;split;[exact At|split;[exact Ptr|exact(Yaa _ _ _ _ Path)]].
Qed.
End QbKH.
Module QbKI.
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
Import QJ Qag QlJ Qav QoF Qc4 QaS Qaq Qak ProtectedGlobal QaN Qaz.
Import extra.
Import Parameters.
Import Qj3 Qlq QxO QG Qak QdV QcR QiT Qd4 Qdn Qas QQ Qbo Qbq QY.
Local Opaque guestAst.
Import QbKH QbKG.
Theorem YfmG {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfmE u ->Yn u base ->exists buf,w2n buf+64<=w2n base/\forall p st,reached YfmE u p st ->FLOOKUP(globals st)YaF=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Ygu(Seq Yne(Seq YnI(Seq mpt_ssz_start(Seq YDX YFO)))))entry YfmE u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YfmC Ygu _ entry u YfmE(proj1 M0)eq_refl eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(YyQ entry a M0 Base Mem)as Aa.
destruct(YfmC Yne _ a u YfmE(proj1 Ma)eq_refl eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YfmC YnI _ b u YfmE(proj1 Mb)eq_refl eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YfmC mpt_ssz_start _ c u YfmE(proj1 Mc)eq_refl eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YfmC YDX _ d u YfmE(proj1 Md)eq_refl eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YzW ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvQ _ YJD ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Yne a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnI b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaF=Some(ValWord buf) /\YaK(w2n buf+64)(globals e)).
{ destruct(YbM _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcT3(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&_&_&_).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:Yj9(Ylb(w2n buf+64))u).
{ refine(YnV YFO e(w2n buf+64)Ce _ YfmB workspace_floor_writers Marks Writes Floor YfmE u T5 eq_refl).
intros q y args Visit Here;pose proof(YaS _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct End as(q&Q&Fit);unfold Yn in Hp;rewrite Hp in Q;injection Q as<-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yaj _ _ Closed _ _ _ _ Ce After(reached_trans _ _ _ _ _ _ T5 Visit)));exact Word.
Qed.
End QbKI.
Module QbKJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qae Qnr QG QY QJ SiteTracker QeN QU QE7 Q7X QQ QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIn Qlf Qau Qa7.
Import QbJB Qdu Qab QFK QpX.
Import Qel QbKG QbKH.
Theorem YfmH {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) ->lreach Ycy en Yj5 gate ->Ya gate(strlit "written")written ->exists ws,w2n ws+640<=w2n written/\forall p u,reached Yj5 gate p u ->FLOOKUP(globals u)Yh2=Some(ValWord ws).
Proof.
intros M Base Root Zero Path W.
destruct(YfmF start en gate written M Base Root Path W)as(pre&At&Ptr&Rest).
destruct(YfmD start pre YfmE M Base Zero eq_refl At)as(ws&Keep&top&H&Bound).
change(Yn pre top)in H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists ws;split;[exact(proj1 Bound)|intros p u R;exact(Keep p u(reached_trans _ _ _ _ _ _ Rest R))].
Qed.
End QbKJ.
Module QbKK.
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
Import QG QJ Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qd4 Qdn Qc4 QG Qb1Z QcB Qaq QaV QIm Qb1c Qb1e QoA Qb1h Q7q QbJp Qb1a Qb1b.
Theorem YfmI {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start Yk6 s ->Yj9(Ylb low)s ->reached Yk6 s(Yh guestFn_secp256k1_decompress_r)u ->exists b,Ya u(strlit "out")b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YJ _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U&Written&Decl&Parents&_).
destruct(Ygd YegB(fun _=>false)YegC Decl Parents Yk6 s u(Yh guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:YegD p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc3 _ _ _ _ _ Cs Site Mk)as In;change(YeI YegD Yk6)with[Yeg8]in In;destruct In as[<-|[]].
destruct(Yefn Yk6[]Yeg9 YegA(strlit "pr")96 Yeg8 Yeg8 start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b&Hb&L&H).
exists b;split;[exact(YegE st args ls rt b(YJ _ _ Cs _ _ Site)Hb Call Ent)|auto].
Qed.
Theorem YfmJ {F} k(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start Yk6 s ->Yj9(Ylb low)s ->reached Yk6 s(Yefw k)u ->exists b,Ya u(Yefo k)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U&Safe&Slot&Closed).
eapply(Yefn Yk6(Yefv k)(Yeft k)(Yefu k)(Yefo k)96(Yefs k)(Yefw k)start s u low U ltac:(destruct k;vm_compute;reflexivity)Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
Theorem YfmK {F}wide(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start Yk6 s ->Yj9(Ylb low)s ->reached Yk6 s(Yeg0 wide)u ->exists b,Ya u(Yeg1 wide)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YJ _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D&Parents&Sites).
destruct(Ygd(Yeg4 wide)(fun _=>false)(fun f=>bool_decide(f=Yeg2 wide))D Parents Yk6 s u(Yeg0 wide)Cs ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:Yeg5 wide p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[Yeg5];apply bool_decide_spec;reflexivity. }
pose proof(Yc3 _ _ _ _ _ Cs Site Mk)as In;assert(SitesHere:YeI(Yeg5 wide)Yk6=(if wide then[Yefw multiply_out]else[Yefw normalize_sum;Yefw normalize_out]))by(destruct wide;vm_compute;reflexivity);rewrite SitesHere in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(Yefw ?k)_=>destruct(YfmJ k start s st low C Root Floor Site)as(b&Hb&L&H);exists b;split;[exact(Yeg6 k st args ls rt b(YJ _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
Qed.
End QbKK.
Module QbKL.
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
Import QG QJ Qav Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qc4 QG QH8 QIm Qb1e QoA Qb1g Qb1h Qaa Qb1a.
Import Qex Qk5 QTB Qb1i QbJp SiteTracker QcT.
Definition YfmL:=Eval vm_compute in grow_preparation 20(source_callees Y45).
Definition YfmM f:=existsb(fun k=>bool_decide(k=f))YfmL.
Definition YfmN q:=YegJ emit_x q||YegJ emit_y q.
Example curve_emission_checks:forallb(YaG YfmN YfmM)(functions guestAst)=true/\ forallb(YaG(fun _=>false)YfmM)(functions guestAst)=true/\ excludes_site(fun _=>false)YfmM Y45=true/\ keeps_local(strlit "out")Y45&&nobind(strlit "out")Y45=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfmO {F}(start e u:state 64 F)low:code start=Yi ->reached QG.entry_call start Y45 e ->Yegg e(strlit "out")low 64 ->reached Y45 e YdN4 u ->Yegg u(strlit "out")low 32.
Proof.
intros C Root(b&B&Lo&Hi)At;pose proof(YJ _ _ C _ _ Root)as Ce.
destruct(Yegf emitter_stage start e u C Root At)as(k&st&args&ls&rt&K&Site&Call&Ent& ->).
destruct curve_emission_checks as(Marks&Closed&Calls&Safe).
destruct K as[<-|[<-|[]]].
all:assert(L:lreach Y45 e _ st)by(exact(YOy YfmN YfmM _ _ _ _ Marks Closed Calls Ce Site eq_refl)).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;rewrite(Yjk _ _ _ _ _ Safe L);exact B).
- exists b;split;[exact(YegY emit_x st args ls rt b(YJ _ _ Ce _ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(YegY emit_y st args ls rt b(YJ _ _ Ce _ _ Site)H Call Ent)|rewrite Yo by(pose proof(w2n_lt Yy);lia);lia].
Qed.
End QbKL.
Module QbKM.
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
Import QG QJ Qaf QN QT Qad QU Qac.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qdl Qc4 QQ QG QH8 Qaq QY QIm Qb1e QoA Qb1h Q7q QbJp Qb1a Qb1b.
Import QaS QbKK QbKL QJa Qb1d Qel Qeg Qayk QCb Qp6 Qex QqN QaU SiteTracker QE7.
Theorem YfmP {F}(start en u t:state 64 F)q xs b ls rt out cell ws:mapped start ->reached QG.entry_call start Yk6 en ->YaK(w2n cell+8)(globals en) ->w2n ws+640<=w2n cell ->(forall p z,reached Yk6 en p z ->FLOOKUP(globals z)Yh2=Some(ValWord ws)) ->lreach Yk6 en q u ->YN q(strlit "secp256k1_recover")xs ->QJ.entry_call u(strlit "secp256k1_recover")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros M Root Floor Ws Keep Lex Here Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ Root)as Ce;pose proof(Yda _ _ _ _ Ce Lex)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Enter as(vs&_&Look&_);rewrite Cu in Look;exfalso.
exact(YkB 24(strlit "secp256k1_recover")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:Yfkq point_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Yfks point_buffer en u q _ Ce Floor Lex Use)as(dst&Pt&Low&High).
assert(Fn:FLOOKUP Yi(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Y45,One)))by(vm_compute;reflexivity).
pose proof(in_map(fun es:list(exp 64)=>nth_error es 4)_ _(Yf0 _ _ _ _ _ _ Lex Here))as Arg.
change(In(nth_error xs 4)[Some(Var Local(strlit "pt"))])in Arg;destruct Arg as[Arg|[]].
destruct(Yds u _ _ b ls rt _ _ _ 4%nat _ _ Cu Enter Fn eq_refl(eq_sym Arg))as(z& -> &Z&Out).
change(Ya u(strlit "pt")z)in Z;change(Ya u(strlit "pt")dst)in Pt.
unfold Ya in Pt,Z;rewrite Pt in Z;injection Z as<-.
set(e:=set_locals ls(dec_clock u))in*.
pose proof(YTA _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here Enter _ _(reached_root _ _))as Curve.
pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
apply(YeRb e t cell rv(path_mapped _ _ _ _ M Full));[| |exact Run].
- intros f vs pc locals target_shape Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yh guestFn_fn_mul).
exact(YeSa start v z ws cell res M(reached_trans _ _ _ _ _ _ Full Site) (Keep _ _(reached_trans _ _ _ _ _ _ Curve Site))Ws Body).
- pose proof(w2n_lt Yy)as Fit;split;[|split;[|split]];intros st At.
+destruct(YfmI start en st _(proj1 M)Root Floor(reached_trans _ _ _ _ _ _ Curve At))as(p&P&L&H);exists p;split;[exact P|lia].
+pose proof(reached_trans _ _ _ _ _ _ Curve At)as Path.
destruct(YfmK true start en st _(proj1 M)Root Floor Path)as(p&P&L&H).
destruct(YpF(Yeg4 true)Yk6 en st mul2(w2n cell+8)multiplication_entry_observed Ce(proj1 alloc_floor_checks)Floor Path ltac:(vm_compute;reflexivity))as(hp&Hp&Gap&Cap).
exists hp,p;repeat split;try assumption;lia.
+destruct(YfmK false start en st _(proj1 M)Root Floor(reached_trans _ _ _ _ _ _ Curve At))as(p&P&L&H);exists p;split;[exact P|lia].
+destruct(YfmO start e st(w2n cell+8)(proj1 M)Full(ex_intro _ dst(conj Out(conj Low High)))At)as(p&P&L&H).
exists p;split;[exact P|lia].
Qed.
End QbKM.
Module QbKN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxe Qae Qnr QG QY Qaf QJ Qaq SiteTracker QeN QU Qch QE7 Q7X QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIn Qlf Qau Qa7.
Import QbJB Qdu Qab QFK QpX QbJI Qel QbKJ QbKM QbJq QbKA QbKB QbKC QbKD QbKF Qan QaS QCb Q7q.
Import QbKH.
Theorem YfmQ {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->lreach Ycy en Yj5 gate ->Ya gate(strlit "written")written ->w2n YG<=w2n written.
Proof.
intros M Base Root Path W.
destruct(YfmF start en gate written M Base Root Path W)as(pre&At&Ptr&_).
destruct(proj1(Yfky start pre YfmE M Base eq_refl At))as(top&H&Bound).
change(Yn pre top)in H;unfold Yn in Ptr,H;rewrite Ptr in H;now injection H as<-.
Qed.
Theorem YfmR {F}(start en gate:state 64 F)site xs written second:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->lreach Ycy en Yj5 gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yh2=Some(ValWord(n2w 0)) ->YN site(strlit "recover_authority")xs ->Yfiw Yj5 gate site xs written second.
Proof.
intros M Base Root Prefix W Zero Here u b ls rt out t hp Path Enter Pair H Run Good cell Low High.
pose proof(YfmQ _ _ _ _ M Base Root Prefix W)as Above.
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _(Yqu _ _ _ _ _ _ Prefix Path)))as At.
destruct(YfmH start en gate written M Base Root Zero Prefix W)as(ws&Before&Keep).
pose proof(entry_body _ _ _ _ _ _(YJ _ _(proj1 M)_ _ At)Enter)as Id.
change(b=Yk6)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _ At).
assert(Floor:YaK(w2n cell+8)(globals e)).
{ exists hp;split;[exact H|split;[exact High|]].
destruct Pair as(h&a&d&Ptr&_&Cap&_);unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr as<-. }
pose proof(YTA _ _ _ _ _ _ _ _ _ At Here Enter _ _(reached_root _ _))as Full.
eapply(Yfm2 start e cell M Base Full Floor ltac:(lia)).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+exact(Yfm4 e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
*exact(Yfm6 e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
*destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(Yfm8 e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++exact(YfmA e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++assert(Id:f=strlit "secp256k1_recover").
{ unfold Yfm1 in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;refine(YfmP start e pre fin q args body loc ret rr cell ws M Full Floor ltac:(lia)_ Lex Call Entry Eval Flow).
intros p z R;apply(Keep p z);exact(YTA _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Path)Here Enter _ _ R).
- exact Run.
- destruct out as[r|];[exact Good|contradiction].
Qed.
End QbKN.
Module QbKO.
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
Import QT QN QJ Qaf Qaq QhK Qav QcB Qw6 QG QY QQ QU Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGf QRo ProtectedGlobal Qdn Qc4 Qd4.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Import Qagm QbKI QbKH QbIO Qoo Q6q QeP Qaeb QaU.
Lemma YfmS {F}(en s:state 64 F)p args:code en=Yi ->reached query en p s ->YN p(strlit "key_to_nibbles")args ->args=YboS.
Proof.
intros C At Here;pose proof(YaS YboT YdTq(proj1 Qagm.lookup_nibble_arguments)query en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YboT]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YQu)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Theorem YfmT {F}(en u t:state 64 F)buf ret:code en=Yi ->w2n buf+64<=dimword 64 -> (forall p v,reached query en p v ->FLOOKUP(globals v)YQu=Some(ValWord buf)) ->reached query en nib u ->evaluate(nib,u)=(Some(panSem.Return ret),t) ->forall a,w2n buf+64<=w2n a ->memory t a=memory u a.
Proof.
intros C Fit Ready At Run.
destruct deploy_nibble_origin as(Decl&Parents&Mark).
destruct(Ygd YdIR(fun _=>false)YdIS Decl Parents query en u nib C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;pose proof(YfmS en caller site args C Visit Here)as ->.
pose proof(Ready _ _ Visit)as Buffer.
destruct Enter as(vs&A&L&Tick).
change(FLOOKUP(globals caller)YQu=Some(ValWord buf))in Buffer.
cbn[YboS extra.OPT_MMAP eval]in A;rewrite Buffer in A;destruct(FLOOKUP(locals caller)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YaGP entry t buf(n2w 32)ret eq_refl eq_refl ltac:(change(36<18446744073709551616);lia)ltac:(change(w2n buf+64<=dimword 64);lia)Run)as(_&Keep)end.
intros a Cell;apply Keep;right;exact Cell.
Qed.
Definition YfmU(f:funname):=bool_decide(f=strlit "decode_account_from_leaf")||bool_decide(f=strlit "keccak256").
Definition YfmV(f:funname):=YfmU f||YdIS f.
Example witness_mutations_checked:checked_frame_control YdIc(frame_call YfmV 10)Ywv=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfmW {F}(en t:state 64 F)cell buf out:code en=Yi ->w2n buf+64<=w2n cell -> (forall p v,reached Ywv en p v ->FLOOKUP(globals v)YQu=Some(ValWord buf)) ->Yx5 Ywv en(fun v=>holds(Yi6 cell(memory en cell))(memory v))YfmU ->evaluate(Ywv,en)=(out,t) ->Yah out ->memory t cell=memory en cell.
Proof.
intros C Bound Nib Writers Run Good;destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(YdIf Ywv en(Yi6 cell(memory en cell))YfmV 10 Ywv C _ witness_mutations_checked en t rv(reached_root _ _)Run eq_refl).
intros f vs b ls rt Leaf L u z ret At E Live;apply Bool.orb_true_iff in Leaf as[W|N].
+exact(Writers f vs b ls rt W L u z ret At E Live).
+apply bool_decide_spec in N;subst f.
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);rewrite(YfmT en u z buf ret C ltac:(pose proof(w2n_lt cell);lia)Nib At E cell Bound);exact Live.
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCx(strlit "EvmErr")err(Ywv,en)t Run)as(label&e&u&At& -> &_).
pose proof(YaS Y8o Ypr dispatch_nonfee_closed Ywv en(Raise(strlit "EvmErr")e)u C ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
Import QbIf QbJq QbKN Qdn Qd4 QaY SiteTracker Qxe QbIn.
Definition YfmX {F}(en:state 64 F)cell:=Yx5 Ywv en(fun v=>holds(Yi6 cell(memory en cell))(memory v)) (fun f=>bool_decide(f=strlit "decode_account_from_leaf")).
Theorem initialized_witness_word {F}(start parent gate en t:state 64 F)written cell out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->lreach Ycy parent Yj5 gate ->Ya gate(strlit "written")written ->reached Yj5 gate Ywv en ->w2n written<=w2n cell ->Yj9(Ylb(w2n cell+8))en ->YfmX en cell ->evaluate(Ywv,en)=(out,t) ->Yah out ->memory t cell=memory en cell.
Proof.
intros M Base Root Prefix W At Low Floor Decoder Run Flow.
destruct(YfmF start parent gate written M Base Root Prefix W)as(pre&Alloc&Ptr&Rest).
destruct(YfmG start pre written M Base Alloc Ptr)as(buf&Buf&Nib).
pose proof(reached_trans _ _ _ _ _ _ Rest At)as Query.
pose proof(reached_trans _ _ _ _ _ _ Alloc Query)as All.
pose proof(YJ _ _(proj1 M)_ _ All)as C.
refine(YfmW en t cell buf out C ltac:(lia) (fun p u Visit=>Nib _ _(reached_trans _ _ _ _ _ _ Query Visit))_ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(Yfgh en u z(w2n cell+8)ret C Floor _ Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|pose proof(YfmQ _ _ _ _ M Base Root Prefix W);lia|intros v P;exact(proj2(Yfky start v QC4.YLh M Base eq_refl(reached_trans _ _ _ _ _ _ All P)))].
Qed.
End QbKO.
Module QbKP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ QY QbN QaV QcB Qav QBp Qax Qae Qad QU Qc4 QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QFN Qdl Qdn Qd4 QeZ.
Lemma YfmY {F} root mark parent(start wrapper u:state 64 F)q:YqB mark parent ->excludes_site(Yij mark(Yjr mark))(fun _=>true)root=true ->mark root=false ->reached QG.entry_call start root wrapper ->code start=Yi ->reached root wrapper q u ->mark q=true ->exists x,reached root wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Source C At Mark.
destruct(Ygd mark _ _ D P root wrapper u q(YJ _ _ C _ _ Source)Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Source Visit)Here)as I.
rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YfmZ {F} root(start wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=Ycuh name n seq in YqB mark seq ->YqB seqmark bind ->excludes_site(Yij mark(Yjr mark))(fun _=>true)root=true ->excludes_site(Yij seqmark(Yjr seqmark))(fun _=>true)root=true ->mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaG allocmark Qc4.writer_family)(functions guestAst)=true) ->reached QG.entry_call start root wrapper ->YDZ root=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code start=Yi ->Yj9(Ylb floor)wrapper ->reached root wrapper call caller ->exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table Source FloorCheck Neq Diff Fit Cs Floor At.
pose proof(YJ _ _ Cs _ _ Source)as C.
destruct(YfmY root mark seq start wrapper caller call Parent Ex Off Source Cs At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(YfmY root seqmark bind start wrapper mid seq Grand Gex Goff Source Cs Visit Ghit)as(en&Alloc&Step).
destruct(YpF allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YJ _ _ C _ _ Alloc)as Ce.
unfold bind,Ycuh in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yex in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(YdU st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Import QbIO Qagx QF4 QB9 QFY QaMp QbK QaP QGH.
Theorem Yfma {F}(start en caller:state 64 F)low:code start=Yi ->reached QG.entry_call start Ywv en ->Yj9(Ylb low)en ->reached Ywv en YwC caller ->exists dst,Ya caller(strlit "a")dst/\ low<=w2n dst/\ w2n dst+56<=w2n Yy.
Proof.
intros C Source Floor Path;apply(YfmZ Ywv start en caller low YwC decode_tail(strlit "a")56 YIj YcNo YcNp);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|assumption|reflexivity|vm_compute;discriminate].
Qed.
Import QbKO Qas Qyp QaMp QB9 QGH Qaq Qad Qx4.
Theorem Yfmb {F}(start en:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase -> (forall k,List.In k YAP ->Yil start k) ->reached QG.entry_call start Ywv en ->Yj9(Ylb(w2n cell+8))en -> (forall v,reached Ywv en YwC v ->Y7 v) ->YfmX en cell.
Proof.
intros M B Constants Source Floor Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof(YJ _ _(proj1 M)_ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl&Parents&Mark).
destruct(Ygd YdIM(fun _=>false)YdIN Decl Parents Ywv en u decoder_body C eq_refl eq_refl At Mark)as(site&v&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Source Visit)as All.
assert(Mat:YIj site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybox _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
destruct(Yfma start en v _(proj1 M)Source Floor Visit)as(out&A&Low&End).
pose proof(YdUi v args _ ls rt out(YJ _ _ C _ _ Visit)A Here Enter)as Out.
pose proof(Arena v Visit)as Arenas.
destruct Arenas as(h&f&sc&P&O).
destruct(YpF YIj Ywv en v YwC _ decoder_call_allocations C ltac:(vm_compute;reflexivity)Floor Visit eq_refl)as(hp&Heap&Old&Hi).
pose proof(proj1 P)as Ph;rewrite Heap in Ph;injection Ph as<-.
refine(Ycuv start v t YwC args decoder_body ls rt ret cell out M B All Here Enter Constants Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ E).
exists hp,f,sc;split;[exact P|split;[exact O|lia]].
Qed.
End QbKP.
Module QbKQ.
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
Import QhK Qw6 Qbb QaP.
Import QGf ProtectedGlobal.
Import Qagm QbIO Q6q QaU.
Import QbIf QaY Qan SiteTracker Qxe.
Import QT QN QJ QC4 Qc4 Qdn Qd4.
Import alignment.
Import QaY Qcm Qan QhK QaP QEB Qagx Qagm QbKO QbIf QC4.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Open Scope N_scope.
  Theorem Yfmc {F}(en t:state 64 F)cell buf out:code en=Yi ->w2n buf+64<=w2n cell ->w2n YG<=w2n cell -> (forall p v,reached Ywv en p v ->FLOOKUP(globals v)YQu=Some(ValWord buf)) ->Yj9(Ylb(w2n cell+8))en -> (forall v,reached query en YLh v ->Yb5 v Yc2 Yc1 YG) ->YfmX en cell ->evaluate(Ywv,en)=(out,t) ->Yah out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Nib Floor Lay Decoder Run Flow.
refine(YfmW en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(Yfgh en u z(w2n cell+8)ret C Floor Lay Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|lia].
Qed.
End QbKQ.
Module QbKR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QY QlT QYq QcP Qdj Qav Qke QiY Qaq QYK QaEu Qfx Qaj.
Open Scope N_scope.
  Definition Yfmd(p:prog 64):bool:=match p with|panLang.Call _ f _=>bool_decide(f=strlit "ws_get_account_optional") |DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional") |_=>false end.
Example witness_call_outside_arena_writers:forallb(YaG Yfmd YmP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yfme {F}(en st:state 64 F)cap q:code en=Yi ->Yek cap(globals en) ->reached Ya0 en q st ->Yfmd q=true ->Yek cap(globals st).
Proof.
intros Code Init To Mq.
assert(Prior:YbqB en cap 0).
{ intros u sh tail At _;exact(YbqI en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached Ya0 en p s -> (Yq2 p/\Yek cap(globals s)) \/excludes_site Yfmd YmP p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YJ _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLP _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbqG en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeL Yfmd YmP witness_call_outside_arena_writers _ _ _ _ _ _ C Enter(YbLR f In)).
+right;exact(YBS Yfmd YmP witness_call_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaS _ _ witness_call_outside_arena_writers _ st _ st(YJ _ _ Code _ _ To)Bad(reached_root _ _))as E.
rewrite Mq in E;discriminate E.
Qed.
  Theorem Yfmf {F}(start after depth st:state 64 F)frame q:code start=Yi ->reached QG.entry_call start Ya0 depth ->Yx depth=Yx after ->opened_child_layout after frame ->reached Ya0 depth q st ->Yfmd q=true ->exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame.
Proof.
intros C At Eq(_&_&r&Cr&Gap)To Mq.
destruct(YF6 start depth C At)as(_&rec&Name&Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as<-.
destruct(Yfme depth st _ q(YJ _ _ C _ _ At)Order To Mq)as(fp&sp&Fp&Sp&Range).
exists sp;split;[exact Sp|lia].
Qed.
Import Parameters.
Import QT QN QJ Qaf QG QQ QY QbN QaV QcB Qav QC4 QBp Qad QU Qc4 QbG Qdn Qd4.
Import alignment.
Import extra.
Import Qaq Qx4 QaY QCG QeT Qf7 Qcm Qan QhK QaP QF1 QEB Qagx Qagm QbIf QC4.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
  Theorem Yfmg {F}(en u t:state 64 F)(low:N)ret:code en=Yi ->Yj9(Ylb low)en -> (forall v,reached query en YLh v ->Yb5 v Yc2 Yc1 YG) ->reached query en hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n Yy<=w2n a ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Ygd YdIP(fun _=>false)YdIQ Decl Parents query en u hash_body C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply YdTw in Mat;subst site;cbn[YN]in Here;destruct Here as[_<-].
destruct(Yfgg en caller _ C Initial Visit)as(dst&Out&Low&End).
destruct(Layout _ Visit)as(St&Pad&As_&Ap&Rs&Rp).
destruct Enter as(vs&A&L&Tick).
change(extra.OPT_MMAP(eval caller)YbpH=Some vs)in A;cbn[YbpH extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
intros a Floor Pos;pose proof(w2n_lt a)as HLa.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybmo entry t Yc2 Yc1 dst 20 ret(YJ _ _ C _ _ Visit)St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia)As_ Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yy);lia)Run(Yi6 a(memory entry a)))end.
- unfold YyR,Yiy,Yn5;cbn[Yi6 cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Import QT QN QJ Qaf QG QQ QY QbN QaV QcB Qav QC4 QBp Qad QU Qc4 QbG Qdn Qd4.
Import panSem.
Import Qad QN QU QQ QT QJ.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qaj Qa6 Qf1 QaN Qas Qva QG.
Import Qke.
Import QN QJ Qaf ProtectedGlobal.
Import Qaq Qav QY Qad Qan Qcm QbN QaV Qx4 QhK QC4 QCG QeT Qf7 QaP QaY QaU.
Import list.
Import QT QN QJ Qaf Qaq QhK Qav QcB Qw6 QG QY QQ QU Qbb QaP Qad QbK QBp QbG QB9 Qyp Qgq Qx4 QWs QaI Qas.
Import SourceSemantics.
Import Qas QaU QY.
Import Qgq QN QT QJ QG QQ QaT Qad Qab QU Qh8 Qhl QaX QWs Qdu Qaq Qaf Qaj QaCl QhK QbJ Qc4 QaI Qw6.
Import Base.
Import Qav QQ QG QJ Qaf QN QT QY Qas Qad Qan QC4.
Import ffi.
Import QyQ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab QaI Qaf QG Qaq QaU QbN QhK Qdu Qao Qdj Qav QY QbK.
Import SourceSemantics Parameters.
Import Qw6 QFK Qxe QWs Qhl QaMp Qyp QaMw QaMq QaP QbG QgU QaN QBp Qav.
Import words alignment.
Import QN Qad QQ QJ QG QY QaV Qx4 QhK Qav Qaq Qaf QT QbN QU Qke Qaqz QBp.
Lemma Yfmh {F} mark parent(wrapper u:state 64 F)q:YqB mark parent ->excludes_site(Yij mark(Yjr mark))(fun _=>true)Ydy5=true ->mark Ydy5=false ->collect_sites(Yjr mark)Ydy5=[parent] ->code wrapper=Yi ->reached Ydy5 wrapper q u ->mark q=true ->exists x,reached Ydy5 wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygd mark _ _ D P Ydy5 wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C Visit Here)as I.
unfold YeI in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbN3(Yjr mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[<-|[]]];exists x;auto.
Qed.
Example ws_decode_parent_checks:excludes_site(Yij YIj(Yjr YIj))(fun _=>true)Ydy5=true/\ YIj Ydy5=false/\collect_sites(Yjr YIj)Ydy5=[YcNm].
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma Yfmi {F}(e u:state 64 F):code e=Yi ->reached Ydy5 e YwC u ->FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals e)(strlit "scratch_ptr").
Proof.
intros C At.
destruct ws_decode_parent_checks as(Good&Off&Empty).
destruct(Yfmh YIj YcNm e u YwC(proj1 decode_sources)Good Off Empty C At eq_refl)as(m&Visit&Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
exact(Ydy2 _ _ _(proj1 predecode_key_checks)_ _ _ _(YV2 _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks)e m YcNm C Visit eq_refl)C(proj2 predecode_key_checks)).
Qed.
Import QbIO Qagx QbK Q5h QbKO QB9 QGH QC4 QBp QaMp Qx4 QaP QQ QWs Qaqz Qaf Qgq Qaq QJ QY QN QaU QG Qar0 Qad QaMq QaMw Qyp Qas.
  Theorem witness_decoder_high {F}(start en:state 64 F)cell(sp:word 64):mapped start ->base_addr start=n2w sourceBase -> (forall k,List.In k YAP ->Yil start k) ->reached QG.entry_call start Ywv en ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n cell ->scratchStart<=w2n cell -> (forall v,reached Ywv en YwC v ->Y7 v) ->YfmX en cell.
Proof.
intros M B Constants Source Sp Cap Start Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof(YJ _ _(proj1 M)_ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl&Parents&Mark).
destruct(Ygd YdIM(fun _=>false)YdIN Decl Parents Ywv en u decoder_body C eq_refl eq_refl At Mark)as(site&v&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Source Visit)as All.
assert(Mat:YIj site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybox _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
assert(Lane:=YcP3 start v YwC args _ ls rt M B All Here Enter).
destruct(Arena v Visit)as(h&fp&sc&P&O).
assert(Room:YcOQ(set_locals ls(dec_clock v))cell).
{ apply(YcOR v);[reflexivity|].
exists h,fp,sc;split;[exact P|split;[exact O|]].
pose proof(proj2(proj2 P))as S;rewrite(Yfmi en v C Visit),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcOP(set_locals ls(dec_clock v))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
exact(YcOa start v field_state YwC args _ ls rt i e val(proj1 M)Constants All Here Enter Seen Read). }
exact(YcOS start v t YwC args decoder_body ls rt _ cell M B All Here Enter Start Room Fields E I).
Qed.
Import QbKQ.
  Theorem Yfmj {F}(en t:state 64 F)cell buf out(low:N):code en=Yi ->w2n buf+64<=w2n cell ->w2n YG<=w2n cell ->w2n Yy<=w2n cell -> (forall p v,reached Ywv en p v ->FLOOKUP(globals v)YQu=Some(ValWord buf)) ->Yj9(Ylb low)en -> (forall v,reached query en YLh v ->Yb5 v Yc2 Yc1 YG) ->YfmX en cell ->evaluate(Ywv,en)=(out,t) ->Yah out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Hl Nib Floor Lay Decoder Run Flow.
refine(YfmW en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[exact(Yfmg en u z low ret C Floor Lay Visit E cell Sp Hl)|exact Live].
Qed.
End QbKR.
Module QNI.
Import QbL Qcz Qhx QZ Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcF QjV Qbs Qee QawM QawN QaG Qcf QaN QjN QY Qab QaW QJ QG QQ QN QT Qah Qae Qai QbK Qao QaI Qbj Qba Qac Qhz Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yfmk {F}(en:state 64 F)child:=YE en child/\YH child/\empty_word en/\ exists rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Definition Yfml {F}(s t:state 64 F):=globals t=globals s/\forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a.
Theorem Yfmm input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YE s child ->let registered:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in registered s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch en mid rv head last out,reached prepared s Yce launch/\ reached Yce launch(Yh guestFn_frame_start)en/\Yl en=Yl launch/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Yce launch driver head/\Yl head=Yl mid/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\lower<=clock last/\Yl t=Yl last/\ (exists hp,table_heap_frame s launch hp hp/\Yfml s launch) /\registered en/\(forall b len a,owns b len ->YA b len a ->memory en a=memory s a) /\ Yj en child 112=Yj s child 112/\Yfmk en child/\ (Yko en child ->registered head/\forall b len a,owns b len ->YA b len a ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev registered Init Owned Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yg9 _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(Ykm _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeFA input ctxt s0 k lower s launch D U P At ltac:(lia)Path)as(Names&Keep).
assert(Active:YE launch child)by(unfold YE;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Root.
destruct(YeFB input ctxt s0 k lower launch launched child D U P Root ltac:(lia)Active Actual)as(en&mid&rv&head&last&out&Entry&In&InitRun&Head&HeadFrame&Drive&End&_).
pose proof(YaP _ _ _ _ Head)as TDrive;rewrite Actual,Drive in TDrive;cbn[snd]in TDrive.
pose proof(proj1 Init)as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(Hp:Yn launch hp)by(unfold Yn;now rewrite Names).
assert(HF:table_heap_frame s launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
- exact(YbJ _ _ _ _ Visit).
- exact(Qbj.reached_byte_order _ _ _ _ Visit).
- intros a Bound;apply Keep;change(w2n hp<=scratchStart)in High;lia. }
assert(Reg:registered launch).
{ refine(Yhp s launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Init Owned Room HF _ _);now rewrite Names. }
assert(RegEn:registered en)by(exact(Ygs launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ In Reg)).
assert(W:forall b len a,owns b len ->YA b len a ->memory en a=memory s a).
{ intros b len a Region[_ Small];pose proof(proj2(proj2(Fits b len Region)));transitivity(memory launch a);[exact(f_equal(fun z=>memory z a)In)|].
exact(table_older_words _ _ _ _ HF a ltac:(lia)). }
assert(Cells:Yfml s launch).
{ split;[exact Names|]. intros rec Cur a Away.
destruct(YfM _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YV0 s atmark rec(proj1 Ms)Cur Prefix)as(_&Words).
rewrite<-(f_equal fst Data:memory atmark=memory launch);exact(Words a Away). }
exists launch,en,mid,rv,head,last,out;split;[exact Visit|split;[exact Entry|split;[exact In|split;[exact InitRun|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[lia|split;[exact(eq_trans Frame End)|split;[exact(ex_intro _ hp(conj HF Cells))|split;[exact RegEn|split;[exact W|]]]]]]]]]]]].
destruct(YYg input ctxt s0 k lower launch child D U P Root ltac:(lia)Active)as(rec&Fr&Cur&Floor&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root Entry)as RootEn.
pose proof(YeQ input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
assert(EvEn:YE en child)by(change(YE(Yl en)child);now rewrite In).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(Yl en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(CurS:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite<-Names).
split.
{ destruct(YfM _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YV0 _ _ _(proj1 Ms)CurS Prefix)as(_&Kept).
transitivity(Yj launch child 112);[exact(f_equal(fun z=>Yj z child 112)In)|].
pose proof(f_equal fst Data:memory atmark=memory launch)as Mem;unfold Yj;rewrite<-Mem;apply Kept.
intro Bad;apply(f_equal w2n)in Bad.
assert(Fit:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
rewrite !Yo in Bad by lia;lia. }
split;[exact(conj EvEn(conj Fr(conj Empty(ex_intro _ rec(conj CurEn(conj Floor Gap))))))|intro Quiet].
destruct(YemB en mid child rec rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M RootEn)Empty EvEn CurEn Fr Floor Gap Quiet RegEn Owned Room InitRun)as(RegMid&Words).
split;[exact(Ygs mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HeadFrame RegMid)|].
intros b len a Region Small;transitivity(memory mid a);[exact(f_equal(fun z=>memory z a)HeadFrame)|].
exact(eq_trans(Words b len a Region Small)(W b len a Region Small)).
Qed.
End QNI.
Module QbV.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qak Qol Qc0 QaD Qaz Qdk Qai.
Open Scope N_scope.
Lemma Yfmn {F}(en t:state 64 F)rv:evaluate(Yag,en)=(Some(panSem.Return rv),t) ->clock t<clock en.
Proof.
intros Run;change Yag with(Seq Qc0.fresh_tx_call(Ydm false))in Run.
destruct(YaE Qc0.fresh_tx_call(Ydm false)en t rv eq_refl Run)as(mid&Fresh&Rest).
pose proof(evaluate_clock _ _ _ _ Rest)as Later.
pose proof(Ykw _ _ _ _ Fresh)as Positive.
destruct(YbM _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&val&z&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock t<=clock z)in Later;lia.
Qed.
Lemma Ycn {F} root(start:state 64 F)lower:YC root start lower ->YB root start lower ->YC root start(lower+1) /\ YB root start(lower+1).
Proof.
intros U P;split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia)A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia)X Y).
Qed.
End QbV.
Module QbKS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ Qfp Qek Qfx QaI QavX QjA QjV QaQ Qj2 QaC QbS Qat Qg2 Qae QZ Qac Qbs Qai QbV Qah QT QU QaT Qau QbA Qbi QlZ QcF.
Open Scope N_scope.
Lemma Yfmo {F}(s:state 64 F)bs tx msg fence first owns:YZ s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->exists tab,Yj s msg i=Word tab/\w2n tab+88<=scratchStart.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&_&_&_&_&Warm&Group&_)i I.
assert(Row:exists row,List.In row message_access_rows/\record_offset row=i).
{ destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]. }
destruct Row as(row&R& <-);destruct(Ybo _ _ _ _ _ Warm R)as(pre&item&post&Eq& ((Dom&Field) &_)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group item Member)as((Base&Width&Stride&Live) &_).
pose proof(YcF s hp _ _ _ _ Live Base Stride(Yq item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
exists(Yq item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydk bo arr)).
End RegisteredTail.
Theorem Yfmp input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Ycl en msg packet ->reached QG.entry_call start Ycl en ->evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall hp,Yn en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en -> (forall after last hp,reached Ycl en YaA after ->table_heap_frame en after hp hp -> (forall key,List.In key YeDt ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmR after frame ->Yj after frame 112=panSem.Word msg ->Ydq after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a) ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Name MsgEnd Span Before(Group&Catalog)Tail.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycn _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YeDu input ctxt s0 k lower en mid frame msg hp D U' P' Root Name ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower YaA after msg packet).
{ destruct Origin as(site&ls&ret&R&E&V&T&Local&Heap&To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(Yhp en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
destruct(Tail after last hp Visit Frame Keys OriginAfter(reached_trans _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Yfmo en bs tx msg fence first owns Group))MsgEnd Span After)as(Result&Keep).
split;[exact(Ygs last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Result)|].
intros a W;transitivity(memory last a);[exact(f_equal(fun z=>memory z a)Exit)|rewrite(Keep a W);apply(table_older_words _ _ _ _ Frame)].
exact(Before hp Ptr a W).
Qed.
Theorem Yfmq input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Ycl en msg packet ->reached QG.entry_call start Ycl en ->evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall hp,Yn en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en -> (forall after last hp,table_heap_frame en after hp hp -> (forall key,List.In key YeDt ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmR after frame ->Yj after frame 112=panSem.Word msg ->Ydq after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a) ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Name End Span Before Init Tail.
refine(Yfmp input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Name End Span Before Init _).
intros after last hp _;exact(Tail after last hp).
Qed.
End QbKS.
Module QbKT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaN Q9e QN QT QaI Qfx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa1.
Lemma Yfmr {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\Yl t=Yl u.
Proof.
intros At E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&X&B&Exit).
destruct(YbNY _ _ _ _ _ _ _ _ _ At E)as(y&z&Y&R&Call&_).
rewrite X in Y;injection Y as<-;rewrite B in Call;injection Call as<-.
exists x,u;split;[exact X|split;[exact R|split;[exact B|rewrite Exit;reflexivity]]].
Qed.
End QbKT.
Module QbKU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaN QN QT Qdj QaI Qfx QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfx QbJ Qa7 Qau.
Lemma Yfms {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YKu,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yl en=Yl s/\ reached YKu s Ya0 en/\ evaluate(Ya0,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\ Yl handler=Yl failed/\(forall key,key<>strlit "perr" ->FLOOKUP(locals handler)key=FLOOKUP(locals s)key) /\ reached YKu s YkN handler/\ evaluate(YkN,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YKu in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya0,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]Ya0 ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(Ya0,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End QbKU.
Module QRb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaN QN QT Qdj QaI Qfx Qaj Qaf Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qfn QbKT QFg QZ Qfx QbJ QU Qa7 Qau Qec QEK Qfp QZ2 QkV.
Lemma Yfmt {F}(s t:state 64 F)ret msg:Ya s(strlit "msg")msg ->code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->exists caller last,reached preparation s YKu caller/\Yl caller=Yl s/\YBb caller/\Ya caller(strlit "msg")msg/\(exists bank,Ya caller(strlit "prep_reservoir")bank/\Yj s msg 48=Word bank) /\ evaluate(YKu,caller)=(Some(panSem.Return ret),last) /\ Yl t=Yl last.
Proof.
intros Nm C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s Yb9y)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run Yb9y Y8H panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Y8H s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E&M&Clock).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yb9v,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
pose proof E as Bound.
destruct(Yfmr _ _ _ _ _ _ _ _ _ R E)as(loaded&u&LoadedValue&R1&B&Mu).
destruct(Yfmr _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&_&R2&H&Mz).
assert(Shape:shape_of loaded=One).
{ unfold YbA1 in Bound.
rewrite evaluate_eqn in Bound;cbn[evaluate_body]in Bound;rewrite LoadedValue in Bound;lazymatch type of Bound with context[if bool_decide ?cond then _ else _]=>destruct(bool_decide cond)eqn:Sh end;[apply bool_decide_spec in Sh;symmetry;exact Sh|discriminate Bound]. }
destruct(YfC loaded Shape)as[bank ->].
destruct(YMu _(strlit "msg")48 bank LoadedValue)as(base&Named&Saved).
assert(Id:base=msg).
{ unfold Ya in Named,Nm;cbn[set_var set_locals dec_clock locals]in Named;rewrite FLOOKUP_UPDATE in Named;change(FLOOKUP(locals s)(strlit "msg")=Some(ValWord base))in Named;rewrite Nm in Named;now injection Named. }
subst base.
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[|split;[|split;[exact H|congruence]]]]]].
all:unfold YBb,Ya in*;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;auto;try exact(eq_sym J).
all:exists bank;split;[reflexivity|exact Saved].
Qed.
Import QbKU.
Definition Yfmu {F}(s handler:state 64 F)msg:=exists bank,Ya handler(strlit "prep_reservoir")bank/\Yj s msg 48=Word bank.
Lemma Yfmv {F}(s t:state 64 F)ret msg:code s=Yi ->Ya s(strlit "msg")msg ->evaluate(YaA,s)=(Some(panSem.Return ret),t) ->YCV false s s t ret \/exists raised depth finish val,reached YaA s preparation s/\ reached preparation s Ya0 depth/\Yx depth=Yx s/\ evaluate(Ya0,depth)=(YdK raised val,finish) /\ (if raised then exists h last,reached YaA s YkN h/\Yl h=Yl finish/\ evaluate(YkN,h)=(Some(panSem.Return ret),last) /\Yl t=Yl last/\ FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\Yfmu s h msg/\ (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->YBb h)else Yd6H false s finish t ret).
Proof.
intros C Msg Run;destruct(Yd7e s t ret C Run)as[Skip|([] &d&fail&v&Prep&To&Eq&Body&Result&Outcome)].
- now left.
- destruct(Yfmt s t ret msg Msg C(Outcome eq_refl))as(caller&last&At&Frame&Snap&Named& (bank&Name&Cell) &Catch&End).
destruct(Yfms caller last ret(YJ _ _ C _ _ At)Catch)as(depth&finish&exn&h&Entry&In&Throw&H&Loc&Handler&Back).
right;exists true,depth,finish,exn;split;[exact Prep|split;[exact(reached_trans _ _ _ _ _ _ At In)|]].
assert(Fr:Yl depth=Yl s)by congruence.
split;[change(Yx(Yl depth)=Yx s);rewrite Fr;reflexivity|split;[exact Throw|]].
exists h,last;split;[exact(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ At Handler))|].
split;[exact H|split;[exact Back|split;[exact End|split]]].
+unfold Ya in Msg,Named;rewrite Loc by discriminate;congruence.
+split;[exists bank;split;[unfold Ya;rewrite Loc by discriminate;exact Name|exact Cell]|].
intro Kept;unfold YBb in*;rewrite Loc by discriminate;rewrite Snap, (f_equal(@globals _ _)H:globals h=globals finish),Kept,(f_equal(@globals _ _)Frame:globals caller=globals s);reflexivity.
- right;exists false,d,fail,v;exact(conj Prep(conj To(conj Eq(conj Body Result)))).
Qed.
End QRb.
Module QbKV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qao QQ QN QT Qhj QbL QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee Qab Qf0 QCd QfX Qaj QbFq Q2c.
Theorem Yfmw {F}(s t:state 64 F)ev rec ret:mapped s ->empty_word s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y2l s ev(w2n rec+104) ->Yko s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Y2l t ev(w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Q Run.
destruct(Yays _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
apply(Yf6l last t ev _(f_equal fst End)).
enough(B:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Y2l before ev(w2n rec+104))by(exact(YfZQ before last ev rec ret Fr(proj1 B)(proj2 B)Tail)).
destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8L s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Data.
split;[rewrite(f_equal snd Data:globals before=globals s);exact Cur|exact(Yf6l s before ev _(f_equal fst Data)Live)].
- destruct(Yh5 handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yd8L s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Es:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal snd Data:globals st=globals s);exact Ev).
assert(Cs:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Data:globals st=globals s);exact Cur).
assert(Em:empty_word st)by(unfold empty_word;rewrite(f_equal snd Data:globals st=globals s);exact Empty).
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YMp st u ev rec rv(proj1 Mst)Es Cs Hand)))|].
exact(Yf6l u before ev _(f_equal memory Res) (YfZP st u ev rec err rv Mst Em Fr Es Cs(Yf6l s st ev _(f_equal fst Data)Live)Loc Hand)).
Qed.
End QbKV.
Module QOH.
Import Qf0 QkA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcF QjV QNI QFg QbKS QjA QaC QbS Qat Qg2 Qar Qfx Qek QlZ Qbs Qae QZ QhF QkV Qee QaG QaN Qdj QY Qab Qaj QaW QJ QG QQ QN QT Qac QaI Qfp QU Qah Qai Qbj Qba QbV ProtectedGlobal Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Y51 {F}(after:state 64 F)(p:prog 64)(en:state 64 F)frame r:Prop:= (p=Ya0/\Yx en=Yx after/\exists raised v,r=YdK raised v) \/ ((p=driver \/p=Yh guestFn_frame_start/\~Yko en frame/\Yfmk en frame) /\exists v,r=Some(panSem.Return v)).
Section Child.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\len=Ydk bo arr)).
End Child.
Import QRb Qaw QbFs QbFr Qcp Qef Qb9 QbKV Q2c.
Theorem Yfmx(track:Prop)(Q:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmR after frame ->Yj after frame 112=panSem.Word msg ->Ydq after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Q after -> (forall s t,Yl t=Yl s ->Q s ->Q t) -> (forall s t h,registered s ->table_heap_frame s t h h ->Yfml s t ->Q s ->Q t) -> (forall st,Q st ->track ->Yg1 st frame/\Yj st frame 16=Word(n2w 0)) -> (forall st rec,Q st ->track ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Y2l st frame(w2n rec+104)) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (forall p en r z,Y51 after p en frame r ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->(track ->p=Yh guestFn_frame_start ->Yj en frame 112=Word msg) ->((p=Ya0 \/p=Yh guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycp en/\Yf6m en frame/\Yj en frame 16=Word(n2w 0) /\YE en frame/\Yj en frame 112=Word msg) ->registered en ->(registered z/\forall a,watch a ->memory z a=memory en a) /\(track ->p=Ya0 ->Yj z frame 112=Word msg) /\(p=Ya0 ->Q z) /\(track ->p=Yh guestFn_frame_start ->(forall a,YfZR frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y2l z frame(w2n rec+104)))) -> (forall depth finish v handler done,reached YaA after Ya0 depth ->Yx depth=Yx after ->evaluate(Ya0,depth)=(YdK true v,finish) ->reached YaA after YkN handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YBb handler) ->Yfmu after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(YkN,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init InitQ LiftQ HeapQ StackQ VectorQ Away Sites HandlerSite.
set(Good:=fun s=>registered s/\forall a,watch a ->memory s a=memory after a).
assert(Initial:Good after)by(split;[exact Init|reflexivity]).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycn _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yl t=Yl s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(Ygs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)Fm)(W a A)). }
assert(Pass:forall p en r z,Y51 after p en frame r ->reached YaA after p en ->evaluate(p,en)=(r,z) ->(track ->p=Yh guestFn_frame_start ->Yj en frame 112=Word msg) ->((p=Ya0 \/p=Yh guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycp en/\Yf6m en frame/\Yj en frame 16=Word(n2w 0) /\YE en frame/\Yj en frame 112=Word msg) ->Good en ->Good z/\(track ->p=Ya0 ->Yj z frame 112=Word msg) /\(p=Ya0 ->Q z) /\(track ->p=Yh guestFn_frame_start ->(forall a,YfZR frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y2l z frame(w2n rec+104)))).
{ intros p en r z Kind To Ev StartLink Extra Placed[Reg W].
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Ev in T;cbn[snd]in T.
destruct(Sites p en r z Kind To Ev ltac:(lia)W StartLink Extra Placed Reg)as((End&Same) &SavedLink);split;[|exact SavedLink].
split;[exact End|intros a A;exact(eq_trans(Same a A)(W a A))]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(Yhp s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(MoveQ:forall s t,registered s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Reg Eq Dom Byte Qs.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(HeapQ s t h Reg _(conj Gl(fun _ _ a _=>f_equal(fun m=>m a)Mem))Qs);constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YE post frame ->(track ->Yj post frame 112=Word msg) ->Q post ->Good post ->Good last).
{ intros post To Ev Active PostLink PostQ(Reg&W).
destruct(Yfmm input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ D U' P' (reached_trans _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(G:Good en).
{ split;[exact RegEn|intros a A;destruct(Away a A)as(b&len&R&Fit);exact(eq_trans(Older b len a R Fit)(W a A))]. }
assert(Qen:Q en)by exact(LiftQ launch en In(HeapQ post launch h Reg HF Cells PostQ)).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof Geometry as(ActiveEn&Fr&Empty&rec&Name&Low&Gap).
assert(StackEn:track ->Ya6 en frame rec)by(intro Yes;exact(conj ActiveEn(conj Name(conj Empty(proj1(StackQ en Qen Yes)))))).
assert(NameHead:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal(@globals _ _)Fh:globals head=globals mid);exact(YfZX en mid rec rv Me Name InitRun). }
assert(HeightField:YetJ frame(frame+n2w 16)%w)by(exists 16;split;[cbn;auto|reflexivity]).
assert(HeadFields:(forall a,YfZR frame a ->memory mid a=memory en a) ->track ->Yj head frame 16=Word(n2w 0) /\YE head frame/\Yj head frame 112=Word msg).
{ intros Keep Yes;split.
- change(Yj(Yl head)frame 16=Word(n2w 0));rewrite Fh.
exact(eq_trans(Keep _(or_introl HeightField))(proj2(StackQ en Qen Yes))).
- split;[change(YE(Yl head)frame);rewrite Fh;exact(YfZW en mid frame rv Me ActiveEn InitRun)|].
change(Yj(Yl head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(Keep _(or_intror eq_refl))(eq_trans MessageLink(PostLink Yes))). }
assert(Gh:Good head/\(track ->Ycp head/\Yf6m head frame/\Yj head frame 16=Word(n2w 0) /\YE head frame/\Yj head frame 112=Word msg)).
{ destruct(classic(Yko en frame))as[IsQuiet|NQ].
- split.
+destruct(Quiet IsQuiet)as(R&K);split;[exact R|intros a A;destruct(Away a A)as(b&len&Rb&Fit);exact(eq_trans(K b len a Rb Fit)(W a A))].
+intro Yes;split.
2:{ split.
2:{ apply HeadFields;[|exact Yes]. intros a Field.
apply(proj2(Yd8N en mid frame rec rv Me Empty ActiveEn Name Fr Gap IsQuiet InitRun)).
exact(proj1(YfZS frame rec a Fr Gap Field)). }
exists rec;exact(conj NameHead(conj Low(Yf6l mid head frame _(f_equal memory Fh) (Yfmw en mid frame rec rv Me Empty Fr ActiveEn Name(VectorQ en rec Qen Yes Name)IsQuiet InitRun)))). }
exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya6(Yl head)frame rec);rewrite Fh.
exact(YdAS en mid frame rec rv Me Fr Gap(StackEn Yes)IsQuiet InitRun).
- assert(Writer:Y51 after(Yh guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
destruct(Pass _ en _ mid Writer(reached_trans _ _ _ _ _ _ ToLaunch Entry)InitRun(fun T _=>eq_trans MessageLink(PostLink T)) (fun _=>Qen)ltac:(intros _ Eq;discriminate)G)as(Gmid&_&_&Fields).
split;[exact(Exit mid head Fh Gmid)|intro Yes].
split.
2:{ split;[exists rec;exact(conj NameHead(conj Low(Yf6l mid head frame _(f_equal memory Fh)(proj2(Fields Yes eq_refl)rec Name))))|].
exact(HeadFields(proj1(Fields Yes eq_refl))Yes). }
exact(YfZY start en mid head lower frame rec rv M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToLaunch Head)) (N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive))Fh Me(StackEn Yes)Fr Low Gap InitRun(fun a Fld=>proj1(Fields Yes eq_refl)a(or_introl Fld))). }
apply(Exit finish last Fend);refine(proj1(Pass driver head(Some(panSem.Return out))finish _(reached_trans _ _ _ _ _ _ ToLaunch Head)Drive ltac:(intros _ Bad;discriminate Bad)ltac:(intros[Bad|Bad];discriminate Bad) (fun T _=>proj2 Gh T)(proj1 Gh))).
right;split;[now left|eexists;reflexivity]. }
pose proof(proj1(proj2 Layout))as Active.
change(Good last).
destruct(Yfmv after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YE;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+intro _T;unfold Yj;rewrite(f_equal fst Same:memory post=memory after);exact Link.
+exact(MoveQ after post Init Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)InitQ).
+exact(Move after post Ma Same(YbJ _ _ _ _ At)(Qbj.reached_byte_order _ _ _ _ At)Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbJ _ _ _ _ Depth)as Dom;pose proof(Qbj.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
assert(Kind:Y51 after Ya0 depth frame(YdK raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
destruct(Pass _ _ _ _ Kind Depth Body ltac:(intros _ Bad;discriminate Bad) (fun _=>MoveQ after depth Init Eq Dom Byte InitQ)ltac:(intros _ Bad;discriminate Bad)Gd)as(Gf&DepthLink&Qfinish&_).
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
destruct(HandlerSite depth finish v handler done Depth Eq Body Entry Same Msg Snap SavedBank WordsH Handler RegH)as(RegD&WordsD).
apply(Exit done last End);split;[exact RegD|intros a W;exact(eq_trans(WordsD a W)(WordsH a W))].
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YE;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbP _ _(@YnB _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*intro T;unfold Yj;rewrite(f_equal fst Same:memory post=memory finish);exact(DepthLink T eq_refl).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(MoveQ finish post(proj1 Gf)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbJ _ _ _ _ At)|rewrite Bf,Byte;exact(Qbj.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
Theorem Yfmy input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmR after frame ->Yj after frame 112=panSem.Word msg ->Ydq after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (forall p en r z,Y51 after p en frame r ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) -> (forall depth finish v handler done,reached YaA after Ya0 depth ->Yx depth=Yx after ->evaluate(Ya0,depth)=(YdK true v,finish) ->reached YaA after YkN handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YBb handler) ->Yfmu after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(YkN,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(Yfmx False(fun _=>True)input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Logic.I(fun _ _ _ _=>Logic.I) (fun _ _ _ _ _ _ _=>Logic.I) (fun _ _ Bad=>False_rect _ Bad) (fun _ _ _ Bad=>False_rect _ Bad)Away _ Handler).
intros p en r z Kind To Ev T W _ _ _ Reg;split;[exact(Sites p en r z Kind To Ev T W Reg)|split;[intros[]|split;[intros _;exact Logic.I|intros[]]]].
Qed.
Theorem Yfmz input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmR after frame ->Yj after frame 112=panSem.Word msg ->Ydq after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (forall p en r z,Y51 after p en frame r ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) -> (forall depth finish v handler done,reached YaA after Ya0 depth ->Yx depth=Yx after ->evaluate(Ya0,depth)=(YdK true v,finish) ->reached YaA after YkN handler ->Yl handler=Yl finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YBb handler) ->evaluate(YkN,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(Yfmy input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away _ _).
- intros p en r z K At Ev Time0 _;exact(Sites p en r z K At Ev Time0).
- intros depth finish v h done Dp Eq Ev At Same Msg Snap _ _ Ex G;exact(Handler depth finish v h done Dp Eq Ev At Same Msg Snap Ex G).
Qed.
End QOH.
Module QRP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Q5M Qok QeW Qdr Qat QeJ Qwj Qfi Qb84 QIg QXa QVz QaL QaC QaQ Qau Qbi Qae QJ QQ Qa7 QbW Qck Qad QZ Qbh QGU QbM Qbv QWd.
Open Scope N_scope.
Definition Yfn0 {F}(s:state 64 F)msg(fence:word 64):=forall i,i=152 \/i=160 ->w2n fence<=w2n(Y8(memory s)msg i).
Lemma Yfn1 {F}(s:state 64 F)msg fence first:YNR s msg fence first ->Yfn0 s msg fence.
Proof.
intros(top&rows&Ptr&A&High&Low&M&End&Warm&Gr&ND&Bound)i I.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yj s msg 152=Word(Yq r))in R;change(Yj s msg 160=Word(Yq q))in Q.
unfold Y8,Yj in*;destruct I as[->| ->];[rewrite R;cbn;specialize(Bound r(or_introl eq_refl))|rewrite Q;cbn;specialize(Bound q(or_intror(or_introl eq_refl)))];lia.
Qed.
Lemma Yfn2 {F}(s:state 64 F)msg fence ws:Yfn0 s msg fence ->List.Forall2(YaU s msg)message_access_rows ws ->forall r,List.In r ws ->w2n fence<=w2n(Yq r).
Proof.
intros Floor Warm.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yj s msg 152=Word(Yq r))in R;change(Yj s msg 160=Word(Yq q))in Q.
intros item[<-|[<-|[]]];[specialize(Floor 152(or_introl eq_refl))|specialize(Floor 160(or_intror eq_refl))];unfold Y8,Yj in*;[now rewrite R in Floor|now rewrite Q in Floor].
Qed.
Lemma Yfn3 {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:YZ s bs tx msg fence first owns ->Yn s hp ->YcI parts records zones fence(w2n hp-w2n fence) ->Yfn0 s msg fence ->YBO s hp parts records zones msg.
Proof.
intros(h&os&fs&ws&H&Al&High&Bs&Tx&Low&M&End&Bg&Tg&Rows&Tr&Warm&Gr&_)Ptr Slab Floor.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
split;[apply(YemZ _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
pose proof(Yfn2 s msg fence ws Floor Warm)as Bound.
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(YemZ _ _ _ _ _ _ _ Slab).
- pose proof(Bound r I);pose proof(YnM s hp r p n Ready Seg);lia.
- destruct Ready as(Base&Width&Wide&Live);pose proof(YcF s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
Theorem Yfn4 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:YZ s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->Yfn0 s msg fence ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)Heat.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tx&Fence&After&Top&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(more:=YeYK parts fence(w2n hp-w2n fence)).
destruct(YemY s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D&Slab).
assert(Ret:forall p len,YcI parts records zones p len ->YcI more records zones p len)by(intros p len R;exact(YeYP _ _ _ _ _ _ _ R)).
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs&TxR&Ce&Bu&Ky);exact(conj(Ret _ _ Bs)(conj(Ret _ _ TxR)(conj(Ret _ _ Ce)(conj(Ret _ _ Bu)(Ret _ _ Ky))))).
- split;[apply(YemZ _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(Yfn3 s hp more records zones msg fence first bs tx owns Tables H Slab Heat).
Qed.
Import Qok.
Theorem Yfn5 {F}(e s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence top packet bytes:mapped e ->Ya2 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=w2n arr+128 ->w2n bs<=floor ->Yn e fence ->Yn s top ->aligned 3 top ->w2n fence<=w2n top<=w2n Yy ->memaddrs s=memaddrs e ->be s=be e -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory s x=memory e x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals s)k=FLOOKUP(globals e)k) ->w2n fence<=w2n packet ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions)Order Below H T A Span Dom Byte Keep Names Gap.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(Yegn e s bs pl rows n bo arr tx log buf dir floor h top seg rec zones M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&Pieces).
assert(Reads:Y63 s top dir seg rec zones(w2n h)).
{ destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index&Global&_&Low&Ready&_).
apply(YeD3 e s h top dir seg seg rec zones(w2n h)index Dir(YeD2 e h dir seg rec zones(w2n h)Dir(N.le_refl _))Pieces Global(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yf3 e s h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Ydn e h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia. }
destruct S as(old&fresh&B&Tr&Full&Sep).
destruct(I top old fresh T B Tr Full)as(index&Name&Width&Low&Ready&Apart&Scratch&Safe).
exists top,seg,rec,zones,old,fresh,index.
split;[exact T|split;[exact D|split;[exact B|split;[exact Tr|split;[exact(Y6n s top _ _ Full)|]]]]].
split;[intros r In _;exact(proj1(proj1 Full r In))|].
split;[exact Sep|split;[exact Name|split;[exact Width|split;[exact Low|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split.
- split;[exact Reads|exact(catalog_limit _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir))))))].
- intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia.
Qed.
Import QRL Qcb Qan Qbs Qaa QgI.
Lemma Yfn6 {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet bytes msg first owns:bounded_scan_catalog s bs pl rows n bo arr tx log buf ws dir floor fence packet bytes ->YZ s bs tx msg fence first owns ->Yfn0 s msg fence ->YbG s msg.
Proof.
intros(h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX) (_&_&_&_&_&_&_&_&_&Fence&_)Heat hp index Ptr Nm Ri b len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(Yfn2 s msg fence warm Heat Warm r In).
pose proof(YnM s _ r p k R Piece);lia.
Qed.
Definition Yfn7 {F}(site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:=forall en packet stop msg first owns,YNR site msg fence first ->table_heap_frame site en packet stop -> (forall k,List.In k[strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->YZ en bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->registered_scan_tables en bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbG en msg/\ bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor fence packet(w2n stop-w2n packet) /\ w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg.
Theorem Yfn8 {F}(e site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:mapped e ->Yelw e site -> (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->Ya2 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->Yn e fence ->w2n YG<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->Yfn7 site bs pl rows n bo arr tx log buf ws dir floor fence.
Proof.
intros M((f&h&Fp&Hp&Span) &Path&Dom&Byte&Globals)Words Group Scan Fence Sponge Ord Floor en packet stop msg first owns Warm Frame Keys Runtime Owned.
destruct Frame as[Heap Top Al Size BG TG DomEn ByteEn Older].
pose proof(eq_trans(eq_sym Fp)Fence)as E;injection E as<-.
pose proof(eq_trans(eq_sym Hp)Heap)as E;injection E as ->.
assert(C:bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor f packet(w2n stop-w2n packet)).
{ refine(Yfn5 e en _ _ _ _ _ _ _ _ _ _ _ _ f stop packet _ M Group Scan Ord ltac:(lia)Fp Top Al ltac:(lia) (eq_trans DomEn Dom)(eq_trans ByteEn Byte)_ _ ltac:(lia)).
- intros x B End;rewrite Older by lia;apply(Words f x Fp);lia.
- intros k[<-|[<-|[<-|[<-|[]]]]];[rewrite BG|rewrite TG|rewrite(Keys _(or_introl eq_refl))|rewrite(Keys _(or_intror(or_introl eq_refl)))];apply Globals;cbn[List.In Yha];tauto. }
assert(Heat:Yfn0 en msg f).
{ intros i Off;pose proof(Yfn1 site msg f first Warm i Off)as K.
destruct Warm as(top&warm&Ptr&A&High&Low&Before&Bound&_).
pose proof(eq_trans(eq_sym Ptr)Heap)as E;injection E as<-.
unfold Y8 in*;rewrite Older;[exact K|destruct Off as[->| ->];rewrite Yo by(pose proof(w2n_lt top);lia);lia]. }
split;[exact(Yfn4 en _ _ _ _ _ _ _ _ _ _ _ _ packet _ msg f first owns Runtime Owned ltac:(lia)C Heat)|].
split;[exact(Yfn6 en _ _ _ _ _ _ _ _ _ _ _ _ f packet _ msg first owns C Runtime Heat)|split;[exact C|]].
destruct Group as(h&old&fresh&Ptr&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)Fp)as E;injection E as<-.
destruct Runtime as(_&_&_&_&_&_&_&_&_&Limit&_).
assert(Pl:w2n pl+64<=w2n h)by(apply(proj2(proj2(Fits pl 64 ltac:(left;right;left;auto))))).
assert(Bo:w2n bo+72<=w2n h)by(apply(proj2(proj2(Fits bo 72 ltac:(left;right;right;right;left;left;right;left;auto))))).
split;lia.
Qed.
Lemma Yfn9 {F}(site en after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns:Yfn7 site bs pl rows n bo arr tx log buf ws dir floor fence ->YNR site msg fence first ->table_heap_frame site en packet stop ->table_heap_frame en after hp hp -> (forall k,List.In k[strlit "bal_accounts";Yaf false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) -> (forall k,List.In k[strlit "bal_accounts";Yaf false] ->FLOOKUP(globals after)k=FLOOKUP(globals en)k) ->YZ after bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbG after msg) /\w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg.
Proof.
intros Seed Warm[P End Al Span B T D Byte Old] [Start Top Al2 Span2 B2 T2 D2 Byte2 Old2]K J Gr Owned.
pose proof(eq_trans(eq_sym Start)End)as E;injection E as<-.
assert(Frame:table_heap_frame site after packet hp).
{ constructor;try assumption;try congruence;intros a Small;rewrite Old2 by lia;exact(Old a Small). }
destruct(Seed after packet hp msg first owns Warm Frame(fun k I=>eq_trans(J k I)(K k I))Gr Owned)as(Scan&Ix&Bounded&Pl&Bo).
exact(conj(conj Scan Ix)(conj Pl Bo)).
Qed.
End QRP.
Module QIu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbs QZ Qaa.
Open Scope N_scope.
Import QGU Qau Qgg Qa7 Qae.
Definition Yzl {F}(en:state 64 F)msg tab:=Yj en msg 152=Word tab/\Yj en tab 72=Word(n2w 0).
Definition YO2 {F}(s:state 64 F)msg(hp:word 64):=exists tab,Yzl s msg tab/\w2n msg+176<=w2n tab/\w2n msg+176<=w2n hp/\w2n tab+88<=w2n hp.
Theorem YfnA {F}(s:state 64 F)msg fence first hp:YNR s msg fence first ->Yn s hp ->YO2 s msg hp.
Proof.
intros(top&rows&Ptr&A&Max&Floor&Msg&Bound&Bind&Group&Unique&Older)H.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&Slot) &_);change(Yj s msg 152=Word(Yq item))in Slot.
destruct(proj1(proj1 Group item(or_introl eq_refl)))as(L&Width&Wide&Live).
pose proof(YhH _ _ _ _ _ _ Live L Wide(Yq item)88(or_introl(conj eq_refl eq_refl)))as Size.
pose proof(Older item(or_introl eq_refl))as FloorTab.
exists(Yq item);split;[exact(conj Slot(YcTg _ _ _ _ _ _ Live))|lia].
Qed.
Theorem YfnB {F}(s t:state 64 F)msg hp stop:YO2 s msg hp ->table_heap_frame s t hp stop ->YO2 t msg stop.
Proof.
intros(tab& (Slot&Head) &FloorTab&Msg&Tab)Frame;pose proof(table_heap_span _ _ _ _ Frame)as Range.
exists tab;split;[|lia];unfold Yzl,Yj in*;split;rewrite(table_older_words _ _ _ _ Frame);try assumption;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QIu.
Module QQg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab Qfp Qek Qfx QaI QjA QaQ Qj2 QaC QbS Qat Qg2 Qae QZ Qbs Qai QT QU QRP Qfi QgI QGU QbKS QbW QaT Qau QlZ QcF QCY QIu.
Open Scope N_scope.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydk bo arr)).
Definition YfnC msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall after last frame packet stop,let owns:=Yai base packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmR after frame ->Yj after frame 112=panSem.Word msg ->Ydq after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG after msg) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->YsE after msg bs ->YO2 after msg stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a.
End RegisteredTail.
Theorem YfnD input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall site ls msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),YfnC start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch -> (forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg) -> (w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->Yfn7 site bs pl rows n bo arr tx log buf ws dir floor fence ->YNR site msg fence first ->YsE site msg bs ->Yemr start lower bo arr pl rows n bs ws(set_locals ls(dec_clock site))msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch Tail Earlier ArrTx Seed Warm Recipient en mid frame packet stop owns registered Origin Root Run Cut Named Room Span Prefix Keys Init.
assert(SiteFrame:table_heap_frame site en packet stop).
{ destruct Prefix as[Ptr Top Al End BG TG Dom Byte Older];constructor;assumption. }
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
refine(Yfmq input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Named Room Span _ Init _).
{ intros hp Ptr a A;destruct(Seed en packet stop msg first owns Warm SiteFrame(fun key I=>Keys key(or_intror(or_intror I))) (proj1 Init)Owned)as(_&_&_&Pl&Bo).
pose proof(table_heap_after _ _ _ _ SiteFrame)as End;unfold Yn in Ptr,End;rewrite Ptr in End;injection End as<-.
pose proof(Earlier a Pl Bo A);lia. }
intros after last hp Frame Names After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Reg.
assert(Names2:forall key,List.In key[strlit "bal_accounts";Yaf false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[]]];apply Names;cbn;tauto. }
destruct(Yfn9 site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns Seed Warm SiteFrame Frame(fun key I=>Keys key(or_intror(or_intror I)))Names2(proj1 Reg)Owned)as(Scan&Pl&Bo).
pose proof(YenM site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as Stop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold Yn in Stop,Before;rewrite Stop in Before;injection Before as<-.
pose proof(YenM en after msg bs stop stop InEn Frame ltac:(pose proof(table_heap_span _ _ _ _ SiteFrame);lia))as InAfter.
pose proof(YfnA site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(YfnB site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(YfnB en after msg stop stop EntryHead Frame)as AfterHead.
exact(Tail after last frame packet stop After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Scan Pl Bo ArrTx InAfter AfterHead Reg).
Qed.
End QQg.
Module Qyl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOH QQg Qwi Qcc Qbn Qaw Qps Qq9 Qfi QgI QFg Qj2 QcF QaQ QbKS QjA QaC QbS Qat Qg2 Qar Qfx Qek QlZ Qbs QZ QhF QkV QaG QaN Qdj QY Qab QaW QJ QG QQ QN QT Qac QaI Qfp QU Qah Qai Qbj Qba QbV ProtectedGlobal Qa2.
Import QCY QIu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Ydk bo arr)).
Definition YfnE msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) (after last:state 64 F)(frame packet stop:word 64):=let owns:=Yai base packet stop in let registered:=fun s=>YZ s bs tx msg fence first owns/\ Ym1 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->YmR after frame ->Yj after frame 112=panSem.Word msg ->Ydq after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->scan after ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->YsE after msg bs ->YO2 after msg stop ->registered after ->forall p en r z, (Y51 after p en frame r \/p=YkN/\~YBb en/\YE en frame/\Ya en(strlit "msg")msg/\scan en/\ ~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en -> (registered z/\forall a,watch a ->memory z a=memory en a) /\ (p=Ya0 ->(exists v,r=YdK true v) ->scan en ->scan z).
Definition YfnF msg tx log buf dir floor fence first base watch:=forall after last frame packet stop,YfnE msg tx log buf dir floor fence first base watch after last frame packet stop.
End RegisteredTail.
Theorem YfnG input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),base fence(w2n first-w2n fence) -> (forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg/\exists b len,base b len/\YA b len a) ->YfnF start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YfnC start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P msg tx log buf dir floor fence first base watch SlabBase Watch Writers after last frame packet stop owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init.
pose proof(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init)as Sites.
refine(Yfmz input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init _ _ _).
- intros a A;destruct(proj2(Watch a Pl Bo A))as(b&len&R&Within);exists b,len;split;[left;exact R|exact Within].
- intros p en r z Kind To Ev Time Reg;exact(proj1(Sites p en r z(or_introl Kind)To Ev Time Reg)).
- intros depth finish v handler done Depth Eq Body Entry Same Msg Snap Handler RegH.
pose proof(YaP _ _ _ _ Entry)as T;rewrite Run,Handler in T;cbn[snd]in T.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
assert(Slab:owns fence(w2n first-w2n fence))by(left;exact SlabBase).
pose proof(Yy2 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)(YbJ _ _ _ _ Depth)(Qbj.reached_byte_order _ _ _ _ Depth)Slab Scan)as Sd.
assert(ToHeap:forall s,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns ->registered s).
{ intros s(Gr&hp&parts&records&zones&old&fresh&index&H&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Gr|exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX]. }
pose proof(YaP _ _ _ _ Depth)as A;rewrite Run,Body in A;cbn[snd]in A.
assert(Kind:Y51 after Ya0 depth frame(YdK true v))by(left;split;[reflexivity|split;[exact Eq|exists true,v;reflexivity]]).
pose proof(proj2(Sites Ya0 depth _ finish(or_introl Kind)Depth Body ltac:(lia)(ToHeap depth(proj1 Sd)))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
assert(Sh:registered_scan_tables handler bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG handler msg).
{ refine(Yy2 finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YI _ _ _ _ Body Md)_ _ _ _ Slab Sf); [exact(f_equal(@memory _ _)Same)|exact(f_equal(@globals _ _)Same)|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)]. }
assert(Active:YE handler frame).
{ unfold YE;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbP _ _(@YnB _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Msg).
destruct(classic(YBb handler))as[Match|No].
2:{ assert(Auth:~(exists te,Yj after msg 8=Word te/\Yj after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:Yd4 frame)by(apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&End&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd7g depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact(proj1(proj2 Layout))|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|unfold Yj;now rewrite Mem|reflexivity]. }
exact(proj1(Sites YkN handler _ done(or_intror(conj eq_refl(conj No(conj Active(conj Hmsg(conj Sh(conj Auth eq_refl)))))))Entry Handler ltac:(lia)RegH)). }
destruct(Ycn _ _ _ U P)as(U' &P').
destruct(Yeso start handler done lower frame msg(ValWord frame)bs pl rows n bo arr tx log buf ws dir floor packet _ fence first owns M(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Entry)ltac:(pose proof(evaluate_clock _ _ _ _ Handler);lia) (proj1 Layout)Active Hmsg Match Handler Slab(proj1 Sh)(proj2 Sh))as((Result&_) &Words).
split;[exact(ToHeap done Result)|].
intros a Seen;apply Words;exact(proj1(Watch a Pl Bo Seen)).
Qed.
End Qyl.
Module QbKW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ Qp8 Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC QaL Qbi Qhl QrW Qar Qau Qa0 Qbh QZ Qa7 QaT QU QbA QaP.
Import lemmas.
Import QpU Qbi QrW Qg0.
Theorem YfnH {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:YZ s bs tx msg fence first owns ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybj s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybo s tx _ _ spec Tx Member)as(pre&target&post&Fresh& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(YhR s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(front++target::tail))by apply in_elt.
assert(Ne:Yq target<>Yq r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yq front)(map Yq tail)(Yq target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base&Width&Wide&Contents).
destruct(YcF s hp _ _ _ _ Contents Base Wide b len Seg)as(L&Size&Hi).
exact(Yk7 s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi(proj1(YfH _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End QbKW.
Module QbKX.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QgU QbX Qab Qau Qfq Qa0 Qa7 Qar.
Import alignment.
Import QbA.
Import alignment.
Import QbW Qfi QaC QaL Qat QbS QbA Qzv Qab QpU QgI.
Local Abbreviation allocation:=(YhT false).
Import Qb3l QbKW QYd QrW.
Theorem YfnI {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbG s msg ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbG t msg.
Proof.
intros owns(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable Member Slot M T K V Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
destruct(Ybo s tx _ _ spec Tr Member)as(xs&q&ys&Eq& (_&Field) &Fmt&Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Qr:Ybj s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(Yk7 s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yenk s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto))Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L&Size&End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:fresh=fs)by(apply(YhR s hp hp tx _ _ _ Tr Trow);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]).
apply in_or_app;left;apply in_or_app;right;rewrite<-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End(proj1(YfH owns q)(proj2(proj1 Gr q BoundQ))_ _ Interval));unfold YA in*;lia.
- intros b k a Seg Cell;destruct Ready as(L&W&Wide&Live).
destruct(YhH s hp _ _ _ _ Live L Wide b k Seg)as(Lb&Min&End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(YfH(YV index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs))))Is);[right|left];assumption.
- exact(YfnH s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
Qed.
End QbKX.
Module QbKY.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar QcJ QbC Qa0 Qde QaT Qbk QZ QQ QJ Qab QU QT Qo9.
Open Scope N_scope.
Import Qju Qdr QFr.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAt QaC QbS QIN QkZ QeW QI0 QYd.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qct Q57 Qfi Q2C QbKX QjQ QjA QfD QgI.
Theorem YfnJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbG s msg ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG t msg) /\ forall a,YiZ pl bo a ->memory t a=memory s a.
Proof.
intros regular base Sub M Inv Ix Tin Mark Slot Fit Q D K V Run.
assert(Init:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first base)by(exact(conj(YdZ s bs tx msg fence first owns base Sub(proj1 Inv))(proj2 Inv))).
assert(Regular:forall b len,regular b len ->owns b len)by(intros;apply Sub;left;now left).
destruct(Yeoo s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Sub M Inv Tin Mark Slot Fit Q D K V Run)as(Full&Keep).
split;[split;[exact Full|]|].
- exact(YfnI s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret Init Ix Tin Slot M D K V Run).
- assert(Pl:owns pl 64)by(apply Regular;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Regular;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
intros a[Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(YyO bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia)ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia)Early)as(b&len&O&C).
exact(Keep b len a(Regular b len(or_introl O))C).
Qed.
End QbKY.
Module QbKZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QQ QU QT QN QjA QjQ Qfi QgI QaC Qar QbS Qat Qg2 QdH QcK QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qdo QaT Qau QbKY Qhl Qct Qbk Qb4D Qb7r QdZ QbC QfD.
Definition YfnK {F}(x:state 64 F)(bs:word 64):=exists key,Ya x(strlit "addr")key/\88<=w2n key/\w2n key+20<=w2n bs.
Lemma YfnL(bs key:word 64)(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->88<=w2n key ->w2n key+20<=w2n bs ->Yca 20 owns key.
Proof.
intros O L U;split;[pose proof(w2n_lt bs);lia|].
intros a(j&J& ->);exists(n2w 88),(w2n bs+80-88);split;[exact O|].
unfold YA;rewrite(Yov key 20 j ltac:(pose proof(w2n_lt bs);lia)J).
change(w2n(n2w 88:word 64))with 88;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem YfnM {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg in(forall b len,Yai base packet stop b len ->owns b len) ->mapped x ->(field=Yti \/field=block_reads) ->(exists key,Ya x(strlit "addr")key/\Yca 20 owns key) ->QJ.entry_call x(strlit "htab_set")(YnY field)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,YiZ pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases(key&Named&Query)En Eval Flow(Gr&Ix).
destruct(YcN x z(strlit "htab_set") (YnY field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
destruct(YBh x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
exact(YfnJ call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Build_record_table 8 20 24 32)dst key(n2w 1)v owns Sub M Gr Ix ltac:(left;reflexivity)ltac:(left;reflexivity)Slot(proj1 Query)(proj2 Query)D K V Eval).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;now left).
destruct(Yeos call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YaJ dst key(n2w 1)v owns Sub M Gr Member Slot(or_introl Query)D K V Eval)as(Full&Keep).
split;[split;[exact Full|]|].
+refine(YeyB call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first YaJ dst key(n2w 1)v _ Ix Member Slot M D K V Eval).
exact(conj(YdZ call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
+assert(Pl:owns pl 64)by(apply Sub;left;left;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
intros a[Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(YyO bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia)ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia)Early)as(b&len&O&C).
exact(Keep b len a(Sub b len(or_introl(or_introl(or_introl O))))C).
Qed.
Theorem YfnN {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai(fun b len=>base b len \/(b=bo/\len=Ydk bo arr))packet stop in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg in mapped x ->(field=Yti \/field=block_reads) ->YfnK x bs ->QJ.entry_call x(strlit "htab_set")(YnY field)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,YiZ pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan M Cases(key&Named&Lo&Hi)En Eval Flow Gr.
refine(YfnM x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ M Cases _ En Eval Flow Gr).
- intros b len[I|I];[left;now left|now right].
- exists key;split;[exact Named|apply(YfnL bs key owns);try assumption].
left;left;left;left;unfold Ybz;right;right;right;right;right;auto.
Qed.
End QbKZ.
Module QbKa.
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
Import QG QJ Qaf Qaq QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhl QCc Qak ProtectedGlobal.
Import QbJ QCY Qhk QZ Qb3h Qb3i QbKZ.
Lemma YfnO q f args:YZ8 q=true ->YN q f args ->YenP f=true/\args=[Var Local(strlit "recipient")].
Proof.
destruct q;cbn[YZ8];try discriminate;intros Test Here.
destruct Here as[<- <-];repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[K F];apply bool_decide_spec in K;subst.
apply orb_true_iff in F as[A|A];apply bool_decide_spec in A;subst;vm_compute;split;reflexivity.
Qed.
Theorem YfnP {F}(en u a:state 64 F)ev msg bs q f args body ls rt tab:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->YsE en msg bs ->reached YaL en q u ->YN q f args ->YZ8 q=true ->QJ.entry_call u f args body ls rt ->reached body(set_locals ls(dec_clock u))(Ylh tab)a -> (tab=Qhl.Yti \/tab=block_reads) ->YfnK a bs.
Proof.
intros C Ev D Link Cells Visit Here Primary En It Cases.
destruct(YenO en u ev msg bs q f args C Ev D Link Cells Visit Here Primary)as(ptr&Named&Lo&Hi).
destruct(YfnO q f args Primary Here)as(Name& ->).
pose proof(YJ _ _ C _ _ Visit)as Cu.
destruct(YenV u f body ls rt ptr(strlit "recipient")Cu Named Name En)as(Check&Bind).
exists ptr;split;[|unfold sourceBase in Lo;lia].
apply(YenY body(set_locals ls(dec_clock u))ptr Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
Qed.
End QbKa.
Module QbKb.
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
Import QG QJ Qaf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhl QCc Q6h QQv QbN QbG QaNg Q9J QU Qak ProtectedGlobal Qa2 Qbc.
Definition YfnQ p:=match p with Seq a _=>YenJ transaction_code a|_=>false end.
Local Abbreviation mark:=(Ylh transaction_code).
Local Abbreviation seqmark:=(Seq mark YIR).
Example code_mark_parents:YqB(YenJ transaction_code)seqmark/\YqB YfnQ Ycu8.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example make_preserves_buffer:call_global_check(strlit "sk_buf")(preserves_key(strlit "sk_buf")4)(Yh guestFn_sk_make)=true.
Proof. vm_compute;reflexivity. Qed.
Example code_tail_distinct:mark<>YIR/\seqmark<>Yh guestFn_sk_make.
Proof. vm_compute;split;discriminate. Qed.
Lemma YfnR {F}(start s:state 64 F)buf:code start=Yi ->reached QG.entry_call start mark s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->Ya s(strlit "k")buf.
Proof.
intros C At Buf Fit.
destruct(YkQ _ _ _ _ _(proj1 code_mark_parents)C At eq_refl)as(mid&Seen&Edge).
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|exfalso;exact(proj1 code_tail_distinct Bad)].
destruct(YkQ _ _ _ _ _(proj2 code_mark_parents)C Seen eq_refl)as(x&Root&Bind).
rewrite(proj1 code_insert_suffix)in Bind.
assert(Cx:code x=Yi)by exact(YJ _ _ C _ _ Root).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct(YcSm _ _ _ _ _ _ _ _ Bind)as[(ls&sh& (vs&A&L&T) &_)| (b&ls&sh&v&fin& (vs&A&L&T) &Make&_& ->)].
- pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;exfalso;apply(proj2 code_tail_distinct);congruence.
- pose proof(Yak _ _ _ _ _ _ _ _ _ Cx Fn L)as ->.
change(FLOOKUP(globals fin)(strlit "sk_buf")=Some(ValWord buf))in Buf.
pose proof(YbP(strlit "sk_buf")_(YbL _ 4)_ make_preserves_buffer(set_locals ls(dec_clock x))fin _ Cx Make)as Stable.
rewrite Stable in Buf;rewrite(YQV(set_locals ls(dec_clock x))fin buf v Cx Buf Fit Make);apply YaT.
Qed.
End QbKb.
