From Candidate Require Import ProofBatch0000 ProofBatch0006 ProofBatch0013 ProofBatch0012 ProofBatch0043 ProofBatch0014 ProofBatch0004 ProofBatch0005 ProofBatch0037 ProofBatch0011 ProofBatch0009 ProofBatch0015 ProofBatch0039 ProofBatch0038 ProofBatch0036 ProofBatch0047 ProofBatch0054 ProofBatch0046 ProofBatch0022 ProofBatch0026 ProofBatch0030 ProofBatch0042 ProofBatch0018 ProofBatch0044 ProofBatch0035 ProofBatch0053 ProofBatch0024 ProofBatch0051 ProofBatch0031 ProofBatch0001 ProofBatch0049 ProofBatch0023 ProofBatch0007 ProofBatch0016 ProofBatch0034 ProofBatch0028 ProofBatch0052 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0003 ProofBatch0010 ProofBatch0041 ProofBatch0019 ProofBatch0027 ProofBatch0045 ProofBatch0033 ProofBatch0020 ProofBatch0008.
From Galette.HOL.src.finite_maps Require alist finite_map.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.

Module QyX.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Definition YaBZ(off:N):exp 64:=if off=?0 then Var Local(strlit "r")else increment(strlit "r")(n2w off).
Definition Yagi(fields:list(N*exp 64))(tail:prog 64):=fold_right(fun '(off,e)q=>Seq(Store(YaBZ off)e)q)tail fields.
Definition Ybtp:list(N*exp 64):=[
(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,RField 0(Var Local(strlit "old")));(24,RField 1(Var Local(strlit "old")))].
Definition YanB(slot:word 64):footprint:=fun a=>w2n slot<=w2n a<w2n slot+32.
Lemma Ycqd {F}(s:state 64 F)slot off:Ya s(strlit "r")slot ->
eval s(YaBZ off)=Some(ValWord(slot+n2w off)%w).
Proof. intro W;unfold YaBZ;destruct(off=?0)eqn:E;[apply N.eqb_eq in E;subst;rewrite(proj1 WORD_ADD_0);exact W|exact(Ybc _ _ _ _ W)]. Qed.
Lemma YgWT {F} root(start s t:state 64 F)fields tail slot ret:
(forall off e,List.In(off,e)fields ->off+8<=32) -> w2n slot+32<=dimword 64 ->
Ya s(strlit "r")slot ->
(forall(u:state 64 F)off e,locals u=locals s ->List.In(off,e)fields ->exists w,eval u e=Some(Val w)) ->
reached root start(Yagi fields tail)s ->evaluate(Yagi fields tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z /\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\Yva(YanB slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e]fs IH];intros s Sizes Bound R Types At Run.
- exists s;repeat split;assumption||reflexivity.
- cbn[Yagi fold_right]in Run,At.
destruct(YaB(Store(YaBZ off)e)_ s t ret eq_refl Run)as(u & Write & Tail).
destruct(Types s off e eq_refl(or_introl eq_refl))as(w & Scalar).
pose proof(Ycqd s slot off R)as Addr.
pose proof(YaR4 _ _ _ _ _ _ Addr Scalar Write)as(_ & _ & Away).
assert(Same:locals u=locals s /\ globals u=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as <-;auto|discriminate Write]. }
destruct Same as(L & G);destruct(evaluate_invariants _ _ _ _ Write)as(D & _ & B & _).
destruct(IH u(fun k x H=>Sizes k x(or_intror H))Bound ltac:(unfold Ya;rewrite L;exact R)
(fun v k x Lv H=>Types v k x(eq_trans Lv L)(or_intror H))
(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))Tail)as(z & Next & Ev & Lz & Gz & Dz & Bz & Wz).
exists z;split;[exact Next|split;[exact Ev|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold YanB;specialize(Sizes off e(or_introl eq_refl));rewrite Yq by lia;lia.
Qed.
End QyX.

Module QrK.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import Qkp QyX.
Definition journal_guard:prog 64:=If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap")))
(Call(Some(None,None))(strlit "trap_with")[Const(n2w 4)])Skip.
Definition YEL:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")])(panLang.Return(Const(n2w 0)))).
Definition YgA(log n:word 64):word 64:=(log+n*n2w 32)%w.
Definition YaWs:exp 64:=Op asm.Add[Var Global(strlit "journal");Panop panLang.Mul[Var Global(strlit "journal_n");Const(n2w 32)]].
Lemma YaBs {F}(s t:state 64 F)cap:code s=Yi ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(journal_guard,s)=(None,t) ->
t=s /\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;unfold journal_guard in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Yd2J s t _ None C E).
Qed.
Lemma Yxp(log n:word 64):w2n n<YbC ->w2n log+YH<=dimword 64 ->
w2n(YgA log n)=w2n log+w2n n*32 /\ w2n(YgA log n)+32<=w2n log+YH.
Proof.
intros N Fit;unfold YgA,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32 || idtac;
change(YbC)with 524288 in *;change(YH)with 16777216 in *;change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma YaHY {F}(s:state 64 F)log n:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->eval s YaWs=Some(ValWord(YgA log n)).
Proof. intros G N;cbn[YaWs eval extra.OPT_MMAP];rewrite G,N;change(Some(ValWord(log+(n*n2w 32+n2w 0))%w)=Some(ValWord(YgA log n)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YjkX {F}(s:state 64 F)t kc x y:
FLOOKUP(locals s)(strlit "t")=Some(Val t) ->FLOOKUP(locals s)(strlit "kc")=Some(Val kc) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
forall(u:state 64 F)off e,locals u=locals s ->List.In(off,e)Ybtp ->exists w,eval u e=Some(Val w).
Proof.
intros T K O u off e L[E|[E|[E|[E|[]]]]];injection E as <- <-;cbn[eval];rewrite L;first[exists t;exact T|exists kc;exact K|rewrite O;first[exists x;reflexivity|exists y;reflexivity]].
Qed.
End QrK.

Module QaK7.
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
Import QT QU Qbd QaL QaD QyX QrK QaM QJ Qac QN QaX.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation append_record:=(Dec(strlit "r")One YaWs(Yagi Ybtp YEL)).


Theorem Ygeg {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbC ->w2n log+YH<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start append_record s ->evaluate(append_record,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\globals z=globals s /\memaddrs z=memaddrs s /\be z=be s /\
locals z=locals s |+(strlit "r",ValWord(YgA log n)) /\
Yva(fun a=>w2n log<=w2n a<w2n log+YH)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(YaHY s log n J N)as Addr.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(slot & last & Read & Shape & In & Ev);rewrite Addr in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & fin & E & Body & ->);rewrite Addr in E;injection E as <-;rewrite Ev in Body;injection Body as <-.
set(en:=set_var(strlit "r")(ValWord(YgA log n))s)in *.
destruct(Yxp log n Room Fit)as(Pos & End).
assert(Sizes:forall off e,List.In(off,e)Ybtp ->off+8<=32)by(intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(u:state 64 F)off e,locals u=locals en ->List.In(off,e)Ybtp ->exists v,eval u e=Some(Val v)).
{ eapply(YjkX en table copy x y);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
destruct(YgWT root start en last Ybtp YEL(YgA log n)ret Sizes ltac:(lia)
ltac:(apply YaS)Types In Ev)as(z & Next & Final & L & G & D & B & W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold YanB;intro Inside;apply Away;lia.
Qed.
End QaK7.

Module Qge.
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
Import QU Qbd QaD QaMf QaK7 QrK QyX QaM QQ QJ Qac QN QaX Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ya5A:exp 64:=panLang.Load One(increment(strlit "t")(n2w 0)).
Definition Y5K:=Dec(strlit "klen")One Ya5A(Ycjh(Dec(strlit "r")One YaWs(Yagi Ybtp YEL))).
Definition YwP {F}(s t:state 64 F)(hp log:word 64):=forall a,w2n a+8<=w2n hp ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Definition YPn {F}(s t:state 64 F)(hp next log:word 64):=
forall a,w2n a+8<=w2n hp \/w2n next<=w2n a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Lemma YjkO {F} root(start s t:state 64 F)hp log n tab x y ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbC ->w2n log+YH<=dimword 64 ->
Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start Y5K s ->evaluate(Y5K,s)=(Some(panSem.Return ret),t) ->
exists z fin next,reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\
globals z=globals s |+(strlit "heap_ptr",ValWord next) /\memaddrs z=memaddrs s /\be z=be s /\
YPn s z hp next log /\ forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit J N Room Bound T O At Run.
destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(v & last & Read & Sh & Visit & Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & u & Read' & Ev' & ->);rewrite Read in Read';injection Read' as <-;rewrite Ev in Ev';injection Ev' as <-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in *.
destruct(YbpC _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid & done_ & Record & Body & Frame & Cl & L & (G & W) & D & B & Span & Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val x;Val y]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
destruct(Ygeg root start mid done_ log n(Word tab)(Word hp)x y ret Jm Nm Room Bound Tm K Om Record Body)
as(z & fin & Next & Pub & Last & Cfin & Gz & Dz & Bz & Lz & Away).
exists z,fin,(Yaa hp bytes);split;[exact Next|split;[exact Pub|split;[exact(eq_trans Frame Last)|split;[exact(eq_trans Cl Cfin)|split;[apply aligned_align|split;[lia|split;[exact(eq_trans Gz G)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|]]]]]]]]].
split;[intros a OutsideCopy Outside;rewrite(Away a Outside);apply W;destruct OutsideCopy as[Low|High];[left;exact Low|right;lia]|].
intros k[<-|[<-|[<-|[]]]];rewrite Lz,L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qge.

Module QaAg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Lemma Yah8 {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
Y0y s t ->memaddrs t=memaddrs s ->be t=be s ->YwP s t hp(w_log w) ->
withdrawal_tables t bo arr idx w.
Proof.
intros State Hp Ht Al Span Gl D B W.
pose proof State as(old & a & d & e & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & Past & Gap & Fit & _ & Bgap & Bt & Lr & Lw & Ls & End & _ & _ & _ & _ & _ & _ & Sep & Gr).
unfold Yo in Hp,P;rewrite Hp in P;injection P as <-.
assert(H:Ydy2 s t w bo).
{ intros b n cell Header[Lo Hi];apply W.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];try lia.
destruct(Sep(w_log w)YH(or_intror(conj eq_refl eq_refl)));lia. }
refine(Yfjt s t bo arr idx w hp next State Hp Ht Al Span Gl D H _);exists a,d,e.
apply(Ycoa s t hp next(YVn w bo arr)(Yain w a d e)Gr(proj1 Span)D B).
intros x Old Away;apply(W x Old);apply(Away(w_log w)YH);unfold YVn,YaLP,journal_output_regions;auto 8.
Qed.
End QaAg.

Module QaEw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Lemma YcFG {F}(s:state 64 F)bo arr idx w hp:
withdrawal_tables s bo arr idx w ->Yo s hp ->forall b n,YVn w bo arr b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(old & a & d & e & P & _ & _ & _ & _ & _ & _ & _ & Low & Key & Past & Gap & Fit & Floor & BGap & Bt & Lr & Lw & Ls & End & _)H.
unfold Yo in H,P;rewrite H in P;injection P as <-;change(w2n YF)with 2701132496 in Floor.
intros b n[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]];change(w2n(n2w sourceBase:word 64))with 2701131776 in *;change sourceBase with 2701131776 in *;change YH with 16777216 in *;lia.
Qed.
Lemma YdeX w bo arr(key:word 64):sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
forall cell,Yct key 20 cell ->exists b n,YVn w bo arr b n /\YA b n cell.
Proof.
intros Lo Hi cell(j & J & ->);exists(n2w sourceBase),(w2n(w_bs w)-sourceBase);split;[unfold YVn,YaLP;auto 8|].
unfold YA;rewrite(Ynn key 20 j)by(pose proof(w2n_lt(w_bs w));lia).
change(w2n(n2w sourceBase:word 64))with 2701131776;change sourceBase with 2701131776 in *;lia.
Qed.
Theorem Yhp8 {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Select Low Before T K V Run.
pose proof State as(hp & a & d & e & Hp & Al & Fit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bgap & Bt & Lr & Lw & Ls & _ & _ & _ & _ & _ & _ & _ & _ & Group).
pose proof(YcFG s bo arr idx w hp State Hp)as Bounds;pose proof(YdeX w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=YlX dest a \/target=YlX dest d \/target=YlX dest e ->
(forall q,List.In q others ->Yv target<>Yv q) ->
(forall q,List.In q(target::others) ->List.In q(Yain w a d e)) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
YdC t stop(YVn w bo arr)(Ydt target new::others) /\Ydy2 s t w bo).
{ intros target others Which Diff Included.
assert(Group':YdC s hp(YVn w bo arr)(target::others))by(exact(YahB _ _ _ _ _ Included Group)).
assert(Addr:Yv target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:Yas target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(Ybga s t hp(YVn w bo arr)target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b & n & O & C);exists b,n;split;[left;exact O|exact C])
ltac:(rewrite Bytes;exact Span)Hp Al Fit M ltac:(rewrite Addr;exact T)K V Run)
as(stop & new & H & A & R & Gr & Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Head C;apply(Frame b n cell);[left;exact(YdyT _ _ _ _ _ Head)|exact C]. }
assert(Final:forall stop a' d' e',Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
YdC t stop(YVn w bo arr)(Yain w a' d' e') ->Ydy2 s t w bo ->withdrawal_tables t bo arr idx w).
{ intros stop a' d' e' P A Sz G W;eapply(Yfjt s t bo arr idx w hp stop State Hp P A Sz(YaKP s t ret(proj1 M)Run)(proj1(evaluate_invariants _ _ _ _ Run))W);exists a',d',e';exact G. }
Ltac instance_diff:=intros q[<-|[<-|[]]]Eq;apply(f_equal w2n)in Eq;cbn[YlX Yv]in Eq;lia.
Ltac members:=intros q;cbn[Yain List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work(YlX(w_bt w)a)[YlX(w_rd w)d;YlX(w_wr w)e](or_introl eq_refl)ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
exact(Final stop new d e H A Span' G W).
- destruct(Work(YlX(w_rd w)d)[YlX(w_bt w)a;YlX(w_wr w)e](or_intror(or_introl eq_refl))ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
refine(Final stop a new e H A Span' _ W);eapply YahB;[|exact G];members.
- destruct(Work(YlX(w_wr w)e)[YlX(w_bt w)a;YlX(w_rd w)d](or_intror(or_intror eq_refl))ltac:(instance_diff)ltac:(members))as(stop & new & H & A & Span' & G & W).
refine(Final stop a d new H A Span' _ W);eapply YahB;[|exact G];members.
Qed.
End QaEw.

Module Qasf.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QIJ Qa71 Qa6B Qae Qad QaC QaY.
Import QbbU QaGs QaB Qp5 Q0c QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ Qaat.
Import QaJa QZ QY QdT QLh.
Definition YbdQ {F}(root s:state 64 F)(floor hp:word 64):=
globals s=globals root |+(strlit "heap_ptr",ValWord hp) /\
forall a,w2n a+8<=w2n floor ->memory s a=memory root a.
Definition YaqQ {F}(root s:state 64 F)floor:=exists base used cap hp,
Ya s(strlit "dep")base /\Ya s(strlit "dep_n")used /\Ya s(strlit "dep_cap")cap /\
deposit_buffer_bounds floor base used cap hp /\YbdQ root s floor hp.
Lemma YbXH {F}(s t:state 64 F)bo arr idx floor hp:
Yo s floor ->YHV s bo arr idx ->YbdQ s t floor hp ->
w2n floor<=w2n hp<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->
YHV t bo arr idx.
Proof.
intros Q(old & buf & bs & tab & H & Sk & Low & Gap & (Bo & Bound & (cap & Pc & Fits & Hi) & Cells) & Rows) (G & W)Size D B.
unfold Yo in Q,H;rewrite Q in H,Pc;injection H as <-;injection Pc as <-.
exists hp,buf,bs,tab;split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact Bo|split;[exact Bound|split;[exists hp;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia]|]]].
intros off v Member;destruct(Cells _ _ Member)as(Sz & Dom & V);split;[exact Sz|split;[rewrite D;exact Dom|unfold Yj;rewrite W;[exact V|rewrite Yq by(pose proof(w2n_lt floor);lia);lia]]].
- apply(YaNI t floor hp bs tab _);[|lia].
apply(YbUL s t floor bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact D|exact B|intros;apply W;assumption].
Qed.
Lemma YiqT {F}(root s t:state 64 F)floor hp next:
YbdQ root s floor hp ->globals t=globals s |+(strlit "heap_ptr",ValWord next) ->
memory t=memory s ->YbdQ root t floor next.
Proof.
intros(G & W)New Mem;split;[rewrite New,G;apply fmap_ext;intro x;rewrite !FLOOKUP_UPDATE;destruct(decide _);reflexivity|intros a A;rewrite Mem;exact(W a A)].
Qed.
Lemma YfOd {F}(root s t:state 64 F)floor hp low len:
YbdQ root s floor hp ->globals t=globals s ->w2n floor<=low ->
YdA s t low len ->YbdQ root t floor hp.
Proof. intros(G & W)New Order Write;split;[congruence|intros a A;rewrite Write by(left;lia);exact(W a A)]. Qed.
End Qasf.

Module Q8d.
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
Import QT QU QZ QdS QN.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yab7:=match Yh guestFn_create_ether with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YUa:=match Yab7 with Seq _ q=>q|_=>Skip end.
Definition YW4:=match Yab7 with Seq p _=>p|_=>Skip end.
Definition YhyV:=match YUa with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Ywb:=match YhyV with Seq _ q=>q|_=>Skip end.
Lemma YQ1 {F} key sh f args q(s t:state 64 F)rv vs pc ls rt val z:
evaluate(DecCall key sh f args q,s)=(Some(panSem.Return rv),t) ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh.
Proof. intros Run A L B;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,L in Run;destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate,B in Run;destruct(_ && _)%bool eqn:Check;[apply andb_true_iff in Check as(X & _);apply bool_decide_spec in X;exact X|discriminate Run]. Qed.
Lemma YbpA {F}(s t:state 64 F)hp v:
Ya s(strlit "a")hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->
w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros A V Shape Room Run;set(dst:=(hp+n2w 8)%w).
assert(E:eval s(Op asm.Add[Var Local(strlit "a");Const(n2w 8)])=Some(ValWord dst)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in A;rewrite A;change(Some(ValWord(hp+(n2w 8+n2w 0))%w)=Some(ValWord dst));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Off:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Ev;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Ev;rewrite V in Ev;injection Ev as <-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]). rewrite Len,Size,Shape;reflexivity. }
destruct(YKr _(Var Local(strlit "nb"))s t None dst 32 E ltac:(lia)Width Run)as(G & W);split;[exact G|intros a Old;apply W;left;lia].
Qed.
End Q8d.

Module Qay2.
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
Import Qbe QaB QT Q8d QU QaD Qge QrK QQ QbD QJ Qac Qe4 QN Qad Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhI0:=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "key")](Seq journal_guard Y5K).
Example journal_set_shape:Yh guestFn_jset=YhI0.
Proof. reflexivity. Qed.
Lemma Ycqo {F} root(start s t:state 64 F)hp log tab ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists z fin next n,reached root start YEL z /\evaluate(YEL,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin /\clock t=clock fin /\aligned 3 next /\ w2n hp<=w2n next<=w2n Yy /\
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbC /\globals z=globals s |+(strlit "heap_ptr",ValWord next) /\
memaddrs z=memaddrs s /\be z=be s /\YPn s z hp next log /\
forall k,List.In k[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals z)k=FLOOKUP(locals s)k.
Proof.
intros M H Fit Bound J Cap T At Run;rewrite journal_set_shape in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & sh & v & mid & last & Args & L & Enter & Get & Next & Body & End & Cl).
destruct(YKh v(YQ1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x & y & ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbP 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mb:mapped b)by(exact(YP _ _ _ _ Get M)).
destruct(YaB journal_guard Y5K b last ret eq_refl Body)as(u & Guard & Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YaBs b u(n2w YbC)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> & n & N & Room).
change(w2n n<YbC)in Room.
assert(V:reached root start Y5K b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YjkO root start b last hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yo;rewrite G;exact H)Fit ltac:(rewrite G;exact J)N Room Bound Tb Old V Tail)
as(z & fin & h & Site & Pub & Last & Clock & Al & Size & Gz & Dz & Bz & OldMem & Loc).
destruct(evaluate_invariants _ _ _ _ Get)as(Dm & _ & Bm & _).
exists z,fin,h,n;split;[exact Site|split;[exact Pub|split;[exact(eq_trans End Last)|split;[lia|split;[exact Al|split;[exact Size|split;[now rewrite <-G|split;[exact Room|split;[now rewrite Gz,G|split;[exact(eq_trans Dz Dm)|split;[exact(eq_trans Bz Bm)|]]]]]]]]]]].
split;[intros a Low Out;rewrite(OldMem a Low Out);change(memory mid a=memory s a);now rewrite Mem|].
intros k Name;rewrite(Loc k Name);unfold b;cbn[set_var set_locals locals];destruct Name as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qay2.

Module Qie.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qam QaB QaX QaZ.
Import Qq8 QaD QaL QZ Qae QaJ.
Import Qkp QyX.
Import QrK QaC.
Import Qe4 QfZ QnG Qasf Qad Qik Qdl Qbc QaK7.

Import Qge Q8d QbD.
Import Qay2 Qc0.
Import alignment.
Definition journal_increment:prog 64:=Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]).
Definition YaWr:=Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]:prog 64.
Theorem YCk {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(Yh guestFn_htab_set)en /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\clock t=clock fin /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\w2n n<YbC /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\YPn s en hp next log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(Ycqo root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z & last & next & n & Site & Pub & Frame & Cl & Al & Size & N & Room & G & D & B & Mem & L).
destruct(YaB journal_increment(Seq YaWr(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u & Inc & Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in *.
assert(AtCall:reached root start YaWr u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaB YaWr _ u last ret eq_refl Tail)as(after & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & rv & fin & Args & Look & Ev & _ & ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite <-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(SiteEn:reached root start(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|exact(conj D(conj B Mem))]]]]]]].
change(globals z |+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.

Theorem YWF {F} root(start s t:state 64 F)hp log tab key val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n log+YH<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached root start(Yh guestFn_htab_set)en /\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin /\clock t=clock fin /\
Ya en(strlit "t")tab /\Ya en(strlit "key")key /\Ya en(strlit "value")val /\
aligned 3 next /\w2n hp<=w2n next<=w2n Yy /\w2n n<YbC /\
globals en=(globals s |+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s /\be en=be s /\YwP s en hp log.
Proof.
intros M H Fit Bound J Cap T K V At Run.
destruct(YCk root start s t hp log tab key val ret M H Fit Bound J Cap T K V At Run)
as(en & fin & rv & next & n & Visit & Tail & Frame & Clock & T' & K' & V' & Align & Span & Count & Names & Domain & Byte & Write).
exists en,fin,rv,next,n;repeat first[assumption|split].
intros a Low Away;exact(Write a(or_introl Low)Away).
Qed.
End Qie.

Module QaO1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Theorem YlN1 {F}(s t:state 64 F)bo arr idx w dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->(dest=w_bt w \/ dest=w_rd w \/dest=w_wr w) ->
sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M State Dest Lo Bound T K V Run.
pose proof State as(hp & a & d & e & H & _ & Hi & _ & J & Cap & _ & _ & _ & _ & Past & _).
destruct(YWF(Yh guestFn_jset)s s t hp(w_log w)dest key val ret M H Hi ltac:(pose proof(w2n_lt bo);lia)
J Cap T K V(reached_root _ _)Run)as(en & fin & rv & next & n & Site & Call & Frame & Clock & Te & Ke & Ve & Al & Span & _ & G & D & B & Write).
assert(Gl:Y0y s en).
{ intros k Mem;rewrite G;cbn[Yv2 List.map List.In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Hn:Yo en next)by(unfold Yo;rewrite G,!FLOOKUP_UPDATE;reflexivity).
pose proof(Yah8 s en bo arr idx w hp next State H Hn Al Span Gl D B Write)as In.
pose proof(Yhp8 en fin bo arr idx w dest key val rv(path_mapped _ _ _ _ M Site)In Dest Lo Bound Te Ke Ve Call)as Out.
change(withdrawal_tables(Yl t)bo arr idx w);rewrite Frame;exact Out.
Qed.
End QaO1.

Module QaMM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QY QZ.
Import QeH QaD QaF5 QdD QaO QbI QaT QaL.
Import QaFP QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import Qck Qbx QaEV QT9.
Lemma YbSF {F}(s:state 64 F)bo arr idx w:withdrawal_tables s bo arr idx w ->Y02 s.
Proof.
intros(hp & a & d & e & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Slot & (Root & Count) & _).
exists(w_ts w),(w_storage w);auto.
Qed.
End QaMM.

Module Qayi.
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
Import QQ Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QT QN QFe Qbd QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qvy Qdf Qbv Qac QaP Qav QaW.
Import QazD Qbs QcE QKy QaM Qc0 Qam QaB QaX QaZ.
Section ReturnPost.
Context {F}(start:state 64 F)(lower:N).
Local Abbreviation root:=QG.entry_call.


Definition YaNo(P:state 64 F->Prop):=forall s t,memory t=memory s ->globals t=globals s ->
memaddrs t=memaddrs s ->be t=be s ->P s ->P t.






End ReturnPost.
End Qayi.

Module Qx8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 QaMM Qayi Qav Qak QY.
Lemma Y9B {F} bo arr idx w:@YaNo F(fun s=>withdrawal_tables s bo arr idx w).
Proof.
intros s t Mem G D B St;pose proof St as(hp & a & d & e & H & Al & Hi & Rest).
apply(Yah8 s t bo arr idx w hp hp St H);[unfold Yo;rewrite G;exact H|exact Al|lia|intros k _;now rewrite G|exact D|exact B|intros x _ _;now rewrite Mem].
Qed.
Definition Yde2 name off:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit name);Const(n2w off)]).
Lemma YAZ {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->Yaj s base off tab ->
eval s(Yde2 name off)=Some(ValWord tab).
Proof.
intros G(D & V);cbn[Yde2 eval extra.OPT_MMAP];rewrite G.
change(mem_load One(base+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold Yj in V;now rewrite V|contradiction].
Qed.
Inductive withdrawal_writer:=BlockRead|TransactionRead|TransactionWrite.
Definition YC5 f:=match f with BlockRead=>Yde2 "bs" 72|TransactionRead=>Yde2 "ts" 8|TransactionWrite=>Yde2 "ts" 16 end.
Definition YIb w f:=match f with BlockRead=>w_bt w|TransactionRead=>w_rd w|TransactionWrite=>w_wr w end.
Definition Yhsk f:=match f with TransactionWrite=>strlit "jset"|_=>strlit "htab_set" end.
Definition writer_body f:=match f with TransactionWrite=>Yh guestFn_jset|_=>Yh guestFn_htab_set end.
Definition YC3 f key v:=Call(Some(None,None))(Yhsk f)[YC5 f;key;v].
Example withdrawal_writer_lookup:forall f,FLOOKUP Yi(Yhsk f)=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(writer_body f,One)).
Proof. destruct f;vm_compute;reflexivity. Qed.
Lemma YbmF {F}(s t:state 64 F)bo arr idx w f key v addr val:
mapped s ->withdrawal_tables s bo arr idx w ->sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->
eval s key=Some(ValWord addr) ->eval s v=Some(ValWord val) ->evaluate(YC3 f key v,s)=(None,t) ->
withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo End K V Run;pose proof W as(hp & a & d & e & _ & _ & _ & _ & _ & _ & Bs & Ts & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bslot & Rd & Wr & _).
assert(Dst:eval s(YC5 f)=Some(ValWord(YIb w f)))by(destruct f;first[eapply YAZ;[exact Bs|exact Bslot]|eapply YAZ;[exact Ts|exact Rd]|eapply YAZ;[exact Ts|exact Wr]]).
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 f;key;v]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite(proj1 M),(withdrawal_writer_lookup f)in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(S:withdrawal_tables en bo arr idx w)by(exact(Y9B bo arr idx w s en eq_refl eq_refl eq_refl eq_refl W)).
assert(D:YIb w f=w_bt w \/YIb w f=w_rd w \/YIb w f=w_wr w)by(destruct f;cbn;auto).
change(withdrawal_tables z bo arr idx w);destruct f;
first[exact(Yhp8 en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)|
exact(YlN1 en z bo arr idx w _ addr val rv M S D Lo End eq_refl eq_refl eq_refl Body)].
Qed.
End Qx8.

Module QQf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau Qbs.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 QaMM Qayi Qav Qak QY.
Import alist.
Import Qx8 Qbs Qa0 Qgh.
Definition Yyz f args:=Call(Some(None,None))f args:prog 64.
Lemma YaEY {F}(s t:state 64 F)f e name body arg:
code s=Yi ->FLOOKUP Yi f=Some([(name,One)],(body,One)) ->eval s e=Some(ValWord arg) ->
evaluate(Yyz f[e],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\Ya en name arg /\
Yl en=Yl s /\Yl t=Yl fin.
Proof.
intros C Fn V Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & A & L & E & _ & ->).
change(extra.OPT_MMAP(eval s)[e]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;split;[exact E|split;[|auto]];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;destruct(decide _);congruence.
Qed.
Lemma Y9z {F}(s t:state 64 F)f e1 e2 body addr val:
code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One);(strlit "a",One)],(body,One)) ->
eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->evaluate(Yyz f[e1;e2],s)=(None,t) ->
exists en fin rv,evaluate(body,en)=(Some(panSem.Return rv),fin) /\Ya en(strlit "addr")addr /\Ya en(strlit "a")val /\
Yl en=Yl s /\Yl t=Yl fin.
Proof.
intros C Fn V1 V2 Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & A & L & E & _ & ->).
change(extra.OPT_MMAP(eval s)[e1;e2]=Some vs)in A;cbn[extra.OPT_MMAP]in A;rewrite V1,V2 in A;injection A as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>exists st,z,rv end;exact(conj E(conj eq_refl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma YzK {F}(s t:state 64 F)bo arr idx w:Yl t=Yl s ->withdrawal_tables s bo arr idx w ->withdrawal_tables t bo arr idx w.
Proof. intros E S;change(withdrawal_tables(Yl t)bo arr idx w);rewrite E;exact S. Qed.
Lemma Yk78 {F}(s t:state 64 F)bo arr idx w addr val ret:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->Ya s(strlit "addr")addr ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_set_account,s)=(Some(panSem.Return ret),t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(YaB(YC3 TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a")))_ s t ret eq_refl Run)as(u & Call & End).
apply(YzK u t _ _ _ _(Yjk _ _ _ _ End));exact(YbmF s u bo arr idx w TransactionWrite(Var Local(strlit "addr"))(Var Local(strlit "a"))addr val M W Lo Hi A V Call).
Qed.
Lemma YdWu {F}(s t:state 64 F)bo arr idx w addr val e1 e2:mapped s ->withdrawal_tables s bo arr idx w ->
sourceBase<=w2n addr ->w2n addr+27<=w2n(w_bs w) ->eval s e1=Some(ValWord addr) ->eval s e2=Some(ValWord val) ->
evaluate(Yyz(strlit "set_account")[e1;e2],s)=(None,t) ->withdrawal_tables t bo arr idx w.
Proof.
intros M W Lo Hi A V Run;destruct(Y9z s t(strlit "set_account")e1 e2(Yh guestFn_set_account)addr val(proj1 M)ltac:(vm_compute;reflexivity)A V Run)
as(en & fin & rv & E & K & Va & Entry & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
exact(YzK fin t _ _ _ _ Exit(Yk78 en fin bo arr idx w addr val rv Me(YzK s en _ _ _ _ Entry W)Lo Hi K Va E)).
Qed.
End QQf.

Module QBj.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.


Import QoG Qbs.
Import QdV QaB.
Import Qn4 QWF Qs5.
Local Abbreviation optional_tail:=(Ymp(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import QlY Qam.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qcp Qwx Qgh.
Local Abbreviation opttail:=(Ymp(Yh guestFn_get_account_optional)).
Theorem Yaw6 {F} root(start s t:state 64 F)addr val:
reached root start opttail s -> code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(opttail,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists mark done_ fin rv,
Yl mark=Yl s /\Ya mark(strlit "addr")addr /\evaluate(YdR 8 "addr",mark)=(None,done_) /\
reached root start block_lookup_tail done_ /\evaluate(block_lookup_tail,done_)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin.
Proof.
intros At C Key Run.
destruct(YI4 _ _ _ _ _ _ _ _ _ _ At Run)as(vs & p & ls & rt & v & mid & last & A & L & _ & Get & Post & Tail & Final).
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YAJ st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "w"))))Skip)(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a")))),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "w")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Test in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;left;rewrite Final;exact Frame.
- change(evaluate(DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),after)=(Some(panSem.Return val),last))in Tail.
set(cont:=DecCall(strlit "a")One(strlit "get_pre_state_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))):prog 64).
assert(Go:reached root start cont after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Test;reflexivity]. }
assert(Fn:FLOOKUP Yi(strlit "get_pre_state_account_optional")=Some([(strlit "addr",One)],(pre,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
destruct(Yfgo root start after last _ _ _ _ _ addr _ val Go ltac:(rewrite Ca;exact Fn)K Tail)as(m & f & v' & Pre & A' & Entry & Body & Forward).
rewrite(proj2 installed_account_marks)in Body,Pre.
destruct(YaB(YdR 8 "addr")_ _ _ _ eq_refl Body)as(z & Mark & Rest).
right;exists m,z,f,v';split;[rewrite Entry;exact Frame|split;[exact A'|split;[exact Mark|split;[eapply reached_child;[exact Pre|apply seq_right_run;exact Mark]|split;[exact Rest|now rewrite Final,Forward]]]]].
Qed.
End QBj.

Module Qjx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import QaaL QYX QLh Q4H QjX Qc1 QaN Qai Qba Qby Qaf QG Qau.
Import Qp5 QnZ Qaob QdT QgG QZ.
Import Qck QeH QaD QaF5 QaEV QdD QaO QbI QaT QaL.
Import QaFP Qbx QaDi Qa4 Qar.
Import QCp QcV Qfy Qq3 Qah.
Import QfS QbT.
Import Qge.
Import QaAg QaEw Qie Qab.
Import QaO1 Qayi Qav Qak QY.
Import Qx8 Qbs Qa0.
Import QQf QT9 QaMM Qbe Qag QbN Qgh.
Import QBj Qip Qcp QaW Qaa Qn4.
Import QfE Qao Qcu QcA Qdw Qcm QfN QfW QaVW.
Import SourceSemantics.
Import Qcs.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k Yq1)(functions guestAst)&&keeps_key k Yq1 after_block_read)Yv2=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaj.
Local Opaque guestAst Yi.
Theorem Yde4 input ctxt s0 k en last bo arr idx w nib lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->withdrawal_tables en bo arr idx w ->
w2n(w_bs w)<=w2n bo ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n(w_bs w) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->withdrawal_tables last bo arr idx w.
Proof.
intros D start At St Order Nib Nlo U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof St as(hp & a & d & e & Hp & Al & Hi & Sk & J & Cap & Bs & Ts & Low & Key & Past & Gap & Fit & Floor & Bgap & Btend & Lr & Lw & Ls & End & Out & Bslot & Rd & Wr & Sto & Root & Sep & Gr).
assert(Old:forall x,w2n(w_bs w)<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:Yf4 en).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Yfjt en last bo arr idx w hp next St Hp H Align Span).
- intros key In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,en)C Check _ _ Run).
- exact Dom.
- intros b n x Header[Lo Hx];apply Old;destruct Header as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
- exists a,d,e;apply(YwA en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros row b n x In Seg[Lo Hx];destruct(Yc1 en hp row b n(proj1(proj1 Gr row In))Seg)as(L & R).
apply Old;[|lia];destruct In as[<-|[<-|[<-|[]]]];cbn[Yv YlX]in L;lia.
Qed.
End Qjx.

Module QgJ.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Lemma Yab5 {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
YaV last bs pl rows n bo arr tx log builder.
Proof.
intros(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)Hp H Align Span G T Dom Byte Old.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(YwA en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(Yc1 en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:YS(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybp;right;right;right;right;right;auto|exact Sg]. }
unfold YS in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia.
Qed.
End QgJ.

Module QzA.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Lemma tx_row_compatible r:List.In r tx_rows ->YMH r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Lemma YGD {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)hp stop:
YaR s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YaR t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YwA s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
pose proof(proj2(Yc1 s hp r b len(proj1(proj1 Gr r I))Seg));apply Keep;lia.
Qed.

Lemma YbuE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
YcR s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YcR t bs pl rows n bo arr tx log builder msg fence first.
Proof. exact(YGD s t bs tx msg fence first _ hp stop). Qed.
End QzA.

Module Qbo.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Lemma tx_row_compatible r:List.In r tx_rows ->YMH r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QgJ QzA.
Record table_heap_frame {F}(s t:state 64 F)(hp stop:word 64):Prop:={
table_heap_before:Yo s hp;
table_heap_after:Yo t stop;
table_heap_aligned:aligned 3 stop;
table_heap_span:w2n hp<=w2n stop<=w2n Yy;
table_block_pointer:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs");
table_transaction_pointer:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts");
table_memory_domain:memaddrs t=memaddrs s;
table_byte_order:be t=be s;
table_older_words:forall a,w2n a+8<=w2n hp ->memory t a=memory s a
}.
Lemma YBJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
YcR s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
YcR t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G[H E A Span B T D By W];exact(YbuE s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
Lemma Y3n {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
YaV s bs pl rows n bo arr tx log builder ->table_heap_frame s t hp stop ->
YaV t bs pl rows n bo arr tx log builder.
Proof. intros G[H E A Span B T D By W];exact(Yab5 s t bs pl rows n bo arr tx log builder hp stop G H E A Span B T D By(fun a _=>W a)). Qed.
Lemma Ya0K {F}(s t u:state 64 F)hp stop:
Yl u=Yl t ->table_heap_frame s t hp stop ->table_heap_frame s u hp stop.
Proof.
intros Eq[Ptr Stop Al Span B T Dom Byte Words].
assert(G:globals u=globals t)by exact(f_equal(@globals _ _)Eq).
assert(M:memory u=memory t)by exact(f_equal(@memory _ _)Eq).
assert(D:memaddrs u=memaddrs t)by exact(f_equal(@memaddrs _ _)Eq).
assert(E:be u=be t)by exact(f_equal(@be _ _)Eq).
constructor;unfold Yo in *;rewrite ?G,?D,?E;try assumption.
intros a Below;rewrite M;exact(Words a Below).
Qed.
End Qbo.

Module Qbf.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Lemma tx_row_compatible r:List.In r tx_rows ->YMH r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Lemma Ycu {F}(s:state 64 F)hp tab size stride a:
YWK s hp tab size stride a ->sourceBase<=w2n tab ->8<=stride ->
forall b n,YJE tab stride a b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp.
Proof.
intros(Min & Ak & An & Ao & End & (pos & next & live & slots & Layout & _))Low Str.
destruct Layout as((F0 & N0 & O0) & K0 & K1 & _).
change(2701131776<=w2n tab)in Low;intros b n[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcT in *;repeat split;nia.
Qed.
Lemma Yki {F}(s t:state 64 F)hp stop owns rows:
YcS s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->YV r b n ->YA b n a ->memory t a=memory s a) ->
YcS t stop owns rows.
Proof.
intros(Items & Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Ylh s t hp stop _ _ _(table_lanes r)_ Rep Grow Width eq_refl Dom Byte(fun b n a=>W r b n a In)).
Qed.
Lemma YTM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yki s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & Limit);apply Keep;lia.
Qed.

Import Qbo.
Lemma YHi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yak s bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame s t hp stop ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros G[H E A Span B T D By W];exact(YTM s t bs pl rows n bo arr tx log builder msg fence first hp stop G H E A Span B T D By W). Qed.
End Qbf.

Module Qjo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Definition YCM r a:=exists b n,YV r b n /\YA b n a.
Lemma Yjk1 {F}(s:state 64 F)r hp a:
let tab:=Yv r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=YcT arr in
Ybb s hp r ->YarG tab ns ord cap a ->YCM r a.
Proof.
intros tab arr ns ord cap(_ & _ & _ & Min & Ak & An & Ao & End & pos & next & live & slots & Layout & _).
change(YdP s tab(array_keys arr)ns ord pos(Yas r)(table_stride r)cap)in Layout.
destruct Layout as((Floor & NR & OR) & KF & KN & _).
intros[(off & Off & ->)|[(i & off & B & Off & ->)|(i & B & ->)]].
- exists tab,88;split;[left;auto|unfold YA;destruct Off as[->|[->| ->]];rewrite Yq by(pose proof(w2n_lt ns);lia);lia].
- exists ns,((cap+1)*32);split;[right;right;left;auto|unfold YA].
assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(YqO ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)B ltac:(lia)),Of;lia.
- exists ord,((cap+1)*8);split;[right;right;right;auto|unfold YA;rewrite(YMs ord i cap OR B);lia].
Qed.
Theorem YkPS {F}(s t:state 64 F)r hp root pos live tag ret:
let tab:=Yv r in let arr:=table_arrays_at r in let ns:=array_nodes arr in let ord:=array_order arr in let cap:=YcT arr in
Ybb s hp r ->YFk s tab ns ord root(n2w(Yas r))pos cap live tag ->0<w2n pos ->
code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
Yva(YCM r)(memory s)(memory t).
Proof.
intros tab arr ns ord cap Ready Index Pos Code T Run a Outside.
destruct(classical_dec(ret=ValWord(n2w 1)))as[->|Miss].
- change(holds(Yij a(memory s a))(memory t)).
apply(Yf9y s t tab ns ord root(n2w(Yas r))pos cap live tag _ Index Pos Code T Run);[|reflexivity].
intros x Eq J;change(x=a)in Eq;subst x;apply Outside;exact(Yjk1 s r hp a Ready J).
- pose proof(Ya07 s t ret Code Run Miss)as E;rewrite(f_equal(@memory 64 F)E:memory t=memory s);reflexivity.
Qed.
Import QaIe QcD QHy.
Theorem Yu7 {F}(s t:state 64 F)r hp ret:
Ybb s hp r ->code s=Yi ->Ya s(strlit "t")(Yv r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
Yva(YCM r)(memory s)(memory t).
Proof.
intros Ready Code T Run;pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & _ & _ & _ & _ & _ & _ & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Index & _)].
- pose proof(Ydtn s t _ ret Code T Empty Run)as ->.
pose proof(Ya07 s t _ Code Run ltac:(discriminate))as Eq.
intros a _;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity.
- exact(YkPS s t r hp root pos live tag ret Ready Index Pos Code T Run).
Qed.
End Qjo.

Module QzM.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qjo QaG Qbf Qk2 Qe0 QaL.
Lemma YazG r b n a:
Yat(fun c k=>c=b /\k=n)r ->YA b n a ->~YCM r a.
Proof. intros Sep[Lo Hi](c & k & Seg & L & H);destruct(Sep b n c k(conj eq_refl eq_refl)Seg);lia. Qed.
Theorem Yb9T {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
YcS s hp owns members ->List.NoDup(map Yv members) ->
memaddrs t=memaddrs s ->be t=be s ->Yva(YCM r)(memory s)(memory t) ->
YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r) ->
YcS t hp owns members /\
forall b n a,owns b n ->YA b n a ->memory t a=memory s a.
Proof.
intros members(Items & Pairs)Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yv r<>Yv q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yv prefix)(map Yv suffix)(Yv r)Unique);rewrite <-map_app,Eq;apply in_map;exact InRest. }
apply(Ylh s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Writes;apply(YazG r b n a);[|exact Cell].
intros c k d l[-> ->]S;exact(Pairs r q R Q Diff b n d l Seg S).
- intros b n a O Cell;apply Writes;apply(YazG r b n a);[|exact Cell].
intros c k d l[-> ->]S;exact(proj2(Items r R)b n d l O S).
Qed.
End QzM.

Module Qgr.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[YaC]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import QcP.
Theorem Ya6V {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YaR s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaR t bs tx msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros BsR TxR MsgR(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).
destruct(Yapa s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Yne s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(YbxC pre item post a)as Same;rewrite <-ListEq in Same.
destruct(Ya9T(old++fresh)warm _ Same)as(both & warm' & NewList & BothSame & WarmSame).
destruct(Ya9T old fresh _ BothSame)as(old' & fresh' & MidList & OldSame & TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(Y81 t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(Y81 t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(Y81 t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
* rewrite <-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qgr.

Module QkQ.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QcP.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Definition delete_family:=Ydv(List.map strlit["htab_find_leaf";"memeq"]).
Definition delete_keeps k:=forallb(Qah.entry_ok k delete_family)(functions guestAst) && keeps_key k delete_family(Yh guestFn_htab_del).
Lemma delete_globals_checked:List.forallb delete_keeps(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma delete_global_read {F}(s t:state 64 F)k ret:List.In k(List.map strlit["bs";"ts";"heap_ptr";"cur_cont"]) ->
code s=Yi ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I C E;pose proof delete_globals_checked as Check;rewrite forallb_forall in Check;specialize(Check k I).
apply Bool.andb_true_iff in Check as(Closed & Body);exact(Yao k delete_family Closed(_,s)C Body _ _ E).
Qed.
Theorem Ycz6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab ret:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaP s(owner_record o bs tx msg)row r ->Ybb s hp r ->
YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r)) ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros owns(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)Member Slot M T Run Post.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & r & post & ListEq & Bind);pose proof Bind as((_ & Field) & Size & Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
pose proof(proj1(proj1 Group r R))as Ready.
assert(Arg:Ya s(strlit "t")(Yv r))by(congruence).
pose proof(Yu7 s t r hp ret Ready(proj1 M)Arg Run)as Writes.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(Contents:YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss];[exact(Post Ok hp r H Bind Ready)|].
pose proof(Ya07 s t ret(proj1 M)Run Miss)as Eq.
destruct Ready as(Base & Width & Wide & Rep);apply(Ylh s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))).
intros;rewrite(f_equal(@memory 64 F)Eq:memory t=memory s);reflexivity. }
destruct(Yb9T s t hp owns pre r post Group Unique Dom(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Writes Contents)as(Kept & W).
split;[|split;[exact W|intros a High;apply Writes;intros(b & len & Seg & Lo & Hi);destruct Ready as(Base & Width & Wide & Rep);destruct(Ycu s hp _ _ _ _ Rep Base Wide b len Seg)as(_ & _ & End);lia]];rewrite <-ListEq in Kept,Unique.
assert(BsR:owns bs 80)by(left;left;left;auto).
assert(TxR:owns tx 72)by(left;right;auto).
assert(MsgR:owns fence(w2n first-w2n fence))by(right;auto).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Yne s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
exists hp,old,fresh,warm.
assert(Ptr:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")ret ltac:(cbn;auto)(proj1 M)Run);exact H).
split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(delete_global_read s t(strlit "bs")ret ltac:(cbn;auto)(proj1 M)Run);exact Bs|split;[rewrite(delete_global_read s t(strlit "ts")ret ltac:(cbn;auto)(proj1 M)Run);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
* exact(conj Kept(conj Unique Bounds)).
Qed.
End QkQ.

Module QjF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Definition Y3P:list N:=[0;64;104;184].
Definition Y5Y:=List.map strlit["charge_gas";"pc_add";"op_stop";"op_jumpdest"].
Example mark_slot_programs:
forallb(YcBP(Ydv Y5Y)Y3P)Y5Y=true /\
forallb(preserves_key(strlit "ev")5)Y5Y=true.
Proof. vm_compute;auto. Qed.
Definition Yg8g op:=
match YfR op dispatcher with
|Some(_,Some p)=>frame_writes(Ydv Y5Y)Y3P p && YoO p
|_=>false end.


Local Opaque dispatcher evaluate Yi.



Import Qre Qca.
End QjF.

Module Qqi.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qid.
Lemma YjHd {F}(s t:state 64 F)m parent gas bank ret:
Ya s(strlit "m")m -> Ya s(strlit "pm")parent -> Yake s gas bank ->
evaluate(YawQ,s)=(Some(panSem.Return ret),t) ->
forall addr,(forall off,off<176 ->addr<>(m+n2w off)%w) ->memory t addr=memory s addr.
Proof.
intros M P(Sc & G & B & (a & b & c & d & Quad) & tr & st & dis & Tr & St & Dis).
rewrite checked_message_program;intro E.
destruct(YbmW YbZa _ _ _ _ _ M Sc YetY E)as(v & Lv & Fv & T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(YcM _ _ _ _ _ _ T)as(w & Put & T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw & Gas & Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(YcM _ _ _ _ _ _ T1)as(x & Put1 & T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx & Bank & Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(YcM _ _ _ _ _ _ T2)as(y & Put2 & T3).
pose proof(YeJB x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybi _ _ _ _ Put2)as(Ly & _).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(YbmW Ybie _ _ _ _ _ My Sy YeQH T3)as(z & Lz & Fz & T4).
assert(L:locals z=locals s)by congruence.
destruct(Yen1 z t m parent tr st dis ret)as(actual & Read & -> & Depth & Ft);
try solve[unfold Ya;rewrite L;assumption];try exact T4.
intros addr Safe;rewrite Ft,Fz,Fy,Fx,Fw,Fv;try reflexivity;try(apply Safe;lia).
all:intros off In;apply Safe;cbn[YbZa Ybie List.map fst List.In]in In;intuition lia.
Qed.
Theorem YUk {F}(s t:state 64 F)fp sp gas bank ret:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
Yake s gas bank ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,w2n fp<=w2n m /\w2n m+176<=w2n sp /\
forall a,YwE m 176 a ->memory t a=memory s a.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(eval s(Ya7(strlit "ev")112)=Some pv)in Read.
destruct(YPI _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yb4d alloc u fp sp val C Sp Fp Ordered New)as(m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m /\ Ya entry(strlit "pm")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M & P).
exists m;split;[exact Low|split;[exact Room|intros addr Out]].
assert(Apart:forall off,off<176 ->addr<>(m+n2w off)%w).
{ intros off Hi Eq;unfold YwE in Out;subst addr;rewrite Yq in Out by(pose proof(w2n_lt sp);lia);lia. }
change(memory z addr=memory s addr);rewrite(YjHd entry z m parent gas bank ret M P
(YbWx s u parent m gas bank Args)Fields addr Apart).
exact(Clean addr Out).
Qed.
Import Qkw Qbq.
End Qqi.

Module QnL.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qid.
Import Qhw Qqi Qbq Qkw.
Definition YfC1:list(varname*shape):=[(strlit "caller",One);(strlit "target",One);(strlit "current_target",One);(strlit "gas",One);(strlit "reservoir",One);(strlit "value",Comb[One;One;One;One]);(strlit "data",One);(strlit "data_n",One);(strlit "code_address",One);(strlit "code",One);(strlit "code_n",One);(strlit "transfer",One);(strlit "is_static",One);(strlit "disable_pre",One)].
Example child_message_lookup:FLOOKUP Yi(strlit "child_message")=Some(YfC1,(Yh guestFn_child_message,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YIp {F}(s:state 64 F)vs p ls rt:
lookup_code Yi(strlit "child_message")vs=Some(p,(ls,rt)) ->
p=Yh guestFn_child_message /\exists gas bank,Yake(set_locals ls s)gas bank.
Proof.
unfold lookup_code;rewrite child_message_lookup;destruct(_ && _)%bool eqn:T;[|discriminate].
apply Bool.andb_true_iff in T as(_ & Types);apply bool_decide_spec in Types;unfold YfC1 in Types.
inversion Types as[|? scaller ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? starget ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? scurrent ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? sgas ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? sbank ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? svalue ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? sdata ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? slen ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? saddress ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? scode ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? scodelen ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? stransfer ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? sstatic ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? sdisable ? ? ty13 tail13];subst;clear tail12.
inversion tail13;subst.
intros[= <- <- <-];split;[reflexivity|].
destruct scaller as[[w0]| |];try discriminate ty0.
destruct starget as[[w1]| |];try discriminate ty1.
destruct scurrent as[[w2]| |];try discriminate ty2.
destruct sgas as[[w3]| |];try discriminate ty3.
destruct sbank as[[w4]| |];try discriminate ty4.
destruct(YH2 svalue(eq_sym ty5))as(a & b & c & d & ->).
destruct sdata as[[w6]| |];try discriminate ty6.
destruct slen as[[w7]| |];try discriminate ty7.
destruct saddress as[[w8]| |];try discriminate ty8.
destruct scode as[[w9]| |];try discriminate ty9.
destruct scodelen as[[w10]| |];try discriminate ty10.
destruct stransfer as[[w11]| |];try discriminate ty11.
destruct sstatic as[[w12]| |];try discriminate ty12.
destruct sdisable as[[w13]| |];try discriminate ty13.
exists w3,w4;split.
- intros k In;cbn[scalar_args List.map List.In]in In;repeat destruct In as[<-|In];try contradiction;eexists;reflexivity.
- split;[reflexivity|split;[reflexivity|split;[exists a,b,c,d|exists w11,w12,w13;repeat split];reflexivity]].
Qed.
End QnL.

Module QkI.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qik Qft.
Lemma YfpO {F}(s t:state 64 F)fp sp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(Yh guestFn_msg_new_scratch,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & sh & value & u & v & A & L & Alloc & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,YyY in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yya(n2w 176)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p & low & S & F0 & Above & Room & -> & Mem & Globals).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in S;rewrite Sp in S;injection S as <-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord low))in F0;rewrite Fp in F0;injection F0 as <-.
set(m:=Ypx(n2w 176)sp)in *;specialize(Room Ordered);change(w2n m+176<=w2n sp)in Room.
assert(Al:aligned 3 m=true)by(unfold m,Ypx;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yp5 _ _ _ _ _ _ Body)as(vs & p & lc & rt & rv & z & Args & Look & Clear & End).
cbn[extra.OPT_MMAP eval]in Args;rewrite M in Args;injection Args as <-.
destruct(Ydnl entry z m _ _ _ _(eq_trans Cu C)Look Al ltac:(pose proof(w2n_lt sp);lia)Clear)as(Restored & Clean).
pose proof(Yuw _ _ _ _ End)as V;change(FLOOKUP(locals entry) (strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply YLD in End;subst v;exists m;split;[reflexivity|split;[exact Above|split;[exact Room|]]].
change(globals z=globals s |+ (strlit "scratch_ptr",ValWord m));rewrite Restored;exact Globals.
Qed.
Example child_field_effects:
globals_check(fun _=>false)YawQ=true /\checked_return 48(strlit "m")YawQ=true.
Proof. vm_compute;auto. Qed.
Theorem YOX {F}(s t:state 64 F)fp sp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals t=globals s |+ (strlit "scratch_ptr",ValWord m).
Proof.
intros C Sp Fp Ordered E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(YfpO alloc u fp sp val C Sp Fp Ordered New)as(m & -> & Low & Room & G).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YauT 48 _ _(proj2 child_field_effects)entry z _ m M Fields)as Ret.
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C)).
pose proof(globals_check_sound(fun _=>false)ltac:(intros f H;discriminate H)YawQ(proj1 child_field_effects)entry z _ Code Fields)as Stable.
exists m;split;[exact Ret|split;[exact Low|split;[exact Room|]]].
change(globals z=globals s |+ (strlit "scratch_ptr",ValWord m));rewrite Stable;exact G.
Qed.
End QkI.

Module Qsy.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qri.Yoz Ybm.
Example child_binding_cut:prefix_target child_msg_mark[] (snd Yw8)=Some child_msg_site.
Proof. reflexivity. Qed.
Definition Ygnf:=grant(strlit "scratch_mark")(grant(strlit "frame_mem_mark")no_reads).
Lemma YaPm {F}:@read_env F Ygnf.
Proof.
apply YaBn;[apply YaBn;[apply YgZ|]|].
- apply(YaxJ no_reads _[] (Yh guestFn_frame_mem_mark)One);[vm_compute;reflexivity|apply YgZ|reflexivity].
- apply(YaxJ no_reads _[] (Yh guestFn_scratch_mark)One);[vm_compute;reflexivity|apply YgZ|reflexivity].
Qed.
Example child_prefix_is_read_only:Ylk Ygnf(before_mark child_msg_mark(snd Yw8))=true.
Proof. vm_compute;reflexivity. Qed.
End Qsy.

Module QtN.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qid.

Import Qqi QaM QJ QjN Qaf QcT QbA QnH Qa2 QqB Qac ProtectedGlobal.
Definition Yexb:=match Yfat with Seq _ tail=>tail|_=>Skip end.
Definition YiZH(p:prog 64):=match p with Seq(Store a _)_=>
match YyK(strlit "m")a with Some n=>n=?152|None=>false end|_=>false end.
Example handle_copy_path:prefix_target YiZH[strlit "m";strlit "disable_pre"]YawQ=Some Yexb.
Proof. vm_compute;reflexivity. Qed.
Example child_ev_check:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_child_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfHj {F}(s t:state 64 F)m ev dst src:
Ya s(strlit "m")m ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(Store(message_slot dst)(Ya7(strlit "ev")src),s)=(None,t) ->
Yj t m dst=Yj s ev src /\(forall a,a<>(m+n2w dst)%w ->memory t a=memory s a).
Proof.
intros M Ev Run;destruct(Yuk _ _ _ _ Run)as(v & R).
destruct(Ybai s _ _ _ R)as(h & tab & G & _ & C & ->);rewrite Ev in G;injection G as <-.
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ M)R Run)as(_ & Value & Other);rewrite C;auto.
Qed.
Lemma Yh83 {F}(s t:state 64 F)m ev disable ret:
Ya s(strlit "m")m ->Ya s(strlit "disable_pre")disable ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
(forall off,off=168 \/off=176 ->Ycwu m(ev+n2w off)%w[152;160;168]) ->
evaluate(Yexb,s)=(Some(panSem.Return ret),t) ->
ret=ValWord m /\Yj t m 152=Yj t ev 168 /\Yj t m 160=Yj t ev 176.
Proof.
intros M D Ev Sep Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & P & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(v & Q & Next).
destruct(YcM _ _ _ _ _ _ Next)as(z & W & End).
destruct(Ybi _ _ _ _ P)as(L & G);destruct(Ybi _ _ _ _ Q)as(L' & G').
destruct(YfHj s u m ev 152 168 M Ev P)as(A & K1).
destruct(YfHj u v m ev 160 176 ltac:(unfold Ya;rewrite L;exact M)ltac:(rewrite G;exact Ev)Q)as(B & K2).
destruct(local_store_frame v z m _ disable 168 ltac:(unfold Ya;rewrite L',L;exact M)ltac:(unfold Ya;rewrite L',L;exact D)W)as(Lz & _ & K3).
pose proof(Yuw _ _ _ _ End)as R;change(FLOOKUP(locals z)(strlit "m")=Some ret)in R;rewrite Lz,L',L,M in R;injection R as <-.
apply YLD in End;subst t;split;[reflexivity|].
change(Yj z m 152=Yj z ev 168 /\ Yj z m 160=Yj z ev 176).
unfold Yj in *;split.
- rewrite K3,K2 by frame_offsets;rewrite A;rewrite K3,K2,K1 by(apply Sep;cbn;auto).
reflexivity.
- rewrite K3 by frame_offsets;rewrite B;rewrite K3,K2 by(apply Sep;cbn;auto);reflexivity.
Qed.

Theorem YaTX {F}(s t:state 64 F)ev fp sp gas bank ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Yake s gas bank ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->
exists m,ret=ValWord m /\memaddrs s m /\ w2n fp<=w2n m /\w2n m+176<=w2n sp /\
Yj t m 152=Yj s ev 168 /\Yj t m 160=Yj s ev 176.
Proof.
intros C Ev Sp Fp Ordered ParentHi ParentRoom Args E;pose proof E as Whole.
pose proof(YbD(strlit "ev")_(Ybw(strlit "ev")8)_ child_ev_check s t _ C Whole)as EndEv.
destruct(YUk s t fp sp gas bank ret C Sp Fp Ordered Args Whole)as(other & _ & Bound & Outside).
assert(Parent:forall off,off<280 ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Outside;right;rewrite Yq by lia;lia. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv & last & Read & Body & ->).
change(eval s(Ya7(strlit "ev")112)=Some pv)in Read.
destruct(YPI _ _ _ Read)as([parent] & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(args & pc & ls & sh & val & u & z & V & L & New & Fields & ->).
injection V as <-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(Yb4d alloc u fp sp val C Sp Fp Ordered New)as(m & -> & Low & Room & Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m /\ Ya entry(strlit "pm")parent)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M & P).

change(evaluate(YawQ,entry)=(Some(panSem.Return ret),z))in Fields.
destruct(YgP _ _ _ _ handle_copy_path _ _ _ _ _(reached_root YawQ entry)Fields)
as(copy & lastCopy & Path & At & Slots & BodyCopy).
destruct(Yjy _ _ _ _ _ Path _ _ BodyCopy)as(end_ & End & Data);rewrite Fields in End;injection End as <-.
assert(Mc:Ya copy(strlit "m")m)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact M).
destruct(YbWx s u parent m gas bank Args)as(_ & _ & _ & _ & tr & st & dis & _ & _ & Dis).
assert(Dc:Ya copy(strlit "disable_pre")dis)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Dis).
assert(CopyG:globals z=globals lastCopy)by exact(f_equal(@globals 64 _)Data).
assert(CopyM:memory z=memory lastCopy)by exact(f_equal(@memory 64 _)Data).
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)C).
assert(Gc:FLOOKUP(globals copy)(strlit "ev")=Some(ValWord ev)).
{ rewrite <-Ev,<-EndEv;change(FLOOKUP(globals copy)(strlit "ev")=FLOOKUP(globals z)(strlit "ev"));rewrite CopyG.
symmetry;exact(YcRz(strlit "ev")Yexb eq_refl copy lastCopy _(YN _ _ Ce _ _ At)BodyCopy). }
destruct(Yh83 copy lastCopy m ev dis ret Mc Dc Gc ltac:(
intros off O j J Eq;apply(f_equal w2n)in Eq;assert(j<=168)by(cbn in J;intuition lia);
rewrite !Yq in Eq by(pose proof(w2n_lt sp);lia);lia)BodyCopy)as(Ret & First & Second).
assert(Dom:memaddrs s m).
{ destruct(YcM _ _ _ _ _ _ Fields)as(a & Put & _).
destruct(Yuk _ _ _ _ Put)as(x & X).
destruct(YPI _ _ _ X)as([n] & ->).
destruct(YbE _ _ _ _ _ _(Ybc entry _ _(n2w 0)M)X Put)as(Valid & _).
rewrite(proj1 WORD_ADD_0)in Valid;change(memaddrs u m)in Valid;rewrite(proj1(evaluate_invariants _ _ _ _ New))in Valid;exact Valid. }
exists m;split;[exact Ret|split;[exact Dom|split;[exact Low|split;[exact Room|]]]].
split.
- rewrite <-(Parent 168 ltac:(lia));change(Yj z m 152=Yj z ev 168);unfold Yj;rewrite CopyM;exact First.
- rewrite <-(Parent 176 ltac:(lia));change(Yj z m 160=Yj z ev 176);unfold Yj;rewrite CopyM;exact Second.
Qed.
End QtN.

Module QAx.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Definition child_msg_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Definition child_msg_site:=Qri.Yoz Ybm.
Example child_binding_cut:prefix_target child_msg_mark[] (snd Yw8)=Some child_msg_site.
Proof. reflexivity. Qed.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.



Import QsY.
End QAx.

Module QapU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QEU Q1i QcK Qgn QQ QaM QJ Qac QjN Qap Qak QbK QG Qab QaL QbA Qaj QnH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _)_ =>match YyK(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some Yauv.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QEU Q1i QcK Qgn QQ QaM QJ Qac QjN Qap Qak QbK QG Qab QaL QbA Qaj QnH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QBi QgB Qkw Qdr Qat QaX QhP Qmo QO4 QZ Qap QhI Qaw QaJ QiG QaF QbD Qa7 QXi QaC.
Import QacA QbF Qaf Qdd QdQ Qde QY QbP QbK QcW.
Local Transparent Yi.
Import QcDp QcK QBi QAX.
Theorem Yi3n input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_new)s ->
Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbK hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(Y8(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Y8(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child /\YbcX s msg t child /\YOB t child 168 264 /\YOB t child 176 272.
Proof.
intros D start At Msg Pointers Arenas Older Room Run FitCode Tables.
pose proof Pointers as(_ & Fp & Sp);pose proof Arenas as(_ & _ & Floor & Order & Upper & _).
destruct(Ygcg input ctxt s0 k s t msg ret D At Msg Run)
as(u & e & Site & R & _ & _ & Suffix & Publish).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=Yi)by exact(YN _ _ C _ _ At).
destruct(YcQ8 s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child & R' & (Low & Fit & _) & Gap);rewrite R in R';injection R' as <-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
assert(Old:w2n msg+176<=w2n fp)by lia.
pose proof(Yf0m s t msg fp sp _ _ _ ret(path_mapped _ _ _ _ Map At) (ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Arenas))))Empty Msg Fp Sp Order(or_introl Old)Room
(Ybo s msg 120)FitCode(Ybo s msg 40)(Ybo s msg 48)Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate || reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n(msg+n2w i)%w<w2n e)by(intros i I;rewrite Yq by lia;lia).
assert(Stable:forall i,i<=160 ->Y8(memory u)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;rewrite <-(Suffix _(YdJR e(msg+n2w i)%w ltac:(lia) (or_introl(MsgAbove i I)))).
rewrite Preserved by(rewrite Yq by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->YaIW e(msg+n2w i)%w /\YaIW e(Y8(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply YdJR;try lia.
- left;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite Yq by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_ & Handles & Pair);split;[unfold YbcX in *;destruct Handles as(A & B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
Theorem Yf6R input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbK hp fp sp ->
w2n msg+176<=scratchStart ->w2n msg+176<=dimword 64 ->w2n(Y8(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Y8(memory s)msg i)+32<=scratchStart) ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
YbcX s msg t child /\YOB t child 168 264 /\YOB t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeD input ctxt s0 k _ _ _(strlit "ev")D Site ltac:(cbn;auto))as(parent & Ev).
assert(Prev:YpE s)by exact(YeD input ctxt s0 k _ _ _(strlit "cur_cont")D Site ltac:(cbn;auto)).
destruct(Yarc s t parent kind msg ret Ev Prev Kind Msg Run)as(active & record & prev & Ret & Global & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv & last & Read & Body & ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as <-.
assert(Tick:=YYy _ _ _ _ _ _ _ _ Body).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & pc & ls & sh & val & u & z & Args & Look & New & Tail & ->).
assert(Arg:vs=[ValWord msg])by(cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists[ValWord msg];split;[exact Args|split;[exact Look|cbn[set_var set_locals clock]in *;lia]]. }
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(Yi3n input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e & -> & Handles & A & B).
destruct(YeuG entry u _ Ms New)as(e' & [= <-] & Arena & Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:Ya v(strlit "child")e)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=YWH _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as <-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:Y7 v)by exact(YcQ7 entry u _ Ms(ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered))))New Logic.I).
assert(Pv:YpE v)by exact(Yai4 _ entry u _ Prev New).
assert(P:Ya v(strlit "parent")parent /\Ya v(strlit "kind")kind /\Ya v(strlit "msg")msg)
by(unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P & K & M).
destruct(Yejm v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec & Cur & Gap & Keep).
destruct(Ydwq v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' & Cur' & Floor);rewrite Cur in Cur';injection Cur' as <-.
destruct Handles as(Addr & Stor).
change(Y8(memory v)e 168=Y8(memory s)msg 152)in Addr.
change(Y8(memory v)e 176=Y8(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(YdQo v z e rec _ 168 264(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_introl eq_refl))Addr A Dom Keep)as(Addr' & A').
destruct(YdQo v z e rec _ 176 272(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_intror eq_refl))Stor B Dom Keep)as(Stor' & B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.
End QapU.

Module QCu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QEU Q1i QcK Qgn QQ QaM QJ Qac QjN Qap Qak QbK QG Qab QaL QbA Qaj QnH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _)_ =>match YyK(strlit "e")a with Some n=> n=?168 |None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some Yauv.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QEU Q1i QcK Qgn QQ QaM QJ Qac QjN Qap Qak QbK QG Qab QaL QbA Qaj QnH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QBi QgB Qkw Qdr Qat QaX QhP Qmo QO4 QZ Qap QhI Qaw QaJ QiG QaF QbD Qa7 QXi QaC.
Import QacA QbF Qaf Qdd QdQ Qde QY QbP QbK QcW.
Local Transparent Yi.
Import QcDp QcK QBi QAX.
Import Qad QiP QapU QAR QBP QbfG Q4V QWX Qlm QiX Qb1.
End QCu.

Module Qbg.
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
Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Open Scope N_scope.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav QJ Qfb Qv6.
Import Qj3 QnL Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import alignment.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import SourceSemantics Parameters.
Import QAx Qqi.
Import QsY QCu QBP QAR Qad Qb1.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intro R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
Qed.
End Qbg.

Module Qf8.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QjW Qbc.
Lemma active_key_region bs pl rows n bo arr tx log builder:
Yda(Ybp bs pl rows n log bo arr builder tx)tx(YE bs)64.
Proof. left;right;right;right;left;left;left;split;reflexivity. Qed.
Lemma Y2C {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
let buf:=YE bs in
YaV s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
YaV t bs pl rows n bo arr tx log builder.
Proof.
intros buf(hp & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh;split;[unfold Yo;rewrite Gl;exact Ptr|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L E];apply W;left;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L E];apply W;right;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact Unique|split;[|exact Bounds]].
apply(YwA s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away buf 64 b len(active_key_region bs pl rows n bo arr tx log builder)Sg).
unfold YS in Away;apply W;lia.
Qed.
End Qf8.

Module Qrx.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import QlY.
Lemma Ya6e {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\
forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M G Low High Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Yba7 en fin bs pl rows n bo arr tx log builder true row(Yv item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+20<=dimword 64);lia) (Yxd bs pl rows n log bo arr builder tx addr 20 Low High Fit)Body)as(Done & Words).
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Qrx.

Module Qas8.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Import QbRN QpO QYV QfL QcD Qar Qa4 QcP Qgr.
Lemma YkxN {F}(s:state 64 F)hp r:
Yo s hp ->w2n hp<=w2n Yy ->Yay s hp r ->Ya2y s(Yv r).
Proof.
intros H Hi R;destruct R as(Base & Width & Str & Shape).
pose proof(proj2(YgU _ _ _ _ _ _ Shape Base Str(Yv r)88 ltac:(left;auto)))as Fit.
destruct Shape as(Min & Ak & An & Ao & End & [(Lay & Head & Nil)|(pos & next & Ready & Range & Count)]).
- exists hp,hp,(Yas r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|left]]]]].
eexists _,_,_,_;split;[exact Lay|split;[exact Head|split;[exact Nil|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
intros b n False;contradiction.
- exists hp,hp,(Yas r),(table_stride r);split;[exact H|split;[exact(proj2 Fit)|split;[lia|split;[exact Hi|split;[exact Width|right]]]]].
eexists _,_,_,_,pos,next;exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End))))))).
Qed.
Lemma Ydky {F}(s t:state 64 F)tab key value rv:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Ya2y s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M T K V(hp & limit & size & stride & H & Fit & Floor & Hi & W & Shape)E a High.
destruct Shape as[(ks & ns & ord & half & Lay & Head & Empty & Min & _ & _ & _ & End & _)|(ks & ns & ord & half & pos & next & R & Range & Count & Min & _)].
- apply(Ya3V s t tab(n2w 1)size stride ks ns ord(n2w 0)(2*half)_ rv M T V Empty Head ltac:(change(1<=2*half);lia)ltac:(change(0<2*half);lia)Lay E);right;lia.
- exact(YbMB s t tab hp ks ns ord pos size stride(2*half)next _ key rv R(proj1 Range)(proj2 Range)ltac:(lia)ltac:(lia)H ltac:(lia)Hi M T V K W E a High).
Qed.
Lemma YdKc {F}(s:state 64 F)bs tx msg fence first owns o row tab:
YaR s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->Ya2y s tab.
Proof.
intros(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)In Slot.
assert(Sel:exists item,List.In item((old++fresh)++warm) /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in In;cbn[owner_record].
- destruct(Ybg _ _ _ _ _ Block In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;left;apply in_or_app;left;apply in_elt|exact B].
- destruct(Ybg _ _ _ _ _ Tx In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;left;apply in_or_app;right;apply in_elt|exact B].
- destruct(Ybg _ _ _ _ _ Warm In)as(pre & item & post & -> & B);exists item;split;[apply in_or_app;right;apply in_elt|exact B]. }
destruct Sel as(item & I & ((_ & Field) & _));rewrite Slot in Field;injection Field as ->.
exact(YkxN s hp item H Limit(proj1(proj1 Group item I))).
Qed.
End Qas8.

Module QEH.
Import QlY.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import QaA Qgr Qbm.
Import Qrx.
Import QcP.
Import Qas8.
Definition YGr(owns:word 64->N->Prop)(a:word 64):=(exists b len,owns b len /\YA b len a) \/w2n Yy<=w2n a.
Lemma Y8q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)row key name:
mapped s ->YaR s bs tx msg fence first owns ->
List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->
YaR t bs tx msg fence first owns /\
forall a,YGr owns a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Query Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row)name tx(Yv item)key(proj1 M)Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaR en bs tx msg fence first owns)
by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(Ya6V en fin bs tx msg fence first owns transaction_fields row(Yv item)key(n2w 1)rv ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto)ltac:(apply Cover;right;auto)Ge Member Se Me T K V Fit Query Body)as(Done & Words).
pose proof(YdKc en bs tx msg fence first owns transaction_fields row(Yv item)Ge Member Se)as Live.
pose proof(Ydky en fin(Yv item)key(n2w 1)rv Me T K V Live Body)as High.
split;[change(YaR(Yl t)bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;destruct Obs as[(b & len & O & C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma Ycum {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)row key name:
mapped s ->YaR s bs tx msg fence first owns ->
List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->
YaR t bs tx msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M G Member Key Fit Q R;destruct(Y8q s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G Member Key Fit Q R)as(Keep & Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.


Lemma YbhU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)addr ret:
mapped s ->YaR s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,Yct addr 20 a ->exists b len,owns b len /\YA b len a) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaR t bs tx msg fence first owns /\
forall a,YGr owns a ->memory t a=memory s a.
Proof.
intros M G Fit Query Addr Run;pose proof G as(hp & old & fresh & warm & H & Al & End & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
set(row:=YaC).
assert(Member:List.In row(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old row Block Member)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Ge:YaR en bs tx msg fence first owns)
by(change(YaR(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Se:Yj en bs(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)bs(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(Ya6V en fin bs tx msg fence first owns block_fields row(Yv item)addr(n2w 1)rv ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto)ltac:(apply Cover;right;auto)Ge Member Se Me T K V Fit Query Body)as(Done & Words).
pose proof(YdKc en bs tx msg fence first owns block_fields row(Yv item)Ge Member Se)as Live.
pose proof(Ydky en fin(Yv item)addr(n2w 1)rv Me T K V Live Body)as High.
split;[change(YaR(Yl t)bs tx msg fence first owns);rewrite Exit;exact Done|].
intros a Obs;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;destruct Obs as[(b & len & O & C)|Above];[exact(Words b len a O C)|exact(High a Above)].
Qed.
Lemma YeOm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)addr ret:
mapped s ->YaR s bs tx msg fence first owns ->
w2n addr+20<=dimword 64 ->
(forall a,Yct addr 20 a ->exists b len,owns b len /\YA b len a) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaR t bs tx msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M G Fit Q Key R;destruct(YbhU s t bs pl rows n bo arr tx log builder msg fence first owns Cover addr ret M G Fit Q Key R)as(Keep & Word);split;[exact Keep|intros b len a O C;apply Word;left;exists b,len;auto].
Qed.
End QEH.

Module Q9b.
Import Qaq.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Lemma tx_row_compatible r:List.In r tx_rows ->YMH r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Lemma YdKb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l)hp stop buf size protected len:
YaR s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->owns protected len ->w2n protected<=w2n buf ->w2n buf+size<=w2n protected+len ->
YS buf size bs 80 ->YS buf size tx 72 ->YS buf size msg 176 ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n buf \/w2n buf+size<=w2n a) ->memory t a=memory s a) ->
YaR t bs tx msg fence first owns.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Ptr Stop Al Span BG TG Dom Byte Owned Begin End Ab At Am Keep.
assert(BsLo:88<=w2n bs)by(exact(proj1(Bounds bs 80(Cover _ _(or_introl(or_introl(or_introl(conj eq_refl eq_refl)))))))).
unfold YS in Ab,At,Am.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|split;[exact Unique|intros b l O;specialize(Bounds b l O);lia]].
apply(YwA s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len0 a I Seg[Low E].
destruct(proj1 Gr r I)as(Ready & Apart);pose proof(Yc1 s hp r b len0 Ready Seg)as(Slo & Shi).
specialize(Apart protected len b len0 Owned Seg);unfold YS in Apart.
destruct Ready as(Rlo & _);unfold sourceBase in Rlo;apply Keep;lia.
Qed.
End Q9b.

Module Qa6.
Import Qbc Qbm.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qf8 Qaz.
Import alignment.
Import QaA QEH Q9b QzA.
Definition Yah(bs tx:word 64):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n tx.
Import QcP.
Lemma YdKd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l):
let buf:=YE bs in YaR s bs tx msg fence first owns ->Yah bs tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
YaR t bs tx msg fence first owns.
Proof.
intros buf G(Lo & High)Gl Dom Byte W;pose proof G as(hp & old & fresh & warm & H & Al & Hi & Bf & Tf & Mf & _).
assert(Ht:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
change(w2n bs+80<=w2n buf)in Lo;change(w2n buf+64<=w2n tx)in High.
refine(YdKb s t bs pl rows n bo arr tx log builder msg fence first owns Cover hp hp buf 52 buf 64 G H Ht Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _(N.le_refl _)_ _ _ _ _).
- apply Cover;left;apply active_key_region.
- lia.
- right;exact Lo.
- left;lia.
- left;lia.
- intros a _ _;exact(W a).
Qed.


Lemma Ya6W {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l):
YaR s bs tx msg fence first owns ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YaR t bs tx msg fence first owns.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & warm & H & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(YGD s t bs tx msg fence first owns hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.


Lemma YjZM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YR bs pl rows n bo arr tx log builder fence first b l ->owns b l):
mapped s ->YaR s bs tx msg fence first owns ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
YaR t bs tx msg fence first owns /\forall a,YGr owns a ->memory t a=memory s a.
Proof.
intros M G addr Fit Key Run;set(row:=Build_record_table 40 52 56 8).
refine(Y8q s t bs pl rows n bo arr tx log builder msg fence first owns Cover row addr "k" M G ltac:(unfold row,tx_rows;cbn[List.In];tauto)Key ltac:(change(w2n addr+52<=dimword 64);lia)_ Run).
intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply Cover;left;apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia.
Qed.
End Qa6.

Module QeL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Definition YDL allow f:=arithmetic_reader 5 f || allow f.
Definition Yd9 allow:=YeM(arithmetic_read_only(arithmetic_reader 5))(YDL allow).
Local Opaque arithmetic_reader arithmetic_read_only YeM Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YtX p:Yd9 allow p=true ->YdX root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YP q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdX root start Lift p).
{ refine(YxF root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E _;apply(Same x t);[exact(Ydf _(YbP 5)q Pass x t r(YN _ _(proj1 mapped_start)_ _ At)E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbP 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QeL.

Module QOL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QeL.
Local Opaque arithmetic_reader arithmetic_read_only YeM Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Hypothesis YaO4:forall p,leaf p=true ->YdX root start P p.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->YcC root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma YfCi p:YeM leaf(YDL allow)p=true ->YdX root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u & Pu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u & Pu & Du & Bu & Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YP q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdX root start Lift p).
{ refine(YxF root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;split;[exact(YaO4 q Pass x r t At Px E Flow)|].
destruct(Run q x r t At E)as(D & B);auto.
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+ destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbP 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+ assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QOL.

Module QAE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaM QcQ Q21 QN QT QdH QaQ QQ Qre Qfc QdE Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yzg {F}(s:state 64 F):=FLOOKUP(locals s)(strlit "prep_snapshot")=FLOOKUP(globals s)(strlit "journal_n").
Lemma YkeF {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s YI7 caller /\Yl caller=Yl s /\Yzg caller /\
evaluate(YI7,caller)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YaQo)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YaQo Yaer panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Yaer s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(YAU _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & A & L & _ & Snap & R & E).
assert(M:memory t=memory last)by(eapply YbCT;[exact Run|exact A|exact L|exact Snap|exact E]).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yaes,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as <- <-|discriminate Snap].
destruct(Yacx _ _ _ _ _ _ _ _ _ R E)as(loaded & u & _ & R1 & B & Mu).
destruct(Yacx _ _ _ _ _ _ _ _ _ R1 B)as(v1 & z & _ & R2 & H & Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[exact H|congruence]]]].
unfold Yzg;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma YkeM {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(YI7,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,Yl en=Yl s /\ reached YI7 s YaX en /\
evaluate(YaX,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed /\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\ reached YI7 s YjZ handler /\
evaluate(YjZ,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YI7 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]YaX ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(YaX,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End QAE.

Module QcDw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qac QJ QaM QcQ Q21 QN QT QdH QaQ QQ Qre Qfc QdE Qag QG Qaf Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QAE Qgh QKy.
Lemma YkeG {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->
exists caller last,reached preparation s YI7 caller /\Yl caller=Yl s /\Yzg caller /\FLOOKUP(locals caller)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\
evaluate(YI7,caller)=(Some(panSem.Return ret),last) /\ Yl t=Yl last.
Proof.
intros C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YaQo)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YaQo Yaer panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s Yaer s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(YI4 _ _ _ _ _ _ _ _ _ _ At Run)as(vs & b & ls & rt & val & mid & last & A & L & _ & Snap & R & E & M).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(Yaes,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as <- <-|discriminate Snap].
destruct(Yc6v _ _ _ _ _ _ _ _ _ R E)as(loaded & u & R1 & B & Mu).
destruct(Yc6v _ _ _ _ _ _ _ _ _ R1 B)as(v1 & z & R2 & H & Mz).
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[exact H|congruence]]]]].
unfold Yzg;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;exact(eq_sym J).
Qed.
Lemma YkeN {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(YI7,s)=(Some(panSem.Return ret),t) ->
exists en failed exn handler,Yl en=Yl s /\ reached YI7 s YaX en /\
evaluate(YaX,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\
Yl handler=Yl failed /\FLOOKUP(locals handler)(strlit "prep_snapshot")=FLOOKUP(locals s)(strlit "prep_snapshot") /\FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\ reached YI7 s YjZ handler /\
evaluate(YjZ,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YI7 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(YaX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]YaX ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in *;destruct(evaluate(YaX,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_ && _)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S & V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]]].
Qed.
End QcDw.

Module Qb8M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import QeL.
Import QOL QiR Qak Qj8 QcDw Qi3 QaF.
Definition YeCO(p:prog 64):=match p with Assign Global k _=>bool_decide(k=strlit "journal_n")|_=>false end.






Local Opaque Yi guestAst evaluate.
End Qb8M.

Module QQo.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QaA QbC.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Definition owner_rows o:=match o with block_fields=>block_rows++[YaC]|transaction_fields=>tx_rows|warm_fields=>message_access_rows end.
Definition owner_record(o:message_table_owner)(bs tx msg:word 64):=match o with block_fields=>bs|transaction_fields=>tx|warm_fields=>msg end.
Import QcP.
Import Qb8M Qas8 Qgr QiR QaJ Qq3 QfS Qah ProtectedGlobal.
End QQo.

Module QQW.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX QMs Qbyx QgP.
Import Q2i QwH QOV QajA.
Import QcVh.
Theorem YkAV {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab free next cap stride -> free<>n2w 0 -> Ykm s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Yfa t nodes free 0(n2w 0).
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

destruct(Head 72 free(or_introl eq_refl))as(Fd & Fv).
destruct(Ycfv entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz & Changed).
destruct(YbB6 entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>72 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YZS pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
exact(YfGu pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail).
Qed.
End QQW.

Module QQF.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX QMs Qbyx QgP.
Theorem Yb8s {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab free next cap stride -> free<>n2w 0 -> Ykm s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ globals t=globals s /\ Ydj t tab successor next cap stride /\
YdP t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

destruct(Head 72 free(or_introl eq_refl))as(Fd & Fv).
destruct(Ycfv entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz & Changed).
destruct(YbB6 entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>72 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(YetD pre fin tab free successor next size stride keys nodes order pos cap value ret
Cp Tp(YaS _ _ _)Vp HeadP LayoutP Ix P Tail)as(Id & Gl & Hf & Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End QQF.

Module QQp.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX QMs Qbyx QgP.
Import Q2i QwH QOV QajA.
Theorem Yc4Q {F} (s t:state 64 F)tab free successor next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab free next cap stride -> free<>n2w 0 -> Ykm s nodes free 0 successor -> w2n free<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Ykm t nodes free 24(n2w(size*8)) /\ memory t(Ye8 order pos)=Word free /\ Yfa t nodes free 16 pos /\
(forall off w,off+8<=88 ->off<>24 ->off<>72 ->Yaj s tab off w ->Yaj t tab off w) /\
forall a,w2n nodes<=w2n a ->~YTo nodes free a ->a<>Ye8 order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Link Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

destruct(Head 72 free(or_introl eq_refl))as(Fd & Fv).
destruct(Ycfv entry z tab nodes free successor id(proj1 M)N Link eq_refl Fd Fv Nonzero Node)as(Gz & Changed).
destruct(YbB6 entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>72 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab successor next cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
2,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact Fd|exact Changed]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YZS pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
destruct(YfGr pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as(Tag & Entry & Back).
rewrite word_mul_n2w in Tag.
split;[exact Tag|split;[exact Entry|split;[exact Back|split]]].
- intros off w Limit CountOff FreeOff Slot.
destruct(YdDj pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as(_ & Frame).
destruct(Post off w Limit FreeOff Slot)as(Dom & Cell).
split;[change(memaddrs fin(tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Dom|change(Yj fin tab off=Word w);rewrite Frame by assumption;exact Cell].
- intros a Above Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(YfGt pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail a Above Out E D).
Qed.
End QQp.

Module QcVi.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.
Import QMs Qbyx Qr4 Qvx QgP.
Import Qra QPp.
Import QatH Qavq QLr.
Lemma YfRh nodes cap(i j:word 64):
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->i<>j ->
YbJ nodes i(n2w 0)<>YbJ nodes j(n2w 0).
Proof.
intros Room I J Diff E;apply Diff;apply word_eq_w2n;apply(f_equal w2n)in E.
rewrite(YqO nodes i(n2w 0)cap Room I ltac:(reflexivity)),(YqO nodes j(n2w 0)cap Room J ltac:(reflexivity))in E;lia.
Qed.
Theorem YgRZ {F}(s:state 64 F)tab nodes frontier live slots i cap:
YuG s tab nodes frontier live slots ->live i ->0<w2n i<w2n frontier ->
YuJ tab nodes cap ->w2n frontier<=cap+1 ->
YuG(set_memory(YUz(memory s)tab nodes i)s)tab nodes frontier(fun j=>live j /\ j<>i)(i::slots).
Proof.
intros([Domain Head] & Unique & All & Links)Live I Sep Limit.
rewrite Forall_forall in All.
assert(Header:(tab+n2w 72)%w<>YbJ nodes i(n2w 0)).
{ apply(Yyl tab nodes cap i(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)). }
assert(H:theWord(memory s(tab+n2w 72)%w)=Yri slots)by(unfold Yj in Head;rewrite Head;reflexivity).
assert(Fresh:~List.In i slots)by(intro In;exact(proj2(All i In)Live)).
split;[split;[exact Domain|unfold Yj,YUz,YOt;cbn[set_memory memory Yri hd];unfold combin.UPDATE;destruct(decide _);congruence]|].
split;[now constructor|split].
- constructor;[split;[exact I|tauto]|rewrite Forall_forall;intros j In;destruct(All j In);split;tauto].
- split.
+ unfold Yfa,YUz,YOt;cbn[set_memory memory];unfold combin.UPDATE;repeat destruct(decide _);congruence.
+ apply(YakF s _ nodes slots Links);intros j J.
destruct(All j J)as(B & Dead);assert(D:j<>i)by(intro E;subst j;contradiction).
assert(Header2:(tab+n2w 72)%w<>YbJ nodes j(n2w 0)).
{ apply(Yyl tab nodes cap j(n2w 0)72 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)). }
destruct Sep as(_ & Room & _);pose proof(YfRh nodes cap j i Room ltac:(lia)ltac:(lia)D)as Apart.
cbn[set_memory memory];unfold YUz,YOt;unfold combin.UPDATE;repeat destruct(decide _);congruence.
Qed.
End QcVi.

Module QQb.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.
Import QMs Qbyx Qr4 Qvx QgP.
Import Qra QPp.
Import QatH Qavq QLr.
Import QcVi Qa7.
Lemma YgDW {F}(s:state 64 F)tab nodes frontier live slots a v:
YuG s tab nodes frontier live slots ->(tab+n2w 72)%w<>a ->
(forall j,List.In j slots ->YbJ nodes j(n2w 0)<>a) ->
YuG(set_memory(YOt(memory s)a v)s)tab nodes frontier live slots.
Proof.
intros([D H] & U & Safe & Links)Head Cells;split;[split;[exact D|unfold Yj,YOt,combin.UPDATE in *;cbn[set_memory memory];destruct(decide _);congruence]|].
split;[exact U|split;[exact Safe|apply(YakF s _ nodes slots Links)]].
intros j J;specialize(Cells j J);cbn[set_memory memory];unfold YOt,combin.UPDATE;destruct(decide _);congruence.
Qed.
Lemma YeRV nodes cap(i j:word 64)off:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->off=8 \/off=16 ->
YbJ nodes i(n2w 0)<>YbJ nodes j(n2w off).
Proof.
intros Safe I J[->| ->]E;apply(f_equal w2n)in E;
rewrite(YqO nodes i(n2w 0)cap Safe I ltac:(reflexivity))in E.
- rewrite(YqO nodes j(n2w 8)cap Safe J ltac:(reflexivity))in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+8)in E;lia.
- rewrite(YqO nodes j(n2w 16)cap Safe J ltac:(reflexivity))in E;change(w2n nodes+w2n i*32+0=w2n nodes+w2n j*32+16)in E;lia.
Qed.
Theorem YkGV {F}(s:state 64 F)tab nodes frontier live slots parent grand sibling leaf cap:
YuG s tab nodes frontier live slots ->YuJ tab nodes cap ->w2n frontier<=cap+1 ->
live parent ->live sibling ->live leaf ->leaf<>parent ->
0<w2n parent<w2n frontier ->0<w2n leaf<w2n frontier ->w2n sibling<=cap ->w2n grand<=cap ->
YuG(set_memory(YUz(Yaho(memory s)tab nodes parent grand sibling)tab nodes leaf)s)
tab nodes frontier(fun i=>(live i /\i<>parent) /\i<>leaf)(leaf::parent::slots).
Proof.
intros Pool Sep Next P S L Diff PB LB SB GB.
pose proof Pool as(_ & _ & Valid & _);rewrite Forall_forall in Valid.
set(m1:=YOt(memory s)(YbJ nodes sibling(n2w 0))grand).
set(s1:=set_memory m1 s).
assert(A:YuG s1 tab nodes frontier live slots).
{ apply(YgDW s tab nodes frontier live slots _ grand Pool).
- apply(Yyl tab nodes cap sibling(n2w 0)72 Sep SB ltac:(reflexivity)ltac:(reflexivity)).
- intros j In;destruct(Valid j In)as(B & Dead).
apply(YfRh nodes cap j sibling(proj1(proj2 Sep))ltac:(lia)SB);intro Eq;subst j;contradiction. }
set(a:=YaJ6 m1 tab nodes parent grand).
set(s2:=set_memory(YOt m1 a sibling)s1).
assert(B:YuG s2 tab nodes frontier live slots).
{ apply(YgDW s1 tab nodes frontier live slots a sibling A).
- unfold a,YaJ6;destruct(bool_decide(grand=n2w 0));[intro E;apply Ydg in E;[lia|reflexivity|reflexivity]|].
destruct(bool_decide _);[exact(Yyl tab nodes cap grand(n2w 8)72 Sep GB ltac:(reflexivity)ltac:(reflexivity))|exact(Yyl tab nodes cap grand(n2w 16)72 Sep GB ltac:(reflexivity)ltac:(reflexivity))].
- intros j In;pose proof(proj1(Valid j In))as Bound;unfold a,YaJ6;destruct(bool_decide(grand=n2w 0)).
+ intro E;exact(Yyl tab nodes cap j(n2w 0)56 Sep ltac:(lia)ltac:(reflexivity)ltac:(reflexivity)(eq_sym E)).
+ destruct(bool_decide _);[exact(YeRV nodes cap j grand 8(proj1(proj2 Sep))ltac:(lia)GB(or_introl eq_refl))|exact(YeRV nodes cap j grand 16(proj1(proj2 Sep))ltac:(lia)GB(or_intror eq_refl))]. }
pose proof(YgRZ s2 tab nodes frontier live slots parent cap B P PB Sep Next)as Released.
exact(YgRZ _ tab nodes frontier _(parent::slots)leaf cap Released(conj L Diff)LB Sep Next).
Qed.
End QQb.

Module QQ7.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QlD Qmi Qk3 Qjd QkU QY.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA QeQ Qco.
Import QMs Qbyx Qr4 Qvx QgP.
Import Qra QPp.
Import QatH Qavq QLr.
Import QcVi Qa7.
Import QQb QiL Qja QNk QMS QIC.




Lemma YadQ {F}(s t:state 64 F)tab nodes frontier live slots:
memory t=memory s ->memaddrs t=memaddrs s ->YuG s tab nodes frontier live slots ->
YuG t tab nodes frontier live slots.
Proof.
intros Mem Dom([D V] & U & All & Links);split;[split;[rewrite Dom;exact D|unfold Yj in *;rewrite Mem;exact V]|].
split;[exact U|split;[exact All|apply(YakF s t nodes slots Links);intros;now rewrite Mem]].
Qed.
End QQ7.

Module QaPM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QQb Qra QQ7 QVm.
Lemma Yke6 m tab leaf cap:
let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in
let pos:=Yfz m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in
YlR tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Ye8 order last)))<=cap ->
Y8(YSl m tab leaf)tab 72=Y8 m tab 72.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(Ye8 order last)))in *.
pose proof(Yyl tab nodes cap moved(n2w 16)72(Y8G _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as A.
destruct R as(T & N & O).
assert(B:(tab+n2w 72)%w<>Ye8 order pos).
{ intro E;apply(f_equal w2n)in E;rewrite(YMs _ _ _ O P),Yq in E;pose proof(w2n_lt order);lia. }
unfold YSl;fold nodes last;change(theWord(m(YbJ nodes leaf(n2w 16))))with pos.
unfold Y8 at 1;rewrite Yxe by frame_offsets;unfold Ya9B;fold order moved;unfold YaKZ;
destruct(bool_decide(pos=last));[reflexivity|rewrite Yxe by exact A;rewrite Yxe by exact B;reflexivity].
Qed.
Theorem YjOb {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Yfz m nodes leaf 0 in let sib:=YaoJ m nodes leaf p in
YFk s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->YaHN m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
forall frontier slots,YuG s tab nodes frontier live slots ->w2n frontier<=cap+1 ->
(forall i,live i ->0<w2n i<w2n frontier) ->
YuG(set_memory(YGM m tab leaf)s)tab nodes frontier(YS1 live p leaf)(leaf::p::slots).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R & Cap & _ & [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & Tree & Slots).
pose proof Tree as(Order & RootLive & Idx & Leaves).
assert(N:Y8 m tab 40=nodes)by(unfold m,Y8,Yj in *;rewrite Nodes;reflexivity).
assert(O:Y8 m tab 48=order)by(unfold m,Y8,Yj in *;rewrite Ord;reflexivity).
assert(K:Y8 m tab 24=current)by(unfold m,Y8,Yj in *;rewrite Count;reflexivity).
assert(H:Y8 m tab 56=root)by(unfold m,Y8,Yj in *;rewrite Root;reflexivity).
destruct(Ycqm s nodes root bits live tag leaf Order Links L Nonroot)as(P & IP & Sib & Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=Yfz m nodes p 0).
set(ready:=YSl m tab leaf).
destruct(Leaves leaf L Leaf)as(PB & _);change(w2n(Yfz m nodes leaf 16)<=cap)in PB.
destruct(Entries _(Ya7j current Pos))as(moved & Cell & ML & MT & MP).
assert(M:w2n(theWord(m(Ye8 order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx _ ML)).
assert(Head:Y8 ready tab 56=root)by(rewrite <-H;apply(Ycwd _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->Yfz ready nodes i 0=Yfz m nodes i 0).
{ intros i I;rewrite <-N;apply(YdNa _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->YaAh off ->Yfz ready nodes i off=Yfz m nodes i off).
{ intros i off V Internal Lane;rewrite <-N;apply(YgFU _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:YaoJ ready nodes leaf p=sib).
{ unfold sib,YaoJ;change(theWord(ready(YbJ nodes p(n2w 8))))with(Yfz ready nodes p 8);
change(theWord(ready(YbJ nodes p(n2w 16))))with(Yfz ready nodes p 16);
rewrite(Kid _ 8 P IP(or_introl eq_refl)),(Kid _ 16 P IP(or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g /\tag g<>bits /\(Yfz m nodes g 8=p \/Yfz m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap)by(destruct(classical_dec(g=n2w 0))as[->|D];[apply N.le_0_l|exact(Idx _(proj1(Grole D)))]).
assert(Final:YGM m tab leaf=YUz(Yaho ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with |- _ = ?rhs =>change(YapW ready tab(Y8 m tab 40)leaf=rhs)end;rewrite N;unfold YapW;rewrite Head.
destruct(bool_decide(leaf=root))eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold YbTy;fold(Yfz ready nodes leaf 0);rewrite(Pr leaf(Idx _ L));
fold p;fold(Yfz ready nodes p 0);rewrite(Pr p(Idx _ P));fold g.
lazymatch goal with |- _ = ?rhs =>change(YUz(Yaho ready tab nodes p g(YaoJ ready nodes leaf p))tab nodes leaf=rhs)end;rewrite SibReady;reflexivity. }
intros frontier slots Pool Max Bound.
assert(Prepared:YuG(set_memory ready s)tab nodes frontier live slots).
{ destruct Pool as([Domain Val] & Unique & All & PoolLinks);split.
- split;[exact Domain|change(ready(tab+n2w 72)%w=Word(Yri slots))].
rewrite(loaded_word ready(tab+n2w 72)%w);f_equal;change(Y8 ready tab 72=Yri slots).
unfold ready;rewrite(Yke6 m tab leaf cap);[unfold Y8,Yj in *;unfold m;rewrite Val;reflexivity| | |];rewrite ?N,?O,?K;assumption.
- split;[exact Unique|split;[exact All|apply(YakF s(set_memory ready s)nodes slots PoolLinks)]].
intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In))as Range.
change(ready(YbJ nodes i(n2w 0))=m(YbJ nodes i(n2w 0))).
rewrite(loaded_word ready _),(loaded_word m _);f_equal;apply Pr;lia. }
rewrite Final.
assert(Ne:leaf<>p)by(intro Eq;apply IP;rewrite <-Eq;exact Leaf).
pose proof(YkGV(set_memory ready s)tab nodes frontier live slots p g sib leaf cap Prepared
(Y8G _ _ _ _ R)Max P(proj1 Sib)L Ne(Bound _ P)(Bound _ L)(Idx _(proj1 Sib))GB)as Out.
destruct Out as(Header & U & Good & Q);split;[exact Header|split;[exact U|split;[|exact Q]]].
eapply Forall_impl;[|exact Good];intros i[B Dead];split;[exact B|unfold YS1;tauto].
Qed.
End QaPM.

Module QcDx.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX.
Import QgP.

Import QbvL.
Import QaJy QayG QGK QaoU QmM QZn Qac QaP.
Import QbmK QaZF QbkQ QbbH.
Import QaXD Qa6t Qjd.
Import Qabc Q66 Qk3 QYB QYM QvE QX4 QMh.
Import QcpH.
Import QiL Q8k Q3Z QaEv.
Section Paths.
Context(old new:word 64->N->word 64)(tag:word 64->word 64)(bits:word 64)(survives:word 64->Prop).
Hypothesis edge:forall i(side:bool),survives i ->tag i<>bits ->
let off:=if side then 16 else 8 in survives(new i off) /\child_path old tag bits(old i off)(new i off).
Lemma YgdH a b c:child_path old tag bits a b ->child_path old tag bits b c ->child_path old tag bits a c.
Proof. intros Left Right;induction Left;[exact Right|eapply below_child;eauto]. Qed.
Lemma YiGo a b:child_path new tag bits a b ->survives a ->survives b /\child_path old tag bits a b.
Proof.
intro Path;induction Path as[i|i side c leaf Internal Next Tail IH];intro At;[split;[exact At|constructor]|].
destruct(edge i side At Internal)as(C & Via);cbn zeta in C,Via;rewrite Next in C,Via;destruct(IH C)as(End & More).
split;[exact End|eapply below_child;[exact Internal|reflexivity|eapply YgdH;[exact Via|exact More]]].
Qed.
End Paths.
Theorem YhRP {F}(s t:state 64 F)nodes bits(live survives:word 64->Prop)tag stored:
(forall i,survives i ->live i) ->
(forall i(side:bool),survives i ->tag i<>bits ->let off:=if side then 16 else 8 in
survives(YjY t nodes i off) /\below s nodes tag bits(YjY s nodes i off)(YjY t nodes i off)) ->
(forall i q,survives i ->tag i=bits ->w2n q<w2n bits ->Yc6 t(stored i)q=Yc6 s(stored i)q) ->
(forall i,live i ->w2n(tag i)<=w2n bits) ->
YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->
YMv t nodes survives tag stored bits /\YRa t nodes survives tag stored bits.
Proof.
intros Sub Edge Keys Bound Partition Prefix.
set(expand:=YiGo(YjY s nodes)(YjY t nodes)tag bits survives Edge).
split.
- intros i side leaf At Int Leaf Path;destruct(Edge i side At Int)as(C & Via);destruct(expand _ _ Path C)as(L & Tail).
assert(Q:w2n(tag i)<w2n bits)by(pose proof(Bound i(Sub i At));assert(w2n(tag i)<>w2n bits)by(intro E;apply Int;rewrite <-(n2w_w2n(tag i)),<-(n2w_w2n bits),E;reflexivity);lia).
rewrite(Keys leaf _ L Leaf Q);apply(Partition i side leaf(Sub i At)Int Leaf).
exact(YgdH _ _ _ _ _ _ Via Tail).
- intros i x y At X Y A B q Q;destruct(expand _ _ A At)as(L & P);destruct(expand _ _ B At)as(R & T).
assert(Small:w2n q<w2n bits)by(pose proof(Bound i(Sub i At));lia).
rewrite(Keys x _ L X Small),(Keys y _ R Y Small);exact(Prefix i x y(Sub i At)X Y P T q Q).
Qed.
End QcDx.

Module QaPN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QQb Qra QQ7.
Import QIC QcDx QHy Q3Z Q8k Qk3 QbWM QVm.
Theorem YjN8 {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf stored:
let bits:=(bytes*n2w 8)%w in let m:=memory s in let after:=set_memory(YGM m tab leaf)s in
let p:=Yfz m nodes leaf 0 in let new:=YS1 live p leaf in
YHM s tab nodes order root bytes current cap live tag ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
(forall i q,new i ->tag i=bits ->w2n q<w2n bits ->Yc6 after(stored i)q=Yc6 s(stored i)q) ->
YMv s nodes live tag stored bits ->YRa s nodes live tag stored bits ->
YMv after nodes new tag stored bits /\YRa after nodes new tag stored bits.
Proof.
intros bits m after p new Linked Pos L Tag Ne Keys.
pose proof Linked as(T & Links & Entries);pose proof T as(_ & _ & _ & _ & _ & _ & _ & (Ord & _) & _).
pose proof(Yenm s tab nodes order root bytes current cap live tag leaf Linked Pos L Tag Ne)as((_ & _ & _ & _ & _ & _ & _ & (Ord' & _) & _) & _).
pose proof(YcT1 s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag Ne)as(_ & _ & _ & Children).
set(sib:=YaoJ m nodes leaf p);fold m bits after p new sib in Children,Ord'.
destruct(Ycqm s nodes root bits live tag leaf Ord Links L Ne)as(P & Internal & Surv & _);fold m p sib in P,Internal,Surv.
apply(YhRP s after nodes bits live new tag stored);[intros i H;exact(proj1 H)| |exact Keys|intros i H;exact(proj1(proj2(Ord i H)))].
intros i side I Br;set(off:=if side then 16 else 8).
assert(Off:YaAh off)by(destruct side;[right|left];reflexivity).
assert(N:YjY after nodes i off=Y7m p sib(YjY s nodes i off))by(exact(Children i off I Br Off)).
split.
- destruct(proj2(proj2(Ord' i I))Br)as(l & h & LL & HH & VL & VH & _).
destruct side;unfold off;[rewrite(link_value _ _ _ _ _(proj1 HH));exact VH|rewrite(link_value _ _ _ _ _(proj1 LL));exact VL].
- rewrite N;unfold Y7m;destruct(bool_decide(YjY s nodes i off=p))eqn:E;[|apply below_self].
apply bool_decide_spec in E;rewrite E;unfold sib,YaoJ.
destruct(bool_decide _);[apply(below_child _ _ _ p true _ _ Internal eq_refl)|apply(below_child _ _ _ p false _ _ Internal eq_refl)];apply below_self.
Qed.
End QaPN.

Module QaPO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Lemma Yjm8 tab keys ns ord cap stride a:
YlR tab ns ord cap ->w2n tab+88<=w2n keys ->w2n keys+(cap+1)*stride<=w2n ns ->
YA keys((cap+1)*stride)a ->~YarG tab ns ord cap a.
Proof.
intros(Floor & NR & OR)KF KN(L & H) [(off & Off & Eq)|[(i & off & B & Off & Eq)|(i & B & Eq)]];apply(f_equal w2n)in Eq.
- destruct Off as[->|[->| ->]];rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia.
- assert(Of:w2n(n2w off:word 64)=off)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Small:off<=16)by(destruct Off as[->|[->| ->]];lia).
rewrite(YqO ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)B ltac:(lia)),Of in Eq;lia.
- rewrite(YMs ord i cap OR B)in Eq;lia.
Qed.
Theorem YipD {F}(s:state 64 F)tab ks ns ord root size pos stride lanes cap live tag leaf i q:
let capbits:=n2w(size*8):word 64 in let addr:=QkU.slot_address ks i stride in
YFk s tab ns ord root(n2w size)pos cap live tag ->
YdP s tab ks ns ord pos size stride cap ->aligned 3 ks ->stride=8*lanes ->
0<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->w2n i<=cap ->w2n q<w2n capbits ->
Yc6(set_memory(YGM(memory s)tab leaf)s)addr q=Yc6 s addr q.
Proof.
intros bits addr T Layout Ak Step Pos L Tag I Q.
destruct Layout as(R & KF & KN & Pc & Small & _).
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(YbOW ks i size stride lanes cap Ak Step Small I Fit)as(_ & Cells).
assert(A:addr=(ks+i*n2w stride)%w).
{ unfold addr,QkU.slot_address,byte_offset;rewrite <-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Q;rewrite w2n_n2w in Q;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
assert(Same:forall a,Yct addr size a ->YGM(memory s)tab leaf a=memory s a).
{ intros a K;apply(YdAe s tab ns ord root(n2w size)pos cap live tag leaf(Yij a(memory s a))T L Tag Pos);[|reflexivity].
intros x Eq Z;change(x=a)in Eq;subst x;eapply(Yjm8 tab ks ns ord cap stride a R KF KN);[apply Cells;now rewrite <-A|exact Z]. }
unfold Yc6,Yg7,mem_load_byte;cbn[memory be memaddrs set_memory];rewrite Same;[reflexivity|exists(w2n q/8);auto].
Qed.
End QaPO.

Module QFL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Import Q3Z QaPM QaPN QaPO QVm Qra Qal3 QaCe QaEv Qaja QHy QPK Qds QcD Qk2.
Definition YqJ {F}(s:state 64 F)r pos next live tag slots root:=
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
YdP s tab ks ns ord pos size stride cap /\Ydj s tab(Yri slots)next cap stride /\
YuG s tab ns next live slots /\YsZ pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
YHM s tab ns ord root(n2w size)pos cap live tag /\
YMv s ns live tag(fun i=>QkU.slot_address ks i stride)(n2w(size*8)) /\
YRa s ns live tag(fun i=>QkU.slot_address ks i stride)(n2w(size*8)).
Theorem Yk5v {F}(s:state 64 F)r pos next live tag slots root leaf:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in
let after:=set_memory(YGM(memory s)tab leaf)s in let p:=Yfz(memory s)ns leaf 0 in
aligned 3(array_keys a) ->1<w2n pos ->live leaf ->tag leaf=(n2w size*n2w 8)%w ->leaf<>root ->
YqJ s r pos next live tag slots root ->
YqJ after r(pos-n2w 1)%w next(YS1 live p leaf)tag(leaf::p::slots)(Y8(memory after)tab 56).
Proof.
intros a ns tab size after p Ak Count L Tag Ne(Layout & Head & Pool & Bal & Nx & Bound & Linked & Part & Pref).
set(ks:=array_keys a);set(ord:=array_order a);set(cap:=YcT a);set(stride:=table_stride r).
change(YdP s tab ks ns ord pos size stride cap)in Layout.
pose proof Layout as(R & KF & KN & C & Width & Len & Str & Keys & Nodes & OldCount & Ord).
pose proof Linked as(Index & Parents & Entries).
assert(Pos:0<w2n pos)by lia.
pose proof(Yenm s tab ns ord root(n2w size)pos cap live tag leaf Linked Pos L Tag Ne)as Tree.
pose proof(YjOb s tab ns ord root(n2w size)pos cap live tag leaf Index Parents Entries Pos L Tag Ne next slots Pool ltac:(change(w2n next<=cap+1);change(0<w2n next<=cap)in Nx;lia)Bound)as Free.
fold p after in Free,Tree.
assert(Pred:w2n(pos-n2w 1)%w=w2n pos-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);reflexivity).
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yaj s tab off v ->Yaj after tab off v).
{ intros off v O A B D[Dom Word];split;[exact Dom|unfold Yj;change(YGM(memory s)tab leaf(tab+n2w off)%w=panSem.Word v);rewrite(Yf9k s tab ns ord root(n2w size)pos cap live tag leaf off Index L Tag Pos O A B D);exact Word]. }
assert(Cnt:Yaj after tab 24(pos-n2w 1)%w)by(exact(proj1(proj2(proj2(proj2(proj1 Tree)))))).
split.
- change(YdP after tab ks ns ord(pos-n2w 1)%w size stride cap).
unfold YdP;repeat first[assumption|solve[lia]|solve[eapply Keep;[reflexivity|discriminate|discriminate|discriminate|assumption]]|split].
- split.
+ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact(proj1 Free)|apply Keep;[reflexivity|discriminate|discriminate|discriminate|apply Head;auto 8]].
+ split;[exact Free|split].
* unfold YsZ in Bal|-*;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;rewrite Pred.
assert(E':(w2n pos-1=?0)=false)by(apply N.eqb_neq;lia);rewrite E';change(w2n next=2*(w2n pos-1)+N.of_nat(S(S(length slots))));rewrite !Nat2N.inj_succ;lia.
* split;[exact Nx|split;[intros i V;exact(Bound i(proj1 V))|split;[exact Tree|]]].
set(stored:=fun i=>QkU.slot_address ks i stride)in *.
change(YMv s ns live tag stored(n2w(size*8)))in Part.
change(YRa s ns live tag stored(n2w(size*8)))in Pref.
change(YMv after ns(YS1 live p leaf)tag stored(n2w(size*8)) /\YRa after ns(YS1 live p leaf)tag stored(n2w(size*8))).
replace(n2w(size*8):word 64)with((n2w size*n2w 8)%w:word 64)in Part,Pref|-* by(apply word_mul_n2w).
apply(YjN8 s tab ns ord root(n2w size)pos cap live tag leaf stored Linked Pos L Tag Ne);[|exact Part|exact Pref].
intros i q V _ Short;apply(YipD s tab ks ns ord root size pos stride(table_lanes r)cap live tag leaf i q Index Layout Ak eq_refl Pos L Tag).
-- pose proof(Bound i(proj1 V));change(0<w2n next<=cap)in Nx;lia.
-- rewrite <-word_mul_n2w;exact Short.
Qed.
End QFL.

Module QTo.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Theorem YgPP {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord(n2w 0)size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next(fun _=>False)(i::rest) ->YsZ(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\YdP t tab ks ns ord(n2w 1)size stride cap /\
Ydj t tab(Yri rest)next cap stride /\YuG t tab ns next(fun j=>j=i)rest /\YsZ(n2w 1)next rest /\
Ykm t ns i 24(n2w(size*8)) /\memory t(Ye8 ord(n2w 0))=Word i /\Yfa t ns i 16(n2w 0) /\Yfa t ns i 0(n2w 0).
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head(Free & ND & All & Link & Tail)Balance Max M T V Run.
inversion All as[|? ? [Ix _]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Keys & Ns & Count & Ord).
pose proof(Y8G _ _ _ _ R)as Sep;pose proof R as(Floor & NR & OR).
assert(Access:memaddrs s(YbJ ns i(n2w 0))).
{ rewrite(proj2 M);apply Y5E.
- rewrite(YqO ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));lia.
- rewrite(YqO ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));change(w2n Yy)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(YbJ ns i(n2w 0))mod 8=0).
rewrite(YqO ns i(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)ltac:(reflexivity));change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n i*32+0)with(w2n ns+(w2n i*4)*8)by lia;rewrite N.Div0.mod_add;exact Align. }
assert(L:Ykm s ns i 0(Yri rest))by(exact(conj Link Access)).
assert(B:w2n i<=cap)by lia;assert(Zero:w2n(n2w 0:word 64)<cap)by(change(0<cap);lia).
destruct(Yb8s s t tab i(Yri rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Id & G & H & Lay).
destruct(Yc4Q s t tab i(Yri rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as(Tag & Cell & Back & _ & Keep).
pose proof(YkAV s t tab i(Yri rest)next size stride ks ns ord(n2w 0)cap value ret M T V Head Nz L B Zero Layout Run)as Parent.
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|split]]]].
- split;[apply H;left;reflexivity|split;[exact Unique|split]].
+ rewrite Forall_forall in Others|-*;intros j J;split;[exact(proj1(Others j J))|intro E;subst j;contradiction].
+ apply(YakF s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB.
apply Keep.
* rewrite(YqO ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl);lia.
* intros(off & Off & Eq);assert(Small:off<32)by(destruct Off as[<-|[<-|[<-|[<-|[]]]]];lia);apply(YagN ns ord cap j i 0 off NR ltac:(lia)B ltac:(reflexivity)Small)in Eq;destruct Eq as[Eq _];subst j;contradiction.
* intro Eq;apply(f_equal w2n)in Eq;rewrite(YqO ns j(n2w 0)cap(proj1(proj2 Sep))ltac:(lia)eq_refl),(YMs ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
* intro Eq;exact(Yyl tab ns cap j(n2w 0)24 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
* intro Eq;exact(Yyl tab ns cap j(n2w 0)72 Sep ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- split;[|exact(conj Tag(conj Cell(conj Back Parent)))];unfold YsZ in Balance|-*.
change(w2n next=1+N.of_nat(S(length rest)))in Balance;change(w2n next=2+N.of_nat(length rest));rewrite Nat2N.inj_succ in Balance;lia.
Qed.
End QTo.

Module QaPP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QQb Qra QQ7.
Import QIC QcDx QHy Q3Z Q8k Qk3 QbWM QVm.
Lemma Ylxn {F}(s:state 64 F)ns root bits live tag:
Yqv s ns bits live tag ->journal_parent_links(memory s)ns root bits live tag ->tag root=bits ->
forall i,live i ->i=root.
Proof.
intros Ord Links Terminal;destruct Links as[Nz Root Children Dist Parent].
intros i;remember(w2n(tag i))as rank eqn:Size;revert i Size;induction rank as[n IH]using(well_founded_induction N.lt_wf_0).
intros i E Alive;destruct(classical_dec(i=root))as[Eq|Different];[exact Eq|].
destruct(Parent i Alive Different)as(P & Int & Edge);set(p:=Yfz(memory s)ns i 0)in P,Int,Edge.
destruct(proj2(proj2(Ord p P))Int)as(l & h & LL & HH & VL & VH & SL & SH).
rewrite(Y4c _ _ _ _ _ LL),(Y4c _ _ _ _ _ HH)in Edge.
assert(Lt:w2n(tag p)<n)by(destruct Edge as[<-|<-];lia).
pose proof(IH _ Lt p eq_refl P)as Eq;rewrite Eq,Terminal in Int;contradiction.
Qed.
Lemma YgqP {F}(s:state 64 F)tab ns ord root bytes pos cap live tag:
YHM s tab ns ord root bytes pos cap live tag ->1<w2n pos ->tag root<>(bytes*n2w 8)%w.
Proof.
intros((Ranges & Count & Len & Pos & Nodes & Order & Root & (Tree & _) & _) & Parents & Entries)Many Terminal.
pose proof(Ylxn s ns root _ live tag Tree Parents Terminal)as Unique.
destruct(Entries(n2w 0)ltac:(change(0<w2n pos);lia))as(a & _ & La & _ & A).
destruct(Entries(n2w 1)ltac:(change(1<w2n pos);lia))as(b & _ & Lb & _ & B).
rewrite(Unique a La)in A;rewrite(Unique b Lb),A in B;discriminate.
Qed.
End QaPP.

Module QaO2.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Definition Yg7y {F}(s:state 64 F)r:=
let arr:=table_arrays_at r in let tab:=Yv r in let ns:=array_nodes arr in let size:=Yas r in let stride:=table_stride r in let cap:=YcT arr in
exists root next slots,YdP s tab(array_keys arr)ns(array_order arr)(n2w 1)size stride cap /\
Ydj s tab(Yri slots)next cap stride /\ YuG s tab ns next(fun i=>i=root)slots /\
YsZ(n2w 1)next slots /\0<w2n root<w2n next /\w2n next<=cap /\Yaj s tab 56 root /\
Yqv s ns(n2w size*n2w 8)%w(fun i=>i=root)(fun _=>(n2w size*n2w 8)%w) /\Yfa s ns root 16(n2w 0).
Lemma YlcF {F}(s t:state 64 F)r hp:
Ybb s hp r ->Yg7y s r ->code s=Yi ->Ya s(strlit "t")(Yv r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r).
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & _) (root & next & slots & Layout & Head & Pool & Bal & R & Lim & Root & Tree & Back)C T Run.
exact(proj1(YlcE s t hp(Yv r)(table_arrays_at r)(Yas r)(table_stride r)root next slots Min Ak An Ao End Layout Head Pool Bal R Lim Root Tree Back C T Run)).
Qed.
Import QaO QaJ QiR Qb8M Qbf Qap Qak Qar.
End QaO2.

Module QaRK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX Qvx.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaEv Qbv3 QbCr QbCs Qbk8.
Import QaCe Qaja.
Import QbNn QbJe QbFV.
Import QQb Qra QQ7.
Import QIC QcDx QHy Q3Z Q8k Qk3 QbWM QVm.
Lemma YlcD {F}(s:state 64 F)tab nodes next(live:word 64->Prop)slots:
YuG s tab nodes next live slots ->YsZ(n2w 1)next slots ->
(forall i,live i ->0<w2n i<w2n next) ->forall i j,live i ->live j ->i=j.
Proof.
intros(_ & Unique & Valid & _)Bal Range i j I J;destruct(classical_dec(i=j))as[Eq|Diff];[exact Eq|exfalso].
rewrite Forall_forall in Valid;set(items:=i::j::slots).
assert(ND:List.NoDup items).
{ constructor;[intros[Eq|Hit];[congruence|exact(proj2(Valid i Hit)I)]|constructor;[intro Hit;exact(proj2(Valid j Hit)J)|exact Unique]]. }
set(num:=fun w:word 64=>N.to_nat(w2n w)).
assert(Inj:forall x y,num x=num y ->x=y).
{ intros x y Eq;unfold num in Eq;apply N2Nat.inj in Eq;rewrite <-(n2w_w2n x),<-(n2w_w2n y),Eq;reflexivity. }
assert(Mapped:List.NoDup(map num items)).
{ induction ND as[|x xs Sep ND IH];[constructor|constructor;[intro In;apply in_map_iff in In as(y & Eq & Y);apply Sep;rewrite <-(Inj y x Eq);exact Y|exact IH]]. }
assert(Sub:List.incl(map num items)(List.seq 1(N.to_nat(w2n next)-1))).
{ intros x X;apply in_map_iff in X as(y & <- & Y);apply in_seq.
assert(B:0<w2n y<w2n next).
{ destruct Y as[<-|[<-|Hit]];[exact(Range i I)|exact(Range j J)|exact(proj1(Valid y Hit))]. }
unfold num;lia. }
pose proof(NoDup_incl_length Mapped Sub)as Too;rewrite length_map,length_seq in Too;unfold items in Too;cbn[length]in Too.
unfold YsZ in Bal;change(w2n next=2+N.of_nat(length slots))in Bal;lia.
Qed.
End QaRK.

Module QAu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Import Q3Z QaPM QaPN QaPO QVm Qra Qal3 QaCe QaEv Qaja QHy QPK Qds QcD Qk2.
Import QQ7 QFL QaPP.
Lemma YIx {F}(s t:state 64 F)r pos next live tag slots root:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
YqJ s r pos next live tag slots root ->YqJ t r pos next live tag slots root.
Proof.
intros M D B(Layout & Head & Pool & Balance & Nx & Bound & Tree & Part & Pref).
pose proof(YadQ s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|split;[exact Tree|exact(conj Part Pref)]]]]]]].
Qed.
Theorem YgWU {F}(s t:state 64 F)r pos next live tag slots root:
let tab:=Yv r in let ns:=array_nodes(table_arrays_at r)in let size:=Yas r in
aligned 3(array_keys(table_arrays_at r)) ->1<w2n pos ->YqJ s r pos next live tag slots root ->
code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf /\tag leaf=(n2w size*n2w 8)%w /\leaf<>root /\
let p:=Yfz(memory s)ns leaf 0 in
YqJ t r(pos-n2w 1)%w next(YS1 live p leaf)tag(leaf::p::slots)(Y8(memory t)tab 56).
Proof.
intros tab ns size Ak Many Rep C T Run;pose proof Rep as(_ & _ & _ & _ & _ & _ & Linked & _).
pose proof Linked as(Index & _).
destruct(Yez5 s t tab ns _ root(n2w size)pos _ live tag Index C T Run)as(leaf & L & Tag & _ & M).
assert(D:leaf<>root)by(intro E;apply(YgqP _ _ _ _ _ _ _ _ _ _ Linked Many);now rewrite <-E).
exists leaf;split;[exact L|split;[exact Tag|split;[exact D|]]].
pose proof(Yk5v s r pos next live tag slots root leaf Ak Many L Tag D Rep)as Post.
set(after:=set_memory(YGM(memory s)tab leaf)s).
rewrite M;apply(YIx after t);[exact M|exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact Post].
Qed.
Lemma YaaD {F}(s:state 64 F)r hp pos next live tag slots root:
let a:=table_arrays_at r in 1<=array_half a ->aligned 3(array_keys a) ->aligned 3(array_nodes a) ->aligned 3(array_order a) ->
w2n(array_order a)+(YcT a+1)*8<=w2n hp ->0<w2n pos ->YqJ s r pos next live tag slots root ->
YWK s hp(Yv r)(Yas r)(table_stride r)a.
Proof.
intros a Min Ak An Ao End Pos(Layout & Head & Pool & Bal & Nx & Bound & (Index & _) & Part & Pref).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]].
exists pos,next,live,slots;split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|right;split;[exact Pos|exists root,tag;exact(conj Index(conj Part Pref))]]]]]]].
Qed.
End QAu.

Module QnD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Import Q3Z QaPM QaPN QaPO QVm Qra Qal3 QaCe QaEv Qaja QHy QPK Qds QcD Qk2.
Import QQ7 QFL QaPP.
Import QaIe QaO2 QaRK QAu QP0.
Lemma Ygi9 {F}(s:state 64 F)r next live tag slots root:
YqJ s r(n2w 1)next live tag slots root ->Yg7y s r.
Proof.
intros(Layout & Head & Pool & Bal & Nx & Bound & (Index & Links & Entries) & Part & Pref).
pose proof Index as(Ranges & P & Len & Count & Ns & O & Root & (Ord & Live & _) & Last).
pose proof(YlcD s _ _ _ _ _ Pool Bal Bound)as Single.
destruct(Entries(n2w 0)ltac:(reflexivity))as(i & Cell & I & Bits & Back).
pose proof(Single i root I Live)as Eq;subst i.
exists root,next,slots;split;[exact Layout|split;[exact Head|split]].
- destruct Pool as(H & U & Valid & L);split;[exact H|split;[exact U|split;[|exact L]]].
eapply Forall_impl;[|exact Valid];intros i[B D];split;[exact B|intros ->;contradiction].
- split;[exact Bal|split;[exact(Bound root Live)|split;[exact(proj2 Nx)|split;[exact Root|split]]]].
+ intros i ->;destruct(Ord root Live)as(Tag & _);rewrite Bits in Tag;split;[exact Tag|split;[lia|tauto]].
+ unfold Yfa;rewrite(loaded_word _ _);f_equal;exact Back.
Qed.
Definition YCd {F}(s:state 64 F)r:=
Yd5 s(Yv r) \/exists pos next live tag slots root,0<w2n pos /\YqJ s r pos next live tag slots root.
Theorem Yadt {F}(s t:state 64 F)hp r ret:
Ybb s hp r ->YCd s r ->code s=Yi ->Ya s(strlit "t")(Yv r) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r) /\YCd t r.
Proof.
intros Ready Shape C T Run;destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
2:{ pose proof(Ya07 s t ret C Run Miss)as Eq.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 F)Eq).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct Ready as(Base & Width & Wide & Rep);split.
- apply(Ylh s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte);intros;now rewrite Mem.
- destruct Shape as[Empty|(pos & next & live & tag & slots & root & P & Rep')].
+ left;unfold Yd5,Yj in *;now rewrite Mem.
+ right;exists pos,next,live,tag,slots,root;split;[exact P|exact(YIx s t _ _ _ _ _ _ _ Mem Dom Byte Rep')]. }
subst ret;destruct Shape as[Empty|(pos & next & live & tag & slots & root & P & Rep)].
{ pose proof(Ydtn s t _ _ C T Empty Run);discriminate. }
destruct(classical_dec(w2n pos=1))as[One|Many].
- assert(E:pos=n2w 1)by(rewrite <-(n2w_w2n pos),One;reflexivity);subst pos.
pose proof(Ygi9 s r next live tag slots root Rep)as Single;split;[exact(YlcF s t r hp Ready Single C T Run)|left].
destruct Single as(i & frontier & free & Layout & Head & Pool & Bal & I & Limit & Root & Order & Back).
destruct Layout as(Ranges & _ & _ & _ & _ & Len & _ & _ & Nodes & Count & _).
exact(proj2(proj1(proj2(YgSp s t _ _ i _(YcT(table_arrays_at r))frontier free Pool Bal I ltac:(lia) (Y8G _ _ _ _ Ranges)C T Len Nodes Root Count Order Back Run)))).
- destruct Ready as(_ & _ & _ & Min & Ak & An & Ao & End & _).
destruct(YgWU s t r pos next live tag slots root Ak ltac:(lia)Rep C T Run)as(i & L & Tag & D & Post).
assert(Pred:0<w2n(pos-n2w 1)%w)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n pos);lia);change(0<w2n pos-1);lia).
split;[eapply YaaD;[exact Min|exact Ak|exact An|exact Ao|exact End|exact Pred|exact Post]|right;do 6 eexists;exact(conj Pred Post)].
Qed.
End QnD.

Module QdlF.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qgr QaA Qa9 QcD.
Import QnD QaO2 QFL QAu QcqS Q3Z Q8k QaO QQo.
Import Qb1I Qb8b Qr4 QeQ Qa4 Qhg Qe0.
Import Q80 Qb1H QVm QaCe Qaja QQb QHy Qdk Qja QiL QPv.
Lemma Yh71 {F}(s:state 64 F)r idx next slots:
let a:=table_arrays_at r in let tab:=Yv r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
0<w2n idx<w2n next ->w2n next<=cap ->
YdP s tab keys nodes order(n2w 1)size stride cap ->Ydj s tab(Yri slots)next cap stride ->
YuG s tab nodes next(fun i=>i=idx)slots ->YsZ(n2w 1)next slots ->Yaj s tab 56 idx ->
Yqv s nodes(n2w(size*8))(fun i=>i=idx)(fun _=>n2w(size*8)) ->
memory s(Ye8 order(n2w 0))=Word idx ->Yfa s nodes idx 16(n2w 0) ->Yfa s nodes idx 0(n2w 0) ->
YqJ s r(n2w 1)next(fun i=>i=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap B Max Layout Head Pool Bal Root Tree Entry Back Parent.
split;[exact Layout|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[change(0<w2n next<=cap);lia|split;[intros i ->;exact B|]]]]]].
split;[|split;[apply Ye8h|apply Ye8i]].
change(YHM s tab nodes order idx(n2w size)(n2w 1)cap(fun j=>j=idx)(fun _=>n2w(size*8))).
destruct Layout as(R & _ & _ & P & _ & Len & _ & _ & Ns & Count & Ord).
split.
- split;[exact R|split;[exact P|split;[exact Len|split;[exact Count|split;[exact Ns|split;[exact Ord|split;[exact Root|]]]]]]].
split.
+ split;[rewrite word_mul_n2w;exact Tree|split;[reflexivity|split;[intros i ->;change(w2n idx<=cap);lia|]]].
intros i -> _;split;[unfold YjY,Yfa in *;rewrite Back;apply N.le_0_l|contradiction].
+ intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite <-(n2w_w2n j),E;exists idx;auto.
- rewrite word_mul_n2w;split.
+ constructor;[intros i -> Eq;rewrite Eq in B;change(0<0<w2n next)in B;lia|unfold Yfz,Yfa in *;rewrite Parent;reflexivity|intros i off Alive Int;contradiction|intros i Alive Int;contradiction|intros i -> D;contradiction].
+ intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia;rewrite <-(n2w_w2n j),E.
exists idx;split;[exact Entry|split;[reflexivity|split;[reflexivity|unfold Yfz,Yfa in *;rewrite Back;reflexivity]]].
Qed.
End QdlF.

Module QTp.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qgr QaA Qa9 QcD.
Import QnD QaO2 QFL QAu QcqS Q3Z Q8k QaO QQo.
Import Qb1I Qb8b Qr4 QeQ Qa4 Qhg Qe0.
Import Q80 Qb1H QVm QaCe Qaja QQb QHy Qdk Qja QiL QPv.
Import QdlF QNQ Qki.
Theorem Ykkm {F}(s t:state 64 F)r idx next slots ret:
let a:=table_arrays_at r in let tab:=Yv r in let keys:=array_keys a in let nodes:=array_nodes a in let order:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
0<w2n idx<w2n next ->w2n next<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->
YdP s tab keys nodes order(n2w 1)size stride cap ->Ydj s tab(Yri slots)next cap stride ->
YuG s tab nodes next(fun j=>j=idx)slots ->YsZ(n2w 1)next slots ->
Ykm s nodes idx 24(n2w(size*8)) ->memory s(Ye8 order(n2w 0))=Word idx ->Yfa s nodes idx 16(n2w 0) ->Yfa s nodes idx 0(n2w 0) ->
evaluate(Ybwx,s)=(Some(panSem.Return ret),t) ->globals t=globals s /\YqJ t r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx.
Proof.
intros a tab keys nodes order size stride cap Inside Max T I Layout Head Pool Bal Tag Entry Back Parent Run.
assert(Ix:w2n idx<=cap)by lia;set(pos:=n2w 0:word 64);assert(P:w2n pos<=cap)by apply N.le_0_l.
pose proof(YgHY s t tab nodes order cap idx ret(proj1 Layout)Ix T I Parent Run)as Parent'.
destruct Layout as(R & KL & KR & PC & Width & L & S & K & N & C & O).
destruct(YgHS s t tab idx nodes order pos size cap cap ret ltac:(lia)R Ix P T I C N O Tag Entry Run)
as(ns & ord & capacity & _ & _ & _ & _ & _ & NewN & NewO & Root & Order & Tree).
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & End).
destruct(YbE _ _ _(Var Local(strlit "nl"))_ _(Ybc _ _ _(n2w 56)T)I Put)as(_ & _ & Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->Yaj s tab off w ->Yaj u tab off w).
{ intros off w B D[Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold Yj;rewrite Other;[exact Old|]].
intro Eq;apply Ydg in Eq;[contradiction|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity)ltac:(discriminate)N))as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity)ltac:(discriminate)O))as CO.
change(Yaj u tab 40 ns)in NewN;change(Yaj u tab 48 ord)in NewO.
destruct NewN as[_ EN];destruct NewO as[_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as <-;injection EO as <-.
split;[exact(proj2(Ybi _ _ _ _ Put))|].
apply(YIx u(empty_locals u)r(n2w 1)next(fun j=>j=idx)(fun _=>n2w(size*8))slots idx eq_refl eq_refl eq_refl).
apply(Yh71 u r idx next slots Inside Max).
- change(YdP u tab keys nodes order(n2w 1)size stride cap);unfold YdP;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- destruct Pool as(H & Unique & All & Links);split;[eapply Keep;[reflexivity|discriminate|exact H]|split;[exact Unique|split;[exact All|]]].
apply(YakF s u nodes slots Links);intros j J;rewrite Forall_forall in All;pose proof(proj1(All j J))as JB;apply Other;intro Eq;exact(Yyl tab nodes cap j(n2w 0)56(Y8G _ _ _ _ R)ltac:(lia)eq_refl eq_refl(eq_sym Eq)).
- exact Bal.
- exact Root.
- exact Tree.
- exact Order.
- unfold Yfa;rewrite Other;[exact Back|intro Eq;exact(Yyl tab nodes cap idx(n2w 16)56(Y8G _ _ _ _ R)Ix eq_refl eq_refl(eq_sym Eq))].
- exact Parent'.
Qed.
End QTp.

Module QTG.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Theorem YkAP {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord(n2w 0)size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next(fun _=>False)(i::rest) ->YsZ(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YqJ t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Inside _]TailFree];subst.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(PoolEn:YuG entry tab ns next(fun _=>False)(i::rest))by(exact(YadQ s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(YgPP entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)
as(Id & G & Lay & H & New & B & Tag & Cell & Back & Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(PoolPre:YuG pre tab ns next(fun j=>j=i)rest)by(exact(YadQ z pre _ _ _ _ _ eq_refl eq_refl New)).
destruct(Ykkm pre u r i next rest ret Inside Max(Yav s(strlit "nl")(ValWord i)(strlit "t")tab ltac:(discriminate)T)(YaS _ _ _)Lay H PoolPre B Tag Cell Back Parent Tail)as(Glob & Linked).
split;[change(globals u=globals s);rewrite Glob;exact G|eapply(YIx u);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End QTG.

Module QT1.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Theorem YgPO {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord(n2w 0)size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next(fun _=>False)(i::rest) ->YsZ(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YqJ t r(n2w 1)next(fun j=>j=i)(fun _=>n2w(size*8))rest i.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab i next cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdP z tab ks ns ord(n2w 0)size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:YuG st0 tab ns next(fun _=>False)(i::rest))by(exact(YadQ s st0 _ _ _ _ _ Mem Dom Pool)).
destruct(YkAP st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YP _ entry _ _ Call M)T0 V0 R)as(Globals & Linked).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|apply(YIx fin);[reflexivity|reflexivity|reflexivity|exact Linked]].
Qed.
End QT1.

Module QTT.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ QHy Qgr QaA Qa9 QcD.
Import QnD QaO2 QFL QAu QcqS Q3Z Q8k QaO QQo.
Import Qb1I Qb8b Qr4 QeQ Qa4 Qhg Qe0.
Theorem YdwP {F}(s t:state 64 F)r hp value ret:
let tab:=Yv r in let a:=table_arrays_at r in let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
Y2r s hp tab size stride a ->Yd5 s tab ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YqJ t r(n2w 1)(n2w 2)(fun i=>i=n2w 1)(fun _=>n2w(size*8))[](n2w 1).
Proof.
intros tab a size stride cap(Min & _ & _ & _ & _ & Shape)Empty M T V Run.
assert(Cap:2<=cap)by(unfold cap,YcT;lia).
assert(LayHead:YdP s tab(array_keys a)(array_nodes a)(array_order a)(n2w 0)size stride cap /\Ydj s tab(n2w 0)(n2w 1)cap stride).
{ destruct Shape as[(L & H & _)|(pos & next & (_ & root & live & tag & (Index & _) & Bound) & _)];[exact(conj L H)|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold Yd5 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
destruct LayHead as(Layout & Head).
destruct(YaGW s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Layout Run)as(G & Ready).
pose proof(YiAU s t tab(n2w 1)size stride _ _ _(n2w 0)cap value ret M T V Empty Head ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)Layout Run)as Parent.
split;[exact G|];pose proof Ready as(L & H & _).
split;[exact L|split;[exact H|split;[eapply YbHf;exact H|split;[reflexivity|split;[change(0<2<=cap);lia|split;[intros i ->;change(0<1<2);lia|]]]]]].
split;[exact(YlcB t tab(array_keys a)(array_nodes a)(array_order a)size stride cap ltac:(lia)Ready Parent)|split;[apply Ye8h|apply Ye8i]].
Qed.
End QTT.

Module QbR4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QG QN QT QU QQ QJ Qab Qbtv Qa0 Qgn Q4V Qa5i QbFW QbNo QWX QbA QaL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QY Qad Qak QdG QoZ QAR Qnr Qfi QcE Qap Qay QaH QaY Qbeb QatI QsH Q9h QNH.



Definition YbS5(m:YxR)child ti ni:=
w2n(Y8 m(Y8 m child ti)24)-w2n(Y8 m child ni).

Lemma YkTe {F} tab bytes saved m:
@Ycqh F tab bytes m ->
exists fuel n,rollback_pass_bound fuel(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved=Some n /\
N.of_nat n<=Ydza /\ N.of_nat n<=w2n(Y8 m tab 24)-w2n saved.
Proof.
intros Layout;destruct Layout as[Empty|(st & nodes & order & root & count & cap & live & tag & <- & Linked)].
- destruct(N.leb_spec(w2n(Y8 m tab 24))(w2n saved))as[Idle|Active].
+ exists O,O;split;[cbn[rollback_pass_bound];assert((w2n(Y8 m tab 24)<=?w2n saved)=true)as A by(apply N.leb_le;exact Idle);rewrite A;reflexivity|cbn;lia].
+ destruct(YiAE(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved Empty)as(n & R & B).
exists 1%nat,n;split;[exact R|rewrite reflected_heap_node_limit;lia].
- assert(L:@Ycqh F tab bytes(memory st))by(right;exists st,nodes,order,root,count,cap,live,tag;auto).
destruct(YjtE tab bytes saved(memory st)L)as(n & R & B).
eexists;exists n;split;[exact R|split;[|exact B]].
pose proof Linked as((Range & Pos & _ & [_ Count] & _) & _);unfold Y8,Yj in *;rewrite Count in B;
change(N.of_nat n<=w2n count-w2n saved)in B.
pose proof(Yhgd _ _ _ _ Range).
lia.
Qed.
End QbR4.

Module QaQm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QN QU Qbtv QG QJ QQ Qbeb QatI QbA QbfA QsH.
Open Scope N_scope.

Import Qay QaH QaUp QnD QAu QFL QbFW QbR4 QcD Qar Qa4 Q9h Qdx QNH QY QiL.
Lemma Ygi6 {F}(s:state 64 F)r:
YCd s r ->@Ycqh F(Yv r)(n2w(Yas r))(memory s).
Proof.
intros[Empty|(pos & next & live & tag & slots & root & P & _ & _ & _ & _ & _ & _ & Linked & _)].
- left;unfold Y8,Yd5,Yj in *;rewrite Empty;reflexivity.
- right;exists s,(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),root,pos,(YcT(table_arrays_at r)),live,tag;auto.
Qed.
End QaQm.

Module Qcd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Import Q3Z QaPM QaPN QaPO QVm Qra Qal3 QaCe QaEv Qaja QHy QPK Qds QcD.
Import QQ7 QFL QaPP.
Import QaIe QaO2 QaRK QAu QP0.
Import QnD Qk2 QaQm QNv QsH QmM.
Definition YaM {F}(s:state 64 F)hp r:=Ybb s hp r /\YCd s r.
Lemma Yhs {F}(s t:state 64 F)hp r:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->YaM s hp r ->YaM t hp r.
Proof.
intros M D B((Base & Width & Wide & Rep) & L);split.
- split;[exact Base|split;[exact Width|split;[exact Wide|]]];apply(Ylh s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl D B);intros;now rewrite M.
- destruct L as[Empty|(pos & next & live & tag & slots & root & Pos & Linked)];[left;unfold Yd5,Yj in *;now rewrite M|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(YIx s t _ _ _ _ _ _ _ M D B Linked)].
Qed.
Lemma YhL {F}(s t:state 64 F)hp r:Yl t=Yl s ->YaM s hp r ->YaM t hp r.
Proof. intro E;apply(Yhs s t hp r(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)). Qed.
Theorem YffL {F}(s t:state 64 F)hp r:
mapped s ->Ya s(strlit "t")(Yv r) ->YaM s hp r ->evaluate(truncate_body,s)=(None,t) ->
locals t=locals s /\YaM t hp r.
Proof.
intros M T Live Run;destruct(YceT s t(proj1 M)Run)as(Loc & ret & (args & ls & sh & en & last & Lookup & At & Vars & Del & End & Tab) & _).
split;[exact Loc|];destruct(YhL s en hp r At Live)as(Ready & Links).
assert(Code:code en=Yi)by(rewrite(f_equal(@code 64 F)At:code en=code s);exact(proj1 M)).
destruct(Yadt en last hp r ret Ready Links Code(Tab _ T)Del)as(Rep & Shape).
apply(YhL last t hp r End);split;[destruct Ready as(Base & Width & Wide & _);exact(conj Base(conj Width(conj Wide Rep)))|exact Shape].
Qed.
Theorem YktT {F}(s t:state 64 F)hp r saved:
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "n")saved ->YaM s hp r ->truncate_reached s t ->
mapped t /\Ya t(strlit "t")(Yv r) /\Ya t(strlit "n")saved /\YaM t hp r.
Proof.
intros M T N Live Reach;induction Reach as[|st u Path IH On Body];[auto|].
destruct IH as(Map & Tab & Cut & Row).
assert(Dec:YaM(dec_clock st)hp r)by(apply(YhL st _ hp r);[unfold Yl,dec_clock;destruct st;reflexivity|exact Row]).
destruct(YffL(dec_clock st)u hp r Map Tab Dec Body)as(Loc & Kept).
split;[exact(YP _ _ _ _ Body Map)|split;[unfold Ya;rewrite Loc;exact Tab|split;[unfold Ya;rewrite Loc;exact Cut|exact Kept]]].
Qed.
End Qcd.

Module QBo.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Theorem YaGV {F}(s t:state 64 F)hp r value ret:
Ybb s hp r ->Yd5 s(Yv r) ->mapped s ->Ya s(strlit "t")(Yv r) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\YaM t hp r.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold Yd5 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
assert(Post:globals t=globals s /\exists frontier idx rest,YqJ t r(n2w 1)frontier(fun j=>j=idx)(fun _=>n2w(Yas r*8))rest idx).
{ destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold YsZ in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
assert(Fresh:Y2r s hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r)).
{ split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;exact(conj Lay(conj Head Empty))]]]]]. }
destruct(YdwP s t r hp value ret Fresh Empty M T V Run)as(G & L);split;[exact G|do 3 eexists;exact L].
- assert(Pool':YuG s(Yv r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
destruct(YgPO s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run)as(G & L);split;[exact G|do 3 eexists;exact L]. }
destruct Post as(G & frontier & idx & rest & L);split;[exact G|split].
- split;[exact Base|split;[exact Width|split;[exact Wide|eapply YaaD;[exact Min|exact Ak|exact An|exact Ao|exact End| |exact L];reflexivity]]].
- right;do 6 eexists;split;[|exact L];reflexivity.
Qed.
End QBo.

Module QVn.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QaZL Qa5h.
Lemma YbJm {F}(s:state 64 F)r pos next live tag root:
let a:=table_arrays_at r in YqJ s r pos next live tag[]root ->
Yaj7 s(Yv r)(array_keys a)(array_nodes a)(array_order a)(Yas r)(table_stride r)(YcT a)pos next.
Proof.
intros a(Lay & Head & Pool & Balance & Nx & Bound & Journal & Part & Prefix).
split;[exact(conj Lay Head)|exists root,live,tag;split;[exact(conj(conj(proj1 Journal)(conj Part Prefix))Journal)|exact Bound]].
Qed.
Lemma Ycrm {F}(s:state 64 F)r pos next:
let a:=table_arrays_at r in
Yaj7 s(Yv r)(array_keys a)(array_nodes a)(array_order a)(Yas r)(table_stride r)(YcT a)pos next ->
YsZ pos next[] ->0<w2n next<=YcT a ->
exists live tag root,YqJ s r pos next live tag[]root.
Proof.
intros a((Lay & Head) & root & live & tag & ((Index & Part & Prefix) & Journal) & Bounds)Balance Nx.
exists live,tag,root;split;[exact Lay|split;[exact Head|split;[apply(YbHf s _ _ _ _ _ live Head)|]]].
exact(conj Balance(conj Nx(conj Bounds(conj Journal(conj Part Prefix))))).
Qed.
End QVn.

Module Qoi.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QVn QaZL QbfH QbhG Qlx Qli.
Definition relocated_row r keys nodes order:=
Build_table_instance(Yv r)(Yas r)(table_lanes r)
(Build_table_arrays keys nodes order(YcT(table_arrays_at r))).
Theorem YewE {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let cap:=YcT a in let size:=Yas r in
Ybb s hp r ->0<w2n pos ->YqJ s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yoi tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base & Width & Wide & Min & Ak & An & Ao & End & Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(YbJm s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YsZ in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcT,a;lia).
destruct(YgT1 s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns & ord & New & ks' & ns' & ord' & stop & KCell & NCell & OCell & Aks & Ans & Aord & Hp & Stop & Top)].
- left;destruct(Ycrm t r pos frontier Same Bal Nx)as(l & g & rt & Link).
split;[exact(conj Base(conj Width(conj Wide(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':YsZ cnt next[])by(unfold YsZ;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=YcT(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Ycrm t q cnt next New Bal' Nx')as(l & g & rt & Link).
pose proof Link as(Lt & _);destruct Lt as(_ & _ & _ & _ & _ & _ & _ & (_ & Ks) & (_ & Ns) & _ & (_ & Os)).
change(Yj t tab 32=Word hp)in Ks;change(Yj t tab 40=Word ns)in Ns;change(Yj t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as <-;rewrite Ns in NCell;injection NCell as <-;rewrite Os in OCell;injection OCell as <-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split]].
+ split;[exact Base|split;[exact Width|split;[exact Wide|apply(YaaD t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+ right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
End Qoi.

Module Qal4.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Import Q2i QHa Qki Qvx.
Import QgP QQp.
Theorem YbNE {F} (s t:state 64 F)tab next successor frontier size stride keys nodes order pos cap value ret :
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab next frontier cap stride ->next<>n2w 0 ->Ykm s nodes next 0 successor ->w2n next<=cap ->w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(Ye8 order j)=memory s(Ye8 order j)).
Proof.
intros M T V H NZ Link B P Lay Run;destruct(Yc4Q s t tab next successor frontier size stride keys nodes order pos cap value ret M T V H NZ Link B P Lay Run)as(_ & _ & _ & _ & Keep).
pose proof(proj1 Lay)as R;pose proof R as(Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off)by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w)by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(YbJ nodes i(n2w off)))by(rewrite(YqO nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(YaNa tab nodes order cap i i pos off R I I ltac:(lia)Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros(k & In & Eq);apply D;exact(proj1(YagN nodes order cap i next off k NR I B Small ltac:(cbn[List.In]in In;lia)Eq)).
- intros j Earlier;assert(J:w2n j<=cap)by lia.
assert(Adr:w2n(Ye8 order j)=w2n order+w2n j*8)by exact(YMs _ _ _ OR J).
assert(A:w2n nodes<=w2n(Ye8 order j))by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+ intros(k & In & Eq);apply(proj1(YaNa tab nodes order cap next next j k R B B J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
+ intro Eq;apply(f_equal w2n)in Eq;rewrite Adr,(YMs _ pos _ OR ltac:(lia))in Eq;lia.
Qed.
End Qal4.

Module Qalq.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qaar QwX.
Import QgP Qbyx QMs Q4q.
Theorem Ybxk {F} (s t:state 64 F)tab nodes next successor bit ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yaj s tab 72 next ->next<>n2w 0 ->Ykm s nodes next 0 successor ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\(forall k,List.In k[0;8;16;24] ->memaddrs s(YbJ nodes next(n2w k))) /\forall a,memory t a=initialized_word Yade nodes next bit a
(if decide(a=(tab+n2w 72)%w)then Word successor else memory s a).
Proof.
intros C T Bit[D H]NZ Link Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y71,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Ycfv entry z tab nodes next successor id C Ns Link eq_refl D H NZ Call)as(_ & Count).
destruct(YbB6 entry z tab next id eq_refl D H NZ Call)as(-> & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Read:eval pre(YeB 40)=Some(ValWord nodes)).
{ apply(Ydn _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 72)%w)by(intro Eq;pose proof(proj1(Ydg tab 40 72 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v & last & Get & Init & ->);change(eval pre(YeB 40)=Some v)in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yav;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
assert(Dom:forall k,List.In k[0;8;16;24] ->memaddrs s(YbJ nodes next(n2w k))).
{ intros k In;change(memaddrs entry(YbJ nodes next(n2w k)));rewrite <-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(YbJ nodes next(n2w k))).
apply(YeAp Yade stores last nodes next bit ret ltac:(apply YaS)
ltac:(apply Yav;[discriminate|exact Np])ltac:(apply Yav;[discriminate|exact Bp])Init k In). }
destruct(YeAo Yade stores last nodes next bit ret ltac:(apply YaS)
ltac:(apply Yav;[discriminate|exact Np])ltac:(apply Yav;[discriminate|exact Bp])Init)as(-> & Mem).
split;[reflexivity|split;[exact Dom|intros a]];change(memory(last)a=initialized_word Yade nodes next bit a(if decide(a=(tab+n2w 72)%w)then Word successor else memory s a));rewrite Mem;change(memory stores a)with(memory z a).
destruct(decide(a=(tab+n2w 72)%w))as[->|Ne];[unfold Yj in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End Qalq.

Module Qal5.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qaar QwX.
Import Qbji QHa Qki Qvx.
Import QgP QwH Qalq.
Theorem Yc4P {F} (s t:state 64 F)tab nodes order next successor cap bit ret:
YlR tab nodes order cap ->w2n next<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yaj s tab 72 next ->next<>n2w 0 ->Ykm s nodes next 0 successor ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\Yfa t nodes next 24 bit /\
(forall off,off<64 ->Yj t tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(Ye8 order j)=memory s(Ye8 order j)).
Proof.
intros Layout Next Code T Bit Head NZ Link Ns Run;pose proof Layout as(Lo & NR & OR).
destruct(Ybxk s t tab nodes next successor bit ret Code T Bit Head NZ Link Ns Run)as(Id & Dom & Mem).
assert(Sep:YuJ tab nodes cap)by(unfold YuJ;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 72)%w ->~YTo nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,YUG by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold Yfa;rewrite Mem,Yehk by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(Ydg tab off 72 ltac:(change(off<18446744073709551616);lia)ltac:(reflexivity)))in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32)by(cbn[List.In]in In;lia).
exact(Yyl tab nodes cap next(n2w k)off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia])ltac:(lia)Eq).
- split.
+ intros i off I Diff O;apply Keep.
* intro Eq;apply(Yyl tab nodes cap i(n2w off)72 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia])ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(YagN nodes order cap i next off k NR I Next O ltac:(cbn[List.In]in In;lia)Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs _ _ _ OR J)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 72:word 64))with 72 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(YaNa tab nodes order cap next next j k Layout Next Next J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
Qed.
End Qal5.

Module QcVj.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import QaA2 QcVg QVm Q80 QaCe.
Import Qalq Qal5.
Theorem YgiP {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
Yzb s tab ni size stride keys nodes order count cap ->Yaj s tab 56 root ->
YIN s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
(YC0 s tab ni(n2w cap) \/ (Yaj s tab 72 ni /\ exists successor,Ykm s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->Ykm s nodes nl 24 bits ->w2n(YjY s nodes nl 16)<=cap ->
(forall j,w2n j<w2n count ->exists i,memory s(Ye8 order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ Yfz(memory s)nodes i 16=j) ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YHM t tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Layout as(Ranges & BI & Count & _ & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo & NR & OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbJ nodes ni(n2w off))).
{ intros off Test;destruct Head as[H|(H & successor & Link)].
- apply(Yd3I entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl H Ix Ns Call);cbn[List.In];intuition congruence.
- destruct(Ybxk entry z tab nodes ni successor d id Code eq_refl eq_refl H IZ Link Ns Call)as(_ & D & _);apply D;cbn[List.In];intuition congruence. }
assert(Effects:id=ValWord ni /\ Yfa z nodes ni 24 d /\
(forall off,off<64 ->Yj z tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>ni ->off<32 ->memory z(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory z(Ye8 order j)=memory s(Ye8 order j))).
{ destruct Head as[H|(H & successor & Link)].
- exact(Ycdj entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl H Ns Call).
- exact(Yc4P entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl H IZ Link Ns Call). }
destruct Effects as(-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzb pre tab ni size stride keys nodes order count cap)by exact(YbtQ s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_ & Top & Bounds & _).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(YHM fin tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni nl)(Ymu tag ni nl d bits)).
apply(Yf25 pre fin tab nodes order keys size stride cap root count ni nl n p d live tag ret Lay).
- destruct Root as(RD & Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell].
- exact Tr.
- exact(YcyE s(memory pre)nodes nodes root bits live tag Links(proj1 Tree)Top Field).
- exact BL.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- split;[exact Internal|rewrite Dom;apply Domain;auto].
- destruct TL as(Val & M);split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact M].
- unfold YjY;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Ord.
- rewrite Dom;apply Domain;auto.
- rewrite Dom;apply Domain;auto.
- intros j J;destruct(Entries j J)as(i & E & Kind & Pos);exists i;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|].
split;[exact Kind|]. unfold Yfz;destruct Kind as[(V & _)| ->].
+ rewrite(Field i 16 V eq_refl);exact Pos.
+ change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Pos.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- exact Tail.
Qed.

Theorem YjtD {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
Yzb s tab ni size stride keys nodes order count cap ->Yaj s tab 56 root ->
YIN s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
YC0 s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->Ykm s nodes nl 24 bits ->w2n(YjY s nodes nl 16)<=cap ->
(forall j,w2n j<w2n count ->exists i,memory s(Ye8 order j)=Word i /\((live i /\ tag i=bits) \/i=nl) /\ Yfz(memory s)nodes i 16=j) ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YHM t tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni nl)(Ymu tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
exact(YgiP s t tab nodes order keys size stride cap root count ni nl n p d live tag ret
Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict(or_introl Head)Code Bit TL Ord Entries T L N P Run).
Qed.
End QcVj.

Module Qahm.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import QQp Qal4 QQF.
Import QcVj QVm QaA2 QaCe Q80.
Theorem YkAY {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->
YHM s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab next frontier cap stride ->Ykm s nodes next 0 successor ->
((successor=n2w 0 /\ ni=frontier) \/ (successor=ni /\ exists tail,Ykm s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YHM t tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni next)(Ymu tag ni next d bits).
Proof.
intros count bits Lay((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items)Head Link Mode B BI Dist IZ Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links)as NZ.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Yb8s entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(Yc4Q entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag & E1 & Back & KeepHeader & _).
destruct(YbNE entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YC0 pre tab ni(n2w cap) \/ (Yaj pre tab 72 ni /\ exists tail,Ykm pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> & tail & Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read & D);split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(YHM fin tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni next)(Ymu tag ni next d bits)).
apply(YgiP pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret
(YZS pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root).
- exact Tr.
- exact(YcyE s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field).
- exact B.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply Yav;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(YjY z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+ destruct(Items j Prior)as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold Yfz;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold Yfz,Yfa in *;change(memory pre)with(memory z);rewrite Back;reflexivity.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- exact Tail.
Qed.
End Qahm.

Module QabX.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Definition YPQ(frontier:word 64)(rest:list(word 64)):=match rest with[]=>frontier|j::_=>j end.
Definition YP2(frontier:word 64)(rest:list(word 64)):=match rest with[]=>(frontier+n2w 1)%w|_=>frontier end.
Lemma YaQh {F}(s:state 64 F)r j:
let a:=table_arrays_at r in let tab:=Yv r in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcT a in
mapped s ->sourceBase<=w2n tab ->aligned 3 ns ->YlR tab ns ord cap ->w2n j<=cap ->memaddrs s(YbJ ns j(n2w 0)).
Proof.
intros a tab ns ord cap M Low Align R B;pose proof(Y8G _ _ _ _ R)as Sep;destruct R as(Floor & NR & OR).
rewrite(proj2 M);apply Y5E.
- rewrite(YqO ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);lia.
- rewrite(YqO ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n Yy)with scratchStart in OR;change(w2n(n2w 0:word 64))with 0;lia.
- apply aligned_iff in Align;apply aligned_iff;change(w2n ns mod 8=0)in Align;change(w2n(YbJ ns j(n2w 0))mod 8=0).
rewrite(YqO ns j(n2w 0)cap(proj1(proj2 Sep))B eq_refl);change(w2n(n2w 0:word 64))with 0;replace(w2n ns+w2n j*32+0)with(w2n ns+(w2n j*4)*8)by lia;rewrite N.Div0.mod_add;exact Align.
Qed.
Theorem YgPU {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YHM t tab ns ord(Yr2 p ni root)(n2w size)(pos+n2w 1)%w cap(YkM live ni i)(Ymu tag ni i d bits) /\
YsZ(pos+n2w 1)%w(YP2 frontier rest)(tl rest) /\w2n(YP2 frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos(Lay & Head & (Free & ND & All & Link & More) & Bal & Nx & Bound & Linked & _)Sub Path Cut M T D V N P Run.
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:YlR tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_ & Nodes & End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:Ykm s ns i 0(Yri rest))by(split;[exact Link|exact(YaQh s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold YsZ in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((Yri rest=n2w 0 /\ni=frontier) \/ (Yri rest=ni /\exists tail,Ykm s ns ni 0 tail)) /\
w2n ni<=cap /\ni<>i /\ni<>n2w 0 /\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap /\frontier<>i /\frontier<>n2w 0 /\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink & Links);unfold ni,YPQ;split.
+ right;split;[reflexivity|exists(Yri rest);split;[exact JLink|exact(YaQh s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+ split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode & IB & Dist & IZ & NotLive).
split;[exact(YkAY s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(Yri rest)frontier ni n p d live tag value ret Lay Linked Head L Mode ltac:(lia)IB Dist IZ Room Nz NotLive Dead Sub Path Cut M T D V N P Run)|].
assert(Inc:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
unfold YsZ;rewrite Inc;assert(E:(w2n pos+1=?0)=false)by(apply N.eqb_neq;lia);rewrite E;destruct rest as[|j rest].
- change(w2n frontier=2*w2n pos+1)in Bal;unfold YP2;rewrite Yq by lia;unfold cap,YcT in *;cbn[tl length];lia.
- change(w2n frontier=2*w2n pos+N.of_nat(S(S(length rest))))in Bal;rewrite !Nat2N.inj_succ in Bal;change(w2n frontier=2*(w2n pos+1)+N.of_nat(length rest) /\w2n frontier<=cap);lia.
Qed.
End QabX.

Module QcDy.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QabX Qal5 Qalq.
Theorem YkAR {F}(s t:state 64 F)r pos next i rest live bit ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord pos size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next live(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\YdP t tab ks ns ord pos size stride cap /\
Ydj t tab(Yri rest)next cap stride /\YuG t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free & ND & All & Link & Tail)Max M T Bit Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:Ykm s ns i 0(Yri rest))by(split;[exact Link|exact(YaQh s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
destruct(Yc4P s t tab ns ord i(Yri rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id & Mark & Fields & Old & Orders).
destruct(Ybxk s t tab ns i(Yri rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_ & _ & Mem).
pose proof(Y8G _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->Yj t tab off=if decide((tab+n2w off)%w=(tab+n2w 72)%w)then Word(Yri rest)else Yj s tab off).
{ intros off Small;unfold Yj;rewrite Mem,YUG;[reflexivity|].
intros(k & In & Eq);exact(Yyl tab ns cap i(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity)Small Eq). }
assert(Slot:forall off w,off<88 ->off<>72 ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w Small Diff[D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply Ydg in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:Ydj t tab(Yri rest)next cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- split;[rewrite Dom;exact(proj1 Free)|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB & JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(YakF s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End QcDy.

Module QcDz.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QabX Qal5 Qalq.
Import Qbji.
Lemma YlGj {F}(s t:state 64 F)r pos next live bit ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
YdP s tab ks ns ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\YdP t tab ks ns ord pos size stride cap /\
Ydj t tab(n2w 0)(next+n2w 1)%w cap stride /\YuG t tab ns(next+n2w 1)%w live[].
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
assert(U:YC0 s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_ & N & End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(Ya08 s t tab ns next(n2w cap)bit ret(proj1 M)T Bit U ltac:(now rewrite C)Ns Run)as(Id & Mem).
pose proof(Y8G _ _ _ _ R)as Sep.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(HMem:forall off,off<88 ->Yj t tab off=if decide((tab+n2w off)%w=(tab+n2w 64)%w)then Word(next+n2w 1)%w else Yj s tab off).
{ intros off Small;unfold Yj;rewrite Mem,YUG;[reflexivity|].
intros(k & In & Eq);exact(Yyl tab ns cap next(n2w k)off Sep B ltac:(destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity)Small Eq). }
assert(Slot:forall off w,off<88 ->off<>64 ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w Small Diff[D V];split;[rewrite Dom;exact D|rewrite HMem by lia;destruct(decide _)as[E|E];[apply Ydg in E;[lia|change(off<18446744073709551616);lia|reflexivity]|exact V]]. }
assert(H:Ydj t tab(n2w 0)(next+n2w 1)%w cap stride).
{ intros off v Cases;destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
- apply Slot;[lia|discriminate|apply Head;auto].
- split;[rewrite Dom;exact(proj1(Head 64 next ltac:(auto)))|rewrite HMem by lia;destruct(decide _);congruence].
- apply Slot;[lia|discriminate|apply Head;auto].
- apply Slot;[lia|discriminate|apply Head;auto]. }
split;[exact Id|split;[unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]]].
split;[apply H;left;reflexivity|split;[constructor|split;constructor]].
Qed.
End QcDz.

Module QcVk.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QabX QcfZ Q1g QZa.
Theorem YkF7 {F}(s t:state 64 F)r count next live slots ni nl n p ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
YdP s tab ks ns ord count size stride cap ->Ydj s tab(Yri slots)next cap stride ->
YuG s tab ns next live slots ->w2n next<=cap+1 ->
live ni ->live nl ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yus,s)=(Some(panSem.Return ret),t) ->
YdP t tab ks ns ord count size stride cap /\Ydj t tab(Yri slots)next cap stride /\YuG t tab ns next live slots.
Proof.
intros a tab ks ns ord size stride cap Layout Head(Free & ND & All & Links)Max Li Ll Ln Bi Bl Bn Bp T I L N P Run.
pose proof Layout as(R & KF & KN & Pos & W & Len & Str & Key & Ns & Count & Ord);pose proof R as(HR & NR & OR).
assert(Read:eval s(YeB 40)=Some(ValWord ns))by(exact(Ydn s tab 40 ns T(proj1 Ns)(proj2 Ns))).
pose proof(Y8G _ _ _ _ R)as Sep.
assert(Slot:forall off w,off+8<=88 ->off<>56 ->Yaj s tab off w ->Yaj t tab off w).
{ intros off w Small Diff[D V];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
assert(Dist:(tab+n2w off)%w<>(tab+n2w 56)%w)by(intro E;apply Ydg in E;[lia|change(off<18446744073709551616);lia|reflexivity]).
assert(Away:Qzl.Yu4(tab+n2w off)%w ns((cap+1)*32))by(left;rewrite Yq by(pose proof(w2n_lt ns);lia);lia).
unfold Yj;rewrite(Yc5h s t tab ns ord cap ni nl n p ret(tab+n2w off)%w R Dist Away Bi Bl Bn Bp T Read I L N P Run);exact V. }
assert(H:Ydj t tab(Yri slots)next cap stride).
{ intros off v Case;apply Slot;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|exact(Head off v Case)]. }
split;[unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|discriminate|assumption]]|split|lia]|split;[exact H|]].
split;[apply H;left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(YakF s t ns slots Links);intros j J;rewrite Forall_forall in All;destruct(All j J)as(JB & Dead);assert(BJ:w2n j<=cap)by lia.
destruct(YaOL s t tab ns ni nl n p ret T Read I L N P Run(YbJ ns j(n2w 0)))as[Same|(v & Val & In)];[exact Same|exfalso].
assert(Hdr:(tab+n2w 56)%w<>YbJ ns j(n2w 0))by(exact(Yyl tab ns cap j(n2w 0)56 Sep BJ eq_refl eq_refl)).
unfold YOz in In;cbn[List.In]in In;repeat destruct In as[Eq|In];try contradiction;apply(f_equal fst)in Eq;cbn[fst]in Eq.
all:try contradiction.
all:match type of Eq with YbJ _ ?i(n2w ?k)=_=>destruct(YagN ns ord cap i j k 0 NR ltac:(assumption)BJ ltac:(reflexivity)ltac:(reflexivity)Eq)as[EI EO];first[discriminate EO|subst j;contradiction]end.
Qed.
End QcVk.

Module QcVl.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import QabX QcDy QcDz.
Lemma YlLF {F}(s:state 64 F)tab ns next live more slots:
YuG s tab ns next live slots ->(forall j,more j ->live j) ->YuG s tab ns next more slots.
Proof. intros(H & U & All & Links)Sub;split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact All];intros j(B & Dead);split;[exact B|auto]. Qed.
Theorem Yfr9 {F}(s t:state 64 F)r count frontier live nl rest d ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in let ni:=YPQ frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord count size stride cap ->
Ydj s tab(Yri rest)frontier cap stride ->YuG s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ni /\YdP t tab ks ns ord count size stride cap /\
Ydj t tab(Yri(tl rest))(YP2 frontier rest)cap stride /\
YuG t tab ns(YP2 frontier rest)(YkM live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni Low Al Layout Head Pool Max M T D Run;destruct rest as[|j tail].
- exact(YlGj s t r count frontier(YkM live ni nl)d ret Layout Head Max M T D Run).
- destruct(YkAR s t r count frontier j tail(fun i=>live i \/i=nl)d ret Low Al Layout Head Pool Max M T D Run)as(Id & Lay & H & New).
split;[exact Id|split;[exact Lay|split;[exact H|]]];apply(YlLF t tab ns frontier _ _ tail New).
unfold ni,YPQ,YkM;tauto.
Qed.
End QcVl.

Module Qbv4.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import QabX QcDy QcDz.
Import QQ7 QcVk QcVl.
Theorem Yjgi {F}(s t:state 64 F)r count frontier live nl rest n p d ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in let ni:=YPQ frontier rest in let next:=YP2 frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord count size stride cap ->
Ydj s tab(Yri rest)frontier cap stride ->YuG s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YdP t tab ks ns ord count size stride cap /\Ydj t tab(Yri(tl rest))next cap stride /\
YuG t tab ns next(YkM live ni nl)(tl rest).
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yfr9 entry z r count frontier live nl rest d id Low Al Layout Head(YadQ s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> & Lay & H & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(PoolPre:YuG pre tab ns next(YkM live ni nl)(tl rest))by(exact(YadQ z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaS).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yav;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
assert(Z:YkM live ni nl ni)by(right;left;reflexivity).
assert(Y:YkM live ni nl nl)by(right;right;reflexivity).
assert(X:YkM live ni nl n)by(left;exact Ln).
destruct(YkF7 pre fin r count next(YkM live ni nl)(tl rest)ni nl n p ret Lay H PoolPre Max' Z Y X BI BL BN BP Tp Ip Lp Np Pp Tail)as(Lt & Ht & End).
split;[exact Lt|split;[exact Ht|exact(YadQ fin(YcP s fin(strlit "ni"))tab ns next(YkM live ni nl)(tl rest)eq_refl eq_refl End)]].
Qed.
End Qbv4.

Module QbtF.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QabX Qal4.
Theorem YdQD {F}(s t:state 64 F)r pos next i rest live value ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord pos size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next live(i::rest) ->
w2n next<=cap ->w2n pos<cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord i /\globals t=globals s /\YdP t tab ks ns ord(pos+n2w 1)%w size stride cap /\
Ydj t tab(Yri rest)next cap stride /\YuG t tab ns next(fun j=>live j \/j=i)rest.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free & ND & All & Link & Tail)Max Pos M T V Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:Ykm s ns i 0(Yri rest))by(split;[exact Link|exact(YaQh s r i M Low Al(proj1 Layout)B)]).
destruct(Yb8s s t tab i(Yri rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Id & G & H & Lay).
destruct(YbNE s t tab i(Yri rest)next size stride ks ns ord pos cap value ret M T V Head Nz L B Pos Layout Run)as(Old & _).
split;[exact Id|split;[exact G|split;[exact Lay|split;[exact H|]]]].
split;[apply H;left;reflexivity|split;[exact Unique|split]].
- rewrite Forall_forall in Others|-*;intros j J;destruct(Others j J)as(JB & JD);split;[exact JB|intros[Live|Eq];[contradiction|subst j;contradiction]].
- apply(YakF s t ns rest Tail);intros j J;rewrite Forall_forall in Others;pose proof(proj1(Others j J))as JB;apply Old;[lia|intro E;subst j;contradiction|lia].
Qed.
End QbtF.

Module QalM.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import QQ7 Qbv4 QbtF QabX.
Theorem YgPV {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YdP t tab(array_keys a)ns ord(pos+n2w 1)%w size(table_stride r)cap /\
Ydj t tab(Yri(tl rest))(YP2 frontier rest)cap(table_stride r) /\
YuG t tab ns(YP2 frontier rest)(YkM live ni i)(tl rest) /\
YHM t tab ns ord(Yr2 p ni root)(n2w size)(pos+n2w 1)%w cap(YkM live ni i)(Ymu tag ni i d bits) /\
YsZ(pos+n2w 1)%w(YP2 frontier rest)(tl rest) /\w2n(YP2 frontier rest)<=cap.
Proof.
intros a ns tab size ord cap ni bits Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(YgPU s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal & Balance & NewMax).
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Linked & _).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YPQ;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YdQD entry z r pos frontier i rest live value id Low Al Lay Head(YadQ s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(PoolPre:YuG pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(YadQ z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YP _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yav;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
change(w2n(YP2 frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YP2 frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
destruct(Yjgi pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail)as(Lt & Ht & Pt).
split;[exact Lt|split;[exact Ht|split;[exact(YadQ fin(YcP s fin(strlit "nl"))tab ns(YP2 frontier rest)(YkM live ni i)(tl rest)eq_refl eq_refl Pt)|exact(conj Journal(conj Balance NewMax))]]].
Qed.
End QalM.

Module Qamk.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import QQ7 Qbv4 QbtF QabX.
Import QalM.
Lemma YgbW {F}(s:state 64 F)r pos frontier live tag i rest root:
let ni:=YPQ frontier rest in let next:=YP2 frontier rest in
YqJ s r pos frontier live tag(i::rest)root ->
0<w2n next /\forall j,YkM live ni i j ->0<w2n j<w2n next.
Proof.
intros ni next(Layout & Head & Pool & Bal & Nx & Bound & _).
destruct Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _]Tail];subst.
pose proof Layout as((_ & _ & Lim) & _);change(w2n Yy)with 2952790016 in Lim.
set(cap:=YcT(table_arrays_at r))in *.
assert(Fit:w2n frontier+1<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct rest as[|k tail].
- unfold next,YP2;rewrite Yq by exact Fit;unfold ni,YPQ.
split;[lia|intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia]].
- inversion Tail as[|? ? [K _]Rem];subst;unfold next,YP2,ni,YPQ;split;[lia|intros j[J|[->| ->]];auto].
Qed.
End Qamk.

Module Qanx.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QajA QwH.
Import alignment.
Import Qai8 Q2i Q2w QkU Qjd Qk3.
Import QMs.
Theorem YgPR {F} (s t:state 64 F)tab next frontier size stride keys nodes order pos cap value key ret :
Ya s(strlit "key")key ->w2n key+size<=dimword 64 ->
(w2n(slot_address keys next stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys next stride)) ->
(forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w) ->
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab next frontier cap stride ->next<>n2w 0 -> w2n next<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall bit,w2n bit<size*8 ->Yc6 t(slot_address keys next stride)bit=Yc6 s key bit /\
forall old,old<>next ->w2n old<=cap ->Yc6 t(slot_address keys old stride)bit=Yc6 s(slot_address keys old stride)bit.
Proof.
intros Key SR Sep NoAlias M T V Head NZ Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

destruct(Head 72 next(or_introl eq_refl))as(Fd & Fv).
destruct(YbB6 entry z tab next id eq_refl Fd Fv NZ Node)as(-> & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>72 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Kp:Ya pre(strlit "key")key)by(apply Yav;[discriminate|exact Key]).
assert(Same:forall a,byte_align a<>(tab+n2w 72)%w ->Yg7 pre a=Yg7 s a).
{ intros a Safe;change(Yg7 z a=Yg7 entry a);unfold Yg7,mem_load_byte.
destruct(evaluate_invariants _ _ _ _ Node)as(Dom & _ & End & _);rewrite Outside by exact Safe;rewrite Dom,End;reflexivity. }
intros bit B;destruct(YfGq pre fin tab next size stride keys nodes order pos cap value key ret Cp Tp
(YaS _ _ _)Kp SR Sep Vp(YZS _ _ _ _ _ _ _ _ _ _ LayoutP Ix)Width Tail bit B)as(New & Prior).
set(j:=w2n bit/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
split.
- change(Yc6 fin(slot_address keys next stride)bit=Yc6 s key bit);rewrite New;unfold Yc6;rewrite Same by(apply NoAlias;exact J);reflexivity.
- intros old Dist Bound;assert(Product:w2n old*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Bound).
assert(OldRoom:w2n keys+w2n old*stride+size<=w2n nodes)by nia.
change(Yc6 fin(slot_address keys old stride)bit=Yc6 s(slot_address keys old stride)bit).
rewrite(Prior old Dist OldRoom);unfold Yc6;fold j.
rewrite Same;[reflexivity|intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq].
set(a:=byte_offset(slot_address keys old stride)j).
assert(A:w2n a=w2n keys+w2n old*stride+j)by(unfold a;apply YcBN;pose proof(w2n_lt nodes);lia).
change(w2n a/8*8=w2n(tab+n2w 72)%w)in Eq;rewrite(Yq tab 72 ltac:(pose proof(w2n_lt keys);lia))in Eq;lia.
Qed.
End Qanx.

Module QamT.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9 QHY QLC.
Import Qa0 Qex.
Import Q7t.
Import QwX QMs Qbyx QgP.
Import Q2i QwH QOV QajA.
Import QcpT.
Theorem YdQE {F} (s t:state 64 F)tab free next size stride keys nodes order pos cap value ret :
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab free next cap stride -> free<>n2w 0 -> w2n free<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n keys+w2n free*stride \/ w2n keys+w2n free*stride+size<=w2n a) ->~YTo nodes free a ->a<>Ye8 order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 72)%w ->memory t a=memory s a.
Proof.
intros M T V Head Nonzero Ix P Layout0 Run.
pose proof Layout0 as(Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as(_ & RoomN & RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y3K in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.

destruct(Head 72 free(or_introl eq_refl))as(Fd & Fv).
destruct(YbB6 entry z tab free id eq_refl Fd Fv Nonzero Node)as(-> & Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 -> off<>72 -> Yaj s tab off w -> Yaj pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydg in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:YdP pre tab keys nodes order pos size stride cap).
{ unfold YdP;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
pose proof(YZS pre tab keys nodes order pos size stride cap free LayoutP Ix)as Ready.
intros a Away Out E D A;transitivity(memory pre a);[|exact(Outside a A)].
exact(Yejf pre fin tab free size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail a Away Out E D).
Qed.
End QamT.

Module Qany.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.
Import Qc9 QamO QwW QwX Q54 Qami Qfu QamP QamE.
Import Qanx Qal4 QamT QQp.
Theorem YkAU {F} (s t:state 64 F)tab keys nodes order pos size stride cap root nl successor frontier n witness d key side live tag value ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->Ydj s tab nl frontier cap stride ->nl<>n2w 0 ->Ykm s nodes nl 0 successor ->
YIN s nodes root bits cap live tag ->live n ->~live nl ->w2n nl<=cap ->w2n pos<cap ->w2n d<w2n bits ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Y2k t nodes bits live tag stored n witness d nl key side.
Proof.
intros bits stored Lay Head NZ NextLink Tree Sub Fresh B Pos Cut Facts Query Earlier Above SR M T K V Run.
pose proof Lay as(Ranges & Low & Room & _ & Width & _);pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(WidthBits:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(Prod:w2n nl*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Sep:w2n(slot_address keys nl stride)+size<=w2n key \/w2n key+size<=w2n(slot_address keys nl stride)).
{ unfold slot_address;rewrite Yzo by(pose proof(w2n_lt nodes);nia);unfold YHk,YanC in Above;nia. }
assert(H72:forall j,j<size ->byte_align(byte_offset key j)<>(tab+n2w 72)%w).
{ intros j J Eq;pose proof(proj1(YcaD tab nodes order cap key size Ranges Above SR j J))as Where.
rewrite Eq,Yq in Where by(pose proof(w2n_lt keys);lia);destruct Ranges as(Floor & _);lia. }
pose proof(YgPR s t tab nl frontier size stride keys nodes order pos cap value key ret K SR Sep
H72
M T V Head NZ B Pos Lay Run)as Copy.
destruct(YbNE s t tab nl successor frontier size stride keys nodes order pos cap value ret M T V Head NZ NextLink B Pos Lay Run)as(Keep & _).
pose proof Tree as(O & _ & Bound & _).
assert(Field:forall i off,live i ->off<32 ->memory t(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off)))by(intros i off L J;apply Keep;[exact(Bound i L)|intro E;apply Fresh;rewrite <-E;exact L|exact J]).
assert(Tr:YIN t nodes root bits cap live tag).
{ apply(Y0j s t nodes nodes root bits cap live tag Tree);intros i off L J;split;[exact(Field i off L J)|rewrite(proj1(evaluate_invariants _ _ _ _ Run));auto]. }
assert(Links:link_frame s t nodes nodes bits live tag)by(intros i b L I;unfold YjY;rewrite Field;[reflexivity|exact L|destruct b;reflexivity]).
assert(Old:forall i q,live i ->tag i=bits ->w2n q<w2n bits ->Yc6 t(stored i)q=Yc6 s(stored i)q).
{ intros i q L _ Q;apply(proj2(Copy q ltac:(lia)));[intro Eq;apply Fresh;rewrite <-Eq;exact L|exact(Bound i L)]. }
split;[exact(Ya6t s t nodes nodes bits live tag stored stored n witness d side O(proj1 Tr)Sub Cut Links Old Facts)|].
assert(Qsame:Yc6 t key d=Yc6 s key d).
{ set(j:=w2n d/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(YcaD tab nodes order cap key size Ranges Above SR j J)as(Loc & (Hdr & Node) & Ord).
unfold Yc6;fold j;f_equal;apply(YaN1 _ _ _ _ _ Run).
apply(YdQE s t tab nl frontier size stride keys nodes order pos cap value ret M T V Head NZ B Pos Lay Run).
- change(w2n(byte_align(byte_offset key j))+8<=w2n keys+w2n nl*stride \/w2n keys+w2n nl*stride+size<=w2n(byte_align(byte_offset key j))).
rewrite N.mul_add_distr_r,N.mul_1_l in Room;destruct Loc as[Ge|Le];[right|left];clear -Ge Room Prod Width || clear -Le Low;lia.
- intros(off & In & Eq);apply(Node nl off B ltac:(cbn[List.In]in In;lia));exact Eq.
- apply Ord;lia.
- apply Hdr;lia.
- apply H72;exact J. }
split;[now rewrite Qsame|].
split;[unfold stored;rewrite(proj1(Copy d ltac:(lia)));exact Query|].
destruct Facts as(Path & Leaf & _);destruct(Yay6 s s nodes nodes bits live tag O n witness ltac:(unfold link_frame;intros;reflexivity)Path Sub)as(Valid & _).
intros q Q;rewrite(Old witness q Valid Leaf ltac:(lia));unfold stored;rewrite(proj1(Copy q ltac:(lia)));exact(Earlier q Q).
Qed.
End Qany.

Module Qanz.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.
Import Qjd Qalq Qal5.
Definition YdiB tab nodes cap cell:=YaiJ tab nodes cap cell /\cell<>(tab+n2w 72)%w.
Lemma YhdP tab nodes order cap a:YlR tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->YdiB tab nodes cap(byte_align a).
Proof.
intros R Lo Hi;split;[exact(Ybty _ _ _ _ _ R Lo Hi)|intro E;apply(f_equal w2n)in E].
assert(Lane:w2n(byte_align a)=w2n a/8*8)by(unfold byte_align;rewrite w2n_align;reflexivity).
rewrite Lane,(Yq tab 72 ltac:(pose proof(w2n_lt a);lia))in E;lia.
Qed.
Lemma Ykma tab nodes order cap key size j:
YlR tab nodes order cap ->YHk tab order cap key size ->w2n key+size<=dimword 64 ->j<size ->
YdiB tab nodes cap(byte_align(byte_offset key j)).
Proof.
intros R S Fit J;destruct(YcaD tab nodes order cap key size R S Fit j J)as(Loc & Away & _).
split;[exact Away|intro E;rewrite E,Yq in Loc by(destruct R as(Floor & _);pose proof(w2n_lt nodes);lia);destruct R as(Floor & _);lia].
Qed.
Lemma YgPQ {F}(s t:state 64 F)tab nodes i successor cap bit ret:
w2n i<=cap ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yaj s tab 72 i ->i<>n2w 0 ->Ykm s nodes i 0 successor ->Yaj s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,YdiB tab nodes cap(byte_align a) ->Yg7 t a=Yg7 s a.
Proof.
intros B Code T Bit Head NZ Link Ns Run a((_ & Nodes) & No72).
destruct(Ybxk s t tab nodes i successor bit ret Code T Bit Head NZ Link Ns Run)as(_ & _ & Mem).
apply(YaN1 _ _ _ _ _ Run);rewrite Mem,YUG.
- destruct(decide _);congruence.
- intros(off & In & Eq);apply(Nodes i off B ltac:(cbn[List.In]in In;lia));exact Eq.
Qed.
End Qanz.

Module QanA.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.
Import Qanz Qalq Qal5.
Theorem YkAS {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side successor ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzb s tab ni size stride keys nodes order count cap ->YMK s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Y2k s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YHk tab order cap key size ->w2n key+size<=dimword 64 ->
Yaj s tab 72 ni ->Ykm s nodes ni 0 successor ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored.
Proof.
intros bits stored count Layout(Root & Tree & TL & Back & Entries)NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict(Facts & Query & NewBit & Earlier)Room Width Above SR Head Link Code Bit T L N P K Run.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Layout as(Ranges & BI & Count & Low & _ & _ & _ & _ & _ & Ns & _).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo & NR & OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbJ nodes ni(n2w off))).
{ intros off Test;destruct(Ybxk entry z tab nodes ni successor d id Code eq_refl eq_refl Head IZ Link Ns Call)as(_ & Dom & _);apply Dom;cbn[List.In];intuition congruence. }
destruct(Yc4P entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl Head IZ Link Ns Call)as(-> & Internal & Header & Other & Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzb pre tab ni size stride keys nodes order count cap)by exact(YbtQ s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_ & Top & Bounds & _).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite <-Eq;exact V|exact Small]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Ready:YaBR pre tab keys nodes order root size stride pos ni nl n p d cap live tag).
{ split;[exact Lay|split;[|split;[exact Pr|split;[split;[exact Internal|rewrite Dom;apply Domain;auto]|split;rewrite Dom;apply Domain;auto]]]].
split;[destruct Root as(RD & Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell]|split;[exact Tr|]].
split;[destruct TL as(Val & DomL);split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact DomL]|].
split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Back|].
intros j J;change(w2n j<w2n count)in J;destruct(Entries j J)as(v & E & Valid);exists v;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|exact Valid]. }
pose proof(YgPQ entry z tab nodes ni successor cap d _ BI Code eq_refl eq_refl Head IZ Link Ns Call)as Bytes.
pose proof Ranges as(_ & NR & OR);change(w2n Yy)with 2952790016 in OR.
assert(W:w2n bits=size*8)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;nia]).
assert(BoundD:w2n d<w2n bits)by(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))).
assert(Stable:forall i q,w2n i<=cap ->w2n q<w2n bits ->Yc6 pre(stored i)q=Yc6 s(stored i)q).
{ intros i q B Q;change(Yc6 pre)with(Yc6 z);unfold Yc6;rewrite Bytes;[reflexivity|].
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
assert(Prod:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;exact B).
assert(Slot:w2n(stored i)=w2n keys+w2n i*stride)by(unfold stored,slot_address;apply Yzo;pose proof(w2n_lt nodes);nia).
apply(YhdP _ _ _ _ _ Ranges);change(w2n(stored i+n2w j)%w)with(w2n(byte_offset(stored i)j));rewrite Yzo by(pose proof(w2n_lt nodes);nia);lia. }
assert(Links:link_frame s pre nodes nodes bits live tag)by(intros i b V H;unfold YjY;rewrite Field;[reflexivity|exact V|destruct b;reflexivity]).
destruct(Ya6t s pre nodes nodes bits live tag stored stored n witness d side(proj1 Tree)(proj1 Tr)Sub BoundD Links ltac:(intros;apply Stable;auto)Facts)as(Located & Leaf & Part & Prefix & Opp).
assert(Witness:live witness)by(exact(proj1(Yay6 pre pre nodes nodes bits live tag(proj1 Tr)n witness ltac:(unfold link_frame;intros;reflexivity)Located Sub))).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored).
apply(YgH0 pre fin tab keys nodes order root size stride pos ni nl n p d cap live tag key witness side ret Ready NZ BL Pos Dist IZ LZ Fresh Free Sub Strict Located Leaf Part Prefix).
- change(Yc6 z key d=Some side);unfold Yc6;rewrite Bytes;[exact Query|apply(Ykma tab nodes order cap key size(w2n d/8)Ranges Above SR ltac:(apply N.Div0.div_lt_upper_bound;lia))].
- exact(eq_trans(Stable nl d BL BoundD)NewBit).
- intros q Q;change(Yc6 pre(stored nl)q=Yc6 pre(stored witness)q);rewrite(Stable nl q BL ltac:(lia)),(Stable witness q(Bounds witness Witness)ltac:(lia));exact(Earlier q Q).
- exact Opp.
- exact Room.
- exact Width.
- exact Above.
- exact SR.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact L].
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- apply Yav;[discriminate|exact K].
- apply Yav;[discriminate|exact Bit].
- exact Tail.
Qed.
End QanA.

Module QanB.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Qk3 Qaas Qmi QkU Qai8 Q2w QagC Q0N Qah5 Q4T QHy Q8k Q3Z.
Import Qaih QanA.
Theorem YhFC {F} (s t:state 64 F)tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret:
let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in let count:=(pos+n2w 1)%w in
Yzb s tab ni size stride keys nodes order count cap ->YMK s tab nodes order root(n2w size)pos nl cap live tag ->
(forall i,live i ->i<>n2w 0) ->w2n nl<=cap ->w2n pos<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
Y2k s nodes bits live tag stored n witness d nl key side ->w2n keys+(cap+1)*stride<=w2n nodes ->size<=stride ->YHk tab order cap key size ->w2n key+size<=dimword 64 ->
(YC0 s tab ni(n2w cap) \/(Yaj s tab 72 ni /\exists successor,Ykm s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ya s(strlit "key")key ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni nl)(Ymu tag ni nl d bits)stored.
Proof.
intros bits stored count Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Mode Code Bit T L N P K Run.
destruct Mode as[Head|(Head & succ & Next)].
- exact(Yf1x s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Code Bit T L N P K Run).
- exact(YkAS s t tab nodes order keys size stride cap root pos ni nl n p d live tag key witness side succ ret Layout Stage NZ BL Pos Dist IZ LZ Fresh Free Sub Par Strict Facts Room Width Above SR Head Next Code Bit T L N P K Run).
Qed.
End QanB.

Module Qaml.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu Qah6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.
Import Qaih Qaas QkU Qk3 Q0N QHy.
Import Qany QanB QQF Qal4 QQp.
Theorem YkAZ {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next successor frontier ni n p d live tag key witness side value ret:
let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdP s tab keys nodes order pos size stride cap ->
YFk s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab next frontier cap stride ->Ykm s nodes next 0 successor ->
((successor=n2w 0 /\ni=frontier) \/(successor=ni /\exists tail,Ykm s nodes ni 0 tail)) ->
w2n next<=cap ->w2n ni<=cap ->ni<>next ->ni<>n2w 0 ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
YEY s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YyW t tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored.
Proof.
intros count bits stored Lay(Ranges & _ & _ & _ & _ & _ & Root & Tree & Index)Head Link Mode B BI Dist IZ Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Above SR K M T Bit V N P Run.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K,V in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Yb8s entry z tab next successor frontier size stride keys nodes order pos cap value id M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(Yc4Q entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Tag & E1 & Back & KeepHeader & _).
destruct(YbNE entry z tab next successor frontier size stride keys nodes order pos cap value _ M eq_refl eq_refl Head LZ Link B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YC0 pre tab ni(n2w cap) \/ (Yaj pre tab 72 ni /\ exists tail,Ykm pre nodes ni 0 tail)).
{ destruct Mode as[(-> & ->)|(-> & tail & Val)].
- left;intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto.
- right;split;[apply Next;left;reflexivity|exists tail].
destruct Val as(Read & D);split;[unfold Yfa;change(memory pre)with(memory z);rewrite(Old ni 0 BI Dist ltac:(lia));exact Read|rewrite Dom;exact D]. }
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YMK pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(KeepHeader 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf & E & Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
pose proof(YkAU entry z tab keys nodes order pos size stride cap root next successor frontier n witness d key side live tag value(ValWord next)Lay Head LZ Link Tree Sub Free B Pos ltac:(apply(N.lt_le_trans _ _ _ Strict);exact(proj1(proj2(proj1 Tree n Sub)))))as KF.
specialize(KF Facts Query Earlier Above SR M eq_refl eq_refl eq_refl Call).
pose proof Lay as(_ & _ & KeyRoom & _ & Width & _).
change(YyW fin tab nodes order(Yr2 p ni root)size count cap(YkM live ni next)(Ymu tag ni next d bits)stored).
exact(YhFC pre fin tab nodes order keys size stride cap root pos ni next n p d live tag key witness side ret
(YZS pre tab keys nodes order count size stride cap ni Layout ltac:(lia))Stage NZ B ltac:(lia)
Dist IZ LZ Fresh Free Sub Pr Strict KF KeyRoom Width Above SR Alloc
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yav;[discriminate|exact Bit])ltac:(apply Yav;[discriminate|exact T])
(YaS _ _ _)ltac:(apply Yav;[discriminate|exact N])ltac:(apply Yav;[discriminate|exact P])ltac:(apply Yav;[discriminate|exact K])Tail).
Qed.
End Qaml.

Module Qam8.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import QcVj QVm QaA2 QaCe Q80.
Theorem YeFI {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdP s tab keys nodes order pos size stride cap ->
YHM s tab nodes order root(n2w size)pos cap live tag ->
Ydj s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->
insertion_parent live tag(YlN s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YHM t tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni next)(Ymu tag ni next d bits).
Proof.
intros ni count bits Lay((Ranges & _ & _ & _ & _ & _ & Root & Tree & Index) & Links & Items)Head Room Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links)as NZ.
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof Ranges as(_ & _ & OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y7U entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> & Gl & Next & Layout).
destruct(YbsC entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag & E1 & Back).
destruct(YaSu entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old & Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YC0 pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_ & _ & Bounds & _).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbJ nodes i(n2w off))=memory s(YbJ nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite <-Eq;exact Valid|exact Low]. }
assert(Tr:YIN pre nodes root bits cap live tag).
{ apply(Y0j s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(YlN pre nodes)root d p n).
{ destruct Par as[R|(VP & Cut & Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold YlN,Yfa in *;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(YHM fin tab nodes order(Yr2 p ni root)(n2w size)count cap(YkM live ni next)(Ymu tag ni next d bits)).
apply(YjtD pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret
(YZS pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(YbR8 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root).
- exact Tr.
- exact(YcyE s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field).
- exact B.
- intro Eq;rewrite Eq in IS;lia.
- intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply Yav;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(YjY z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+ destruct(Items j Prior)as(i & E & Valid & Tag' & Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold Yfz;rewrite(Field i 16 Valid eq_refl);exact Position].
+ assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold Yfz,Yfa in *;change(memory pre)with(memory z);rewrite Back;reflexivity.
- apply Yav;[discriminate|exact T].
- apply YaS.
- apply Yav;[discriminate|exact N].
- apply Yav;[discriminate|exact P].
- exact Tail.
Qed.
End Qam8.

Module Qam9.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import Qaas QabX QalM Qamk Qaml Qfu QahP Qk3 QkU Q8k.
Import Qaii Qam8 QVn.
Theorem YiSx {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>QkU.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag[]root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
YEY s ns bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YHk tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YqJ t r(pos+n2w 1)%w((ni+n2w 1)%w)(YkM live ni frontier)(Ymu tag ni frontier d bits)[](Yr2 p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_ & NR & OR) & _);change(w2n Yy)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold YsZ in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> & _)|(J & _)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(YcnC s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt & Ht).
pose proof(YeFI s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(Yf1J s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & Pt & St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YbHf t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold YsZ;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End Qam9.

Module QalN.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import Qaas QabX QalM Qamk Qaml Qfu QahP Qk3 QkU Q8k.
Theorem YgPX {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>QkU.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
YEY s ns bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YHk tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YqJ t r(pos+n2w 1)%w(YP2 frontier rest)(YkM live ni i)(Ymu tag ni i d bits)(tl rest)(Yr2 p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct(YgPV s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(LayT & HT & PoolT & LinkedT & BalanceT & MaxT).
destruct(YgbW s r pos frontier live tag i rest root Row)as(NxT & BoundT).
destruct Row as(Lay & Head & (Free & ND & All & Link & More) & Bal & Nx & Bound & Linked & Part & Prefix).
inversion ND as[|? ? Fresh Unique];subst;inversion All as[|? ? [Ix Dead]Valid];subst;change(0<w2n frontier<=cap)in Nx.
assert(R:YlR tab ns ord cap)by exact(proj1 Lay).
assert(Sz:cap+3<dimword 64)by(destruct R as(_ & Nodes & End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
assert(L:Ykm s ns i 0(Yri rest))by(split;[exact Link|exact(YaQh s r i M Low Al R ltac:(change(w2n i<=cap);lia))]).
unfold YsZ in Bal;assert(Test:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Test in Bal.
assert(Room:w2n pos<cap)by lia.
assert(Choice:((Yri rest=n2w 0 /\ni=frontier) \/ (Yri rest=ni /\exists tail,Ykm s ns ni 0 tail)) /\
w2n ni<=cap /\ni<>i /\ni<>n2w 0 /\~live ni).
{ destruct rest as[|j rest].
- split;[left;split;reflexivity|change(w2n frontier<=cap /\frontier<>i /\frontier<>n2w 0 /\~live frontier)].
split;[lia|split;[intro Eq;rewrite Eq in Ix;lia|split;[intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia|intro Alive;pose proof(Bound _ Alive);lia]]].
- inversion Valid as[|? ? [J DeadJ]Later];subst;destruct More as(JLink & Links);unfold ni,YPQ;split.
+ right;split;[reflexivity|exists(Yri rest);split;[exact JLink|exact(YaQh s r j M Low Al R ltac:(change(w2n j<=cap);lia))]].
+ split;[lia|split;[intro E;apply Fresh;left;congruence|split;[intro E;rewrite E in J;change(0<0<w2n frontier)in J;lia|exact DeadJ]]]. }
destruct Choice as(Mode & IB & Dist & IZ & NotLive).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct(YkAZ s t tab(array_keys a)ns ord pos size(table_stride r)cap root i(Yri rest)frontier ni n p d live tag key witness side value ret Lay(proj1 Linked)Head L Mode ltac:(lia)IB Dist IZ Room Nz NZ NotLive Dead Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run)as(_ & PT & ST).
split;[exact LayT|split;[exact HT|split;[exact PoolT|split;[exact BalanceT|split;[exact(conj NxT MaxT)|split;[exact BoundT|exact(conj LinkedT(conj PT ST))]]]]]].
Qed.
End QalN.

Module QTH.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import Qaas QabX QalM Qamk Qaml Qfu QahP Qk3 QkU Q8k.
Import Qam9 QalN.
Definition Ybnv(frontier:word 64)(slots:list(word 64)):=hd frontier slots.
Definition Ybbi(frontier:word 64)(slots:list(word 64)):=match slots with[]=>(frontier+n2w 1)%w|_::rest=>YPQ frontier rest end.
Definition Ya13(frontier:word 64)(slots:list(word 64)):=match slots with[]=>((frontier+n2w 1)+n2w 1)%w|_::rest=>YP2 frontier rest end.
Definition Y9K(frontier:word 64)(slots:list(word 64))cap:=slots=[] ->w2n frontier+2<=cap.
Theorem YjN3 {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let i:=Ybnv frontier slots in let ni:=Ybbi frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>QkU.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
YEY s ns bits live tag stored n witness d side ->Yc6 s key d=Some side ->
(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->
YHk tab ord cap key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
YqJ t r(pos+n2w 1)%w(Ya13 frontier slots)(YkM live ni i)(Ymu tag ni i d bits)(tl(tl slots))(Yr2 p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(YiSx s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(YgPX s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End QTH.

Module QamU.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import alignment.
Import Parameters.
Import QTH QFL QalN QabX QAu Qar Qa4.
Theorem Yk4l {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let i:=Ybnv frontier slots in let ni:=Ybbi frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YHk tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
exists p,YqJ t r(pos+n2w 1)%w(Ya13 frontier slots)(YkM live ni i)(Ymu tag ni i d bits)(tl(tl slots))(Yr2 p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(YMv s ns live tag stored(n2w(size*8)))in Parts;change(YRa s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(Yawj s t Yka ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 ns T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEY s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:YqJ u r pos frontier live tag slots root).
{ apply(YIx s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YEY u ns bits live tag stored n leaf d side)by(change(YEY(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(YlN u ns)root d p n)by(change(insertion_parent live tag(YlN(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Yc6 u key d=Some side)by(change(Yc6(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Yc6 u key q=Yc6 u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Yc6(Yl u)key q=Yc6(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
pose proof(YjN3 u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YIx fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
End QamU.

Module Qal6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QatI.
Import Qaz1 Q80.
Import QazX.
Import Qki Qad QaBU.
Import QNQ Qja QgP QZ.
Import QaCB QayK QaL.
Import QWX.
Import QaAL QayJ QaAx QaDj.
Import QaK6 Qbf QaG Qe0 Qa4 Qar Qaq Qh6 Qzl Qvx Qc9 QY QmM.
Import QbT QmB Qk3 QkU Qjd Q8k.
Import alignment.
Import Q3Z QaPM QaPN QaPO QVm Qra Qal3 QaCe QaEv Qaja QHy QPK Qds Qk2.
Import QQ7 QFL QaPP.
Import QKv Qjo Qaec Q8E Qb8L Qbfy Qdk QaZz QQb QaA QcD.
Theorem Yc0v {F}(s t:state 64 F)r pos next live tag slots root idx value ret:
let size:=Yas r in let tab:=Yv r in let a:=table_arrays_at r in let nodes:=array_nodes a in let cap:=YcT a in
YqJ s r pos next live tag slots root ->live idx ->tag idx=n2w(size*8) ->
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPV,s)=(Some(panSem.Return ret),t) ->
YqJ t r pos next live tag slots root /\Yva(YCM r)(memory s)(memory t).
Proof.
intros size tab a nodes cap(Layout & Head & Pool & Bal & Nx & Bound & Linked & Part & Pref)Li Leaf T I V Run.
set(ks:=array_keys a);set(ord:=array_order a);set(stride:=table_stride r).
change(YdP s tab ks nodes ord pos size stride cap)in Layout.
pose proof Layout as(Ranges & Low & Room & P & W & Len & Str & Keys & Ns & Count & Order).
assert(B:w2n idx<=cap)by(pose proof(Bound idx Li);change(0<w2n next<=cap)in Nx;lia).
pose proof(Ydn _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(Ya09 _ _ _ _ _ _ Read I V Run)as(Dom & Mem).
assert(Sep:=Y8G _ _ _ _ Ranges).
assert(Keep:forall off v,off<88 ->Yaj s tab off v ->Yaj t tab off v).
{ intros off v Fit(D & Cell);split;[now rewrite Dom|unfold Yj;rewrite Mem;[exact Cell|exact(Yyl tab nodes cap idx(n2w 8)off Sep B ltac:(reflexivity)Fit)]]. }
pose proof(YcEM s t tab ks nodes ord root size stride pos cap live tag idx value ret(conj(proj1 Linked)(conj Part Pref))Low Room W Li Leaf T I V Run)as(_ & Part' & Pref').
pose proof(YfgR s t tab nodes ord root(n2w size)pos cap live tag idx value ret Linked Li ltac:(rewrite word_mul_n2w;exact Leaf)T I V Run)as Tree.
split.
- split.
+ change(YdP t tab ks nodes ord pos size stride cap);unfold YdP;repeat first[assumption|solve[eapply Keep;[lia|assumption]]|split;[apply Keep;[lia|assumption]|]|split;[assumption|]].
+ split.
* intros off v Cases;apply Keep;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|exact(Head _ _ Cases)].
* split.
-- destruct Pool as(H & U & A & Links);split;[apply Keep;[lia|exact H]|split;[exact U|split;[exact A|apply(YakF s t nodes slots Links)]]].
intros j J;rewrite Forall_forall in A;pose proof(proj1(A j J))as Valid;apply Mem;apply(YeRV nodes cap j idx 8(proj1(proj2 Sep)));[change(0<w2n next<=cap)in Nx;lia|exact B|left;reflexivity].
-- exact(conj Bal(conj Nx(conj Bound(conj Tree(conj Part' Pref'))))).
- intros addr Out;apply Mem;intros ->;apply Out;exists nodes,((cap+1)*32);split;[right;right;left;auto|].
unfold YA;rewrite(YqO nodes idx(n2w 8)cap(proj1(proj2 Sep))B ltac:(reflexivity));change(w2n(n2w 8:word 64))with 8;lia.
Qed.
End Qal6.

Module QUH.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import Q0N.
Import QamU QTH Qdk QabX QFL Qal6 QAu Qar Qa4.
Definition Yb4v {F}(s:state 64 F)r pos frontier live tag slots root:=
YqJ s r pos frontier live tag slots root \/
let i:=Ybnv frontier slots in let ni:=Ybbi frontier slots in exists p d,YqJ s r(pos+n2w 1)%w(Ya13 frontier slots)(YkM live ni i)(Ymu tag ni i d(n2w(Yas r)*n2w 8)%w)(tl(tl slots))(Yr2 p ni root).
Theorem YjN2 {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->Yb4v t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YqJ pre r pos frontier live tag slots root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yc0v pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YIx fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:YqJ pre r pos frontier live tag slots root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yk4l pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p & Post).
exists p,d;apply(YIx fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.
End QUH.

Module QUQ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import QUH QTH Qdk QFL QabX QAu Qar Qa4.
Lemma Ygsr {F}(s t:state 64 F)r pos frontier live tag slots root:
Yl t=Yl s ->Yb4v s r pos frontier live tag slots root ->Yb4v t r pos frontier live tag slots root.
Proof.
intros Fr[Old|(p & d & New)].
- left;exact(YIx s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)Old).
- right;exists p,d;exact(YIx s t _ _ _ _ _ _ _(f_equal(@memory 64 F)Fr)(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)New).
Qed.
Theorem Ycwz {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag slots root ->Y9K frontier slots cap ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yb4v t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Ygsr last);[reflexivity|].
apply(YjN2 st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YIx s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QUQ.

Module QbCt.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QamT Qzl Qaq.
Theorem YgPS {F}(s t:state 64 F)tab i next size stride ks ns ord pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab i next cap stride -> i<>n2w 0 -> w2n i<=cap -> w2n pos<cap ->
YdP s tab ks ns ord pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab ks ns ord cap stride ->
YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Nz Ix P Layout Call base bytes cell(HT & KS & NS & OS) (Lo & Hi).
unfold YS in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
apply(YdQE s t tab i next size stride ks ns ord pos cap value ret M T V Head Nz Ix P Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(YaPR tab ns ord cap i cell(proj1 Layout)Ix);unfold Yu4;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs ord pos cap OR ltac:(lia))in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End QbCt.

Module QdlG.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QabX Qal5 Qalq.
Import Qaq Qbji Qzl.
Lemma YlGk {F}(s t:state 64 F)r pos next bit ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
YdP s tab ks ns ord pos size stride cap ->Ydj s tab(n2w 0)next cap stride ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab ks ns ord cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Layout Head B M T Bit Run.
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
assert(U:YC0 s tab next(n2w cap))by(intros off v Cases;apply Head;destruct Cases as[Eq|[Eq|Eq]];auto).
assert(C:w2n(n2w cap:word 64)=cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|destruct R as(_ & N & End);change(w2n Yy)with 2952790016 in End;change(dimword 64)with 18446744073709551616;lia]).
destruct(Ya08 s t tab ns next(n2w cap)bit ret(proj1 M)T Bit U ltac:(now rewrite C)Ns Run)as(Id & Mem).
intros base bytes cell(HT & KS & NS & OS) (Lo & Hi);unfold YS in HT,NS.
rewrite Mem,YUG.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct R as(H & _);pose proof(w2n_lt ns);lia);destruct R as(H & _);lia|reflexivity].
- apply(YaPR tab ns ord cap next cell R B);unfold Yu4;lia.
Qed.
Theorem YkAT {F}(s t:state 64 F)r pos next i rest live bit ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord pos size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next live(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab ks ns ord cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Al Layout Head(Free & ND & All & Link & Tail)Max M T Bit Run.
inversion All as[|? ? [Ix Dead]Others];subst;inversion ND as[|? ? Fresh Unique];subst.
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n next)in Ix;lia).
assert(B:w2n i<=cap)by lia.
assert(L:Ykm s ns i 0(Yri rest))by(split;[exact Link|exact(YaQh s r i M Low Al(proj1 Layout)B)]).
pose proof Layout as(R & KF & KN & P & W & Len & Str & Key & Ns & Count & Ord).
destruct(Yc4P s t tab ns ord i(Yri rest)cap bit ret R B(proj1 M)T Bit Free Nz L Ns Run)as(Id & Mark & Fields & Old & Orders).
destruct(Ybxk s t tab ns i(Yri rest)bit ret(proj1 M)T Bit Free Nz L Ns Run)as(_ & _ & Mem).
intros base bytes cell(HT & KS & NS & OS) (Lo & Hi);unfold YS in HT,NS.
rewrite Mem,YUG.
- destruct(decide _)as[Eq|Diff];[apply(f_equal w2n)in Eq;rewrite Yq in Eq by(destruct R as(H & _);pose proof(w2n_lt ns);lia);destruct R as(H & _);lia|reflexivity].
- apply(YaPR tab ns ord cap i cell R B);unfold Yu4;lia.
Qed.
End QdlG.

Module QbCu.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import QabX QcDy QcDz.
Import QQ7 QcVk QcVl.
Import Qaq QcfZ QdlG.
Theorem YgbZ {F}(s t:state 64 F)r count frontier live nl rest n p d ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in let ni:=YPQ frontier rest in let next:=YP2 frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord count size stride cap ->
Ydj s tab(Yri rest)frontier cap stride ->YuG s tab ns frontier(fun j=>live j \/j=nl)rest ->
w2n frontier<=cap ->w2n next<=cap+1 ->live n ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yo7,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab ks ns ord cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap ni next Low Al Layout Head Pool Max Max' Ln BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Yo7 with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yus)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yfr9 entry z r count frontier live nl rest d id Low Al Layout Head(YadQ s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call)as(-> & Lay & H & New).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(PoolPre:YuG pre tab ns next(YkM live ni nl)(tl rest))by(exact(YadQ z pre _ _ _ _ _ eq_refl eq_refl New)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "ni")ni)by(apply YaS).
assert(Lp:Ya pre(strlit "nl")nl)by(apply Yav;[discriminate|exact L]).
assert(Np:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
intros base bytes cell Apart Own.
transitivity(memory pre cell).
- pose proof Lay as(R & _ & _ & _ & _ & _ & _ & _ & Ns & _).
assert(Read:eval pre(YeB 40)=Some(ValWord ns))by(exact(Ydn pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
destruct Apart as(HT & _ & NS & _);destruct Own as(Lo & Hi);unfold YS in HT,NS.
assert(Root:cell<>(tab+n2w 56)%w).
{ intro Eq;apply(f_equal w2n)in Eq;change(YlR tab ns ord cap)in R;destruct R as(HR & _);rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
assert(Area:Qzl.Yu4 cell ns((cap+1)*32))by(unfold Qzl.Yu4;lia).
exact(Yc5h pre fin tab ns ord cap ni nl n p ret cell R Root Area BI BL BN BP Tp Read Ip Lp Np Pp Tail).
- change(memory z cell=memory entry cell);destruct rest as[|j tail].
+ exact(YlGk entry z r count frontier d _ Layout Head Max M eq_refl eq_refl Call base bytes cell Apart Own).
+ exact(YkAT entry z r count frontier j tail(fun j=>live j \/j=nl)d _ Low Al Layout Head(YadQ s entry _ _ _ _ _ eq_refl eq_refl Pool)Max M eq_refl eq_refl Call base bytes cell Apart Own).
Qed.
End QbCu.

Module QcDA.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import QQ7 Qbv4 QbtF QabX.
Import Qaq QbCt QbCu.
Theorem YgPW {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct(YgPU s t r pos frontier live tag i rest root n p d value ret Low Al Pos Row Sub Path Cut M T D V N P Run)as(Journal & Balance & NewMax).
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Linked & _).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YPQ;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YdQD entry z r pos frontier i rest live value id Low Al Lay Head(YadQ s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(PoolPre:YuG pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(YadQ z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YP _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yav;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
change(w2n(YP2 frontier rest)<=cap)in NewMax.
assert(Fit:w2n(YP2 frontier rest)<=cap+1)by lia.
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(YgbZ pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(YgPS entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End QcDA.

Module QdlH.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import alignment.
Import Parameters.
Import QFL QalN QabX QAu Qar Qa4.
Import QcDA Qaq.
Theorem Yk4q {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
YHk tab ord cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(YMv s ns live tag stored(n2w(size*8)))in Parts;change(YRa s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(Yawj s t Yka ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 ns T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEY s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:YqJ u r pos frontier live tag(i::rest)root).
{ apply(YIx s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YEY u ns bits live tag stored n leaf d side)by(change(YEY(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(YlN u ns)root d p n)by(change(insertion_parent live tag(YlN(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Yc6 u key d=Some side)by(change(Yc6(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Yc6 u key q=Yc6 u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Yc6(Yl u)key q=Yc6(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(YgPW u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End QdlH.

Module QdlI.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import Q0N.
Import Qdk QabX QFL Qal6 QAu Qar Qa4.
Import QdlH Qjo Qaq.
Theorem YkAL {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,Ynz base bytes tab(array_keys a)nodes order cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YqJ pre r pos frontier live tag(i::rest)root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yc0v pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT & KS & NS & OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b & len & Seg & At);unfold YA in At,Own;unfold YS in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in *;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:YqJ pre r pos frontier live tag(i::rest)root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yk4q pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End QdlI.

Module QabY.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import Qdk QFL QabX QAu Qar Qa4.
Import QdlI Qaq.
Theorem YgHK {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
YHk tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Above SR M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(YkAL st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YIx s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Above.
- exact SR.
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QabY.

Module QdlJ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import Qr4.
Import QwX QanN QkX.
Import Qki Qaq QcpU Qzl.
Lemma YiR7 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) -> forall base bytes cell,Ynz base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Y7U entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id & G & H & Lay).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(YcM _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(YbE pre post _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
intros base bytes cell(HT & KS & NS & OS) (Lo & Hi).
unfold YS in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt nodes);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
apply(YfgP entry z tab idx size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Ix Bound Layout Call cell).
- destruct KS as[K|K];[left;lia|right];pose proof(N.mul_le_mono_r _ _ stride Ix);rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(YaPR tab nodes order cap idx cell(proj1 Layout)Ix);unfold Yu4;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs order pos cap OR Pos)in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
Theorem YiR2 {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s -> Ya s(strlit "t")tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab -> Ydj s tab(n2w 0)idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
YdP s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> forall base bytes cell,Ynz base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab keys nodes order pos size stride cap)by
(change(YdP z tab keys nodes order pos size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
intros base bytes cell Apart Within;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(YiR7 st0 fin tab idx size stride keys nodes order pos cap value ret(YP _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R base bytes cell Apart Within).
Qed.
End QdlJ.

Module QdlK.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QamT Qzl Qaq.
Theorem YkAQ {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord(n2w 0)size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next(fun _=>False)(i::rest) ->YsZ(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(YrW,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab ks ns ord cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Run.
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Inside _]TailFree];subst.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(PoolEn:YuG entry tab ns next(fun _=>False)(i::rest))by(exact(YadQ s entry _ _ _ _ _ eq_refl eq_refl Pool)).
destruct(YgPP entry z r next i rest value val Low Align Layout Head PoolEn Bal Max M eq_refl eq_refl Call)
as(Id & G & Lay & H & New & B & Tag & Cell & Back & Parent).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
destruct(YcM _ _ _ _ _ _ Tail)as(post & Put & End).
destruct(YbE pre post _(Var Local(strlit "nl"))_ _(Ybc pre _ _(n2w 56)Tp) (YaS _ _ _)Put)as(_ & _ & Else).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
intros base bytes cell(HT & KS & NS & OS) (Lo & Hi).
unfold YS in HT,KS,NS,OS;pose proof Layout as((HR & NR & OR) & KL & KR & Pos & Width & _).
assert(Header:forall off,off<88 ->cell<>(tab+n2w off)%w).
{ intros off Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ns);lia);lia. }
change(memory post cell=memory s cell);rewrite Else by(apply Header;lia).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Inside;change(0<0<w2n next)in Inside;lia).
apply(YdQE entry z tab i next size stride ks ns ord(n2w 0)cap value _ M eq_refl eq_refl Head Nz ltac:(lia)ltac:(change(0<cap);lia)Layout Call cell).
- destruct KS as[K|K];[left;lia|right];assert(Bd:w2n i*stride<=cap*stride)by(apply N.mul_le_mono_r;lia).
rewrite N.mul_add_distr_r,N.mul_1_l in K;lia.
- apply(YaPR tab ns ord cap i cell(proj1 Layout)ltac:(lia));unfold Yu4;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite(YMs ord(n2w 0)cap OR(N.le_0_l _))in Eq;change(w2n(n2w 0:word 64))with 0 in Eq;lia.
- apply Header;lia.
- apply Header;lia.
Qed.
End QdlK.

Module QdlL.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QdlK Qaq.
Theorem YkAN {F}(s t:state 64 F)r next i rest value ret:
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
sourceBase<=w2n tab ->aligned 3 ns ->YdP s tab ks ns ord(n2w 0)size stride cap ->
Ydj s tab i next cap stride ->YuG s tab ns next(fun _=>False)(i::rest) ->YsZ(n2w 0)next(i::rest) ->
w2n next<=cap ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd5 s tab ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab ks ns ord cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab ks ns ord size stride cap Low Align Layout Head Pool Bal Max M T V Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(Yavo entry z tab val eq_refl Empty Call)as ->.
pose proof(YzV entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ym6=Some(ValWord(n2w 1)))by(cbn[Ym6 eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change(evaluate(Seq(If Ym6 YrW panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrW,st0))as[[res|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaA8 st0 finish R))].
assert(Head0:Ydj st0 tab i next cap stride)by(unfold Ydj,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdP st0 tab ks ns ord(n2w 0)size stride cap)by(change(YdP z tab ks ns ord(n2w 0)size stride cap);unfold YdP,Yaj,Yj;rewrite Dom,Mem;exact Layout).
assert(Pool0:YuG st0 tab ns next(fun _=>False)(i::rest))by(exact(YadQ s st0 _ _ _ _ _ Mem Dom Pool)).
intros base bytes cell Away In;change(memory fin cell=memory s cell);rewrite <-Mem.
exact(YkAQ st0 fin r next i rest value ret Low Align Layout0 Head0 Pool0 Bal Max(YP _ entry _ _ Call M)T0 V0 R base bytes cell Away In).
Qed.
End QdlL.

Module QOY.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QdlJ QdlL Qaq.
Theorem YbF6 {F}(s t:state 64 F)hp r value ret:
Ybb s hp r ->Yd5 s(Yv r) ->mapped s ->Ya s(strlit "t")(Yv r) ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,let a:=table_arrays_at r in Ynz base bytes(Yv r)(array_keys a)(array_nodes a)(array_order a)(YcT a)(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape)Empty M T V Run.
assert(Zero:pos=n2w 0).
{ destruct Shape as[(Z & _)|(_ & root & tag & Index & _)];[exact Z|].
destruct Index as(_ & _ & _ & _ & _ & _ & (_ & Root) & (_ & Top & _) & _);unfold Yd5 in Empty;rewrite Empty in Root;injection Root as Eq;pose proof(Bound _ Top)as B;rewrite <-Eq in B;change(0<0<w2n next)in B;lia. }
subst pos.
intros base bytes cell a Apart Within;destruct slots as[|i rest].
- assert(E:next=n2w 1)by(unfold YsZ in Bal;change(w2n next=1)in Bal;rewrite <-(n2w_w2n next),Bal;reflexivity);subst next.
exact(YiR2 s t(Yv r)(n2w 1)(Yas r)(table_stride r)(array_keys a)(array_nodes a)(array_order a)(n2w 0)(YcT a)value ret M T V Empty Head(proj2 Nx)ltac:(change(0<YcT a);unfold a;lia)Lay Run base bytes cell Apart Within).
- assert(Pool':YuG s(Yv r)(array_nodes(table_arrays_at r))next(fun _=>False)(i::rest)).
{ destruct Pool as(H & U & A & Links);split;[exact H|split;[exact U|split;[|exact Links]]].
eapply Forall_impl;[|exact A];intros j[B _];split;[exact B|tauto]. }
exact(YkAN s t r next i rest value ret Base An Lay Head Pool' Bal(proj2 Nx)M T V Empty Run base bytes cell Apart Within).
Qed.
End QOY.

Module QR4.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qjo QaG Qbf Qk2 Qe0 QaL.
Theorem YkXG {F}(s t:state 64 F)hp owns prefix r suffix:
let members:=prefix++r::suffix in
YcS s hp owns members ->List.NoDup(map Yv members) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,Ynz b n(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r) ->YA b n a ->memory t a=memory s a) ->
YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r) ->
YcS t hp owns members /\
forall b n a,owns b n ->YA b n a ->memory t a=memory s a.
Proof.
intros members(Items & Pairs)Unique Dom Byte Writes New.
assert(R:List.In r members)by(unfold members;apply in_or_app;right;left;reflexivity).
split.
- split;[|exact Pairs];intros q Q;destruct(Items q Q)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
destruct(classical_dec(q=r))as[->|Other];[exact New|].
assert(InRest:List.In q(prefix++suffix)).
{ unfold members in Q;apply in_app_or in Q as[Left|[Eq|Right]];apply in_or_app;auto;congruence. }
assert(Diff:Yv r<>Yv q).
{ intro Eq;unfold members in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yv prefix)(map Yv suffix)(Yv r)Unique);rewrite <-map_app,Eq;apply in_map;exact InRest. }
apply(Ylh s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply(Writes b n a);[exact(proj1(YeZ _ _)(Pairs r q R Q Diff)b n Seg)|exact Cell].
- intros b n a O Cell;apply(Writes b n a);[exact(proj1(YeZ _ _)(proj2(Items r R))b n O)|exact Cell].
Qed.
End QR4.

Module QcVm.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import alignment.
Import Parameters.
Import QFL QalN QabX QAu Qar Qa4.
Import QcDA Qaq.
Theorem Yk4r {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
change(YMv s ns live tag stored(n2w(size*8)))in Parts;change(YRa s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(Yawj s t Yka ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 ns T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:YqJ u r pos frontier live tag(i::rest)root).
{ apply(YIx s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(YlN u ns)root d p n)by(change(insertion_parent live tag(YlN(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(YgPW u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End QcVm.

Module QcVn.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import Q0N.
Import Qdk QabX QFL Qal6 QAu Qar Qa4.
Import QcVm Qjo Qaq.
Theorem YkAM {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,Ynz base bytes tab(array_keys a)nodes order cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YqJ pre r pos frontier live tag(i::rest)root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj2(Yc0v pre fin r pos frontier live tag(i::rest)root leaf value ret Ru Live ltac:(rewrite <-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Writes.
intros base bytes cell(HT & KS & NS & OS)Own.
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros(b & len & Seg & At);unfold YA in At,Own;unfold YS in HT,KS,NS,OS.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold tab,nodes,order,cap,a in *;lia.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:YqJ pre r pos frontier live tag(i::rest)root)by(exact(YIx s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(Yk4r pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End QcVn.

Module Qafc.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import Qdk QFL QabX QAu Qar Qa4.
Import QcVn Qaq.
Theorem YkjJ {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YqJ s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & (Index & _) & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(YkAM st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YIx s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qafc.

Module QaeI.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QQo Qgr QaA Qa9 QcD.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QYM QYB QJ1 Q1h QsR Qahm QHy QVm.
Import QQ7 Qbv4 QbtF QabX.
Import Qaq QbCt QbCu.
Definition Ybyd {F}(s:state 64 F)r pos next live tag slots root:=
let a:=table_arrays_at r in let tab:=Yv r in let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in
let size:=Yas r in let stride:=table_stride r in let cap:=YcT a in
YdP s tab ks ns ord pos size stride cap /\Ydj s tab(Yri slots)next cap stride /\
YuG s tab ns next live slots /\YsZ pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
YyW s tab ns ord root size pos cap live tag(fun i=>QkU.slot_address ks i stride).
Theorem YkVF {F}(s t:state 64 F)r pos frontier live tag i rest root n p d value ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Ybyd s r pos frontier live tag(i::rest)root ->
live n ->insertion_parent live tag(YlN s ns)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yka,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni Low Al Pos Row Sub Path Cut M T D V N P Run.
destruct Row as(Lay & Head & Pool & Bal & Nx & Bound & Routed).
pose proof Pool as(_ & _ & All & _);inversion All as[|? ? [Ix _]Others];subst.
change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;lia).
assert(BI:w2n ni<=cap)by(destruct rest as[|j tail];[exact(proj2 Nx)|inversion Others as[|? ? [J _]_];subst;unfold ni,YPQ;lia]).
assert(BN:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(BP:w2n p<=cap)by(destruct Path as[(-> & _)|(Alive & _)];[apply N.le_0_l|pose proof(Bound _ Alive);lia]).
change Yka with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yo7)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YdQD entry z r pos frontier i rest live value id Low Al Lay Head(YadQ s entry _ _ _ _ _ eq_refl eq_refl Pool)(proj2 Nx)Room M eq_refl eq_refl Call)as(-> & G & Lz & Hz & Pz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in * end.
assert(PoolPre:YuG pre tab ns frontier(fun j=>live j \/j=i)rest)by(exact(YadQ z pre _ _ _ _ _ eq_refl eq_refl Pz)).
assert(Mp:mapped pre)by(exact(YP _ entry _ _ Call M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(Dp:Ya pre(strlit "d")d)by(apply Yav;[discriminate|exact D]).
assert(Ip:Ya pre(strlit "nl")i)by(apply YaS).
assert(Np:Ya pre(strlit "n")n)by(apply Yav;[discriminate|exact N]).
assert(Pp:Ya pre(strlit "p")p)by(apply Yav;[discriminate|exact P]).
assert(Fit:w2n(YP2 frontier rest)<=cap+1).
{ destruct rest;cbn[YP2];[rewrite Yq;[lia|pose proof Lay as((_ & _ & OR) & _);change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(w2n ord+(cap+1)*8<=2952790016)in OR;lia]|lia]. }
assert(IL:w2n i<=cap)by lia.
intros base bytes cell Apart Own;transitivity(memory pre cell).
- exact(YgbZ pre fin r(pos+n2w 1)%w frontier live i rest n p d ret Low Al Lz Hz PoolPre(proj2 Nx)Fit Sub BI IL BN BP Mp Tp Dp Ip Np Pp Tail base bytes cell Apart Own).
- change(memory z cell=memory entry cell).
assert(Nz:i<>n2w 0)by(intro E;rewrite E in Ix;change(0<0<w2n frontier)in Ix;lia).
exact(YgPS entry z tab i frontier size(table_stride r)(array_keys a)ns ord pos cap value _ M eq_refl eq_refl Head Nz IL Room Lay Call base bytes cell Apart Own).
Qed.
End QaeI.

Module QcVo.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE Qac QDq QMh QX4 Q2H.
Import QahP Qaas QHy Q8k QkU Q0N.
Import alignment.
Import Parameters.
Import QFL QalN QabX QAu Qar Qa4.
Import QcDA Qaq.
Import QQ7 QaeI.
Lemma YdTN {F}(s t:state 64 F)r pos next live tag slots root:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
Ybyd s r pos next live tag slots root ->Ybyd t r pos next live tag slots root.
Proof.
intros M D B(Layout & Head & Pool & Balance & Nx & Bound & Tree).
pose proof(YadQ s t _ _ _ _ _ M D Pool)as Freed.
destruct s,t;cbn[panSem.memory panSem.memaddrs panSem.be]in M,D,B;subst.
split;[exact Layout|split;[exact Head|split;[exact Freed|split;[exact Balance|split;[exact Nx|split;[exact Bound|exact Tree]]]]]].
Qed.
Theorem YkVG {F}(s t:state 64 F)r pos frontier live tag i rest root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yv r in let size:=Yas r in let ord:=array_order a in
let cap:=YcT a in let ni:=YPQ frontier rest in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Ybyd s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->
lookup_path(YwD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YG9 Yka,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab(array_keys a)ns ord cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos Row M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & Index & Parts & Prefix).
change(YMv s ns live tag stored(n2w(size*8)))in Parts;change(YRa s ns live tag stored(n2w(size*8)))in Prefix;rewrite <-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo & NR & OR) & _ & _ & _ & [ND NV] & _ & [RD RV] & (Tree & Top & _) & _).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(Yawj s t Yka ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydn s tab 40 ns T ND NV)(Ydn s tab 56 root T RD RV)Run)as(u & fin & (n & p & I & L & P & Par & Strict & Located) & Fr & Loc & Tail & Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ru:Ybyd u r pos frontier live tag(i::rest)root).
{ apply(YdTN s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Ju:insertion_parent live tag(YlN u ns)root d p n)by(change(insertion_parent live tag(YlN(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
intros base bytes cell Apart Own.
rewrite <-(f_equal(@memory 64 F)Final:memory fin=memory t).
transitivity(memory u cell);[exact(YkVF u fin r pos frontier live tag i rest root n p d value ret Low Al Pos Ru L Ju Strict Mu Tu Du Vu I P Tail base bytes cell Apart Own)|].
now rewrite(f_equal(@memory 64 F)Fr:memory u=memory s).
Qed.
End QcVo.

Module QdlM.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import Q0N.
Import Qdk QabX QFL Qal6 QAu Qar Qa4.
Import QcVm Qjo Qaq.
Import QaeI QcVo Q8E Qzl.
Theorem YkVE {F}(s t:state 64 F)r pos frontier live tag i rest root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Ybyd s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->YkQ size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s YpW=Some(ValWord(stored leaf)) ->lookup_path(YwD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Ysg,s)=(Some(panSem.Return ret),t) ->forall base bytes cell,Ynz base bytes tab(array_keys a)nodes order cap(table_stride r) ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YaEH s t(stored leaf)key size ret M Key A Len Width Run)as[(f & w & fin & Ne & Up & Frame)|(f & g & d & fin & side & Small & Side & Opp & Earlier & New & Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Ybyd pre r pos frontier live tag(i::rest)root)by(exact(YdTN s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct Ru as(Lay & Head & Pool & Bal & Nx & Bound & Tree).
pose proof Lay as(Ranges & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(Ya09 _ _ _ _ _ _(Ydn pre tab 40 nodes Tu(proj1 Ns)(proj2 Ns))Iu Vu Up)as(Dom & Writes).
intros base bytes cell(_ & _ & NS & _) (Lo & Hi).
rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin);apply Writes.
intros Eq;apply(YaPR tab nodes order cap leaf cell Ranges ltac:(change(0<w2n frontier<=cap)in Nx;pose proof(Bound _ Live);lia)ltac:(unfold Yu4,YS in *;lia)).
exists 8;split;[cbn;auto|exact Eq].
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Ybyd pre r pos frontier live tag(i::rest)root)by(exact(YdTN s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros base bytes cell Apart Own;rewrite(f_equal(@memory 64 F)Frame:memory t=memory fin).
exact(YkVG pre fin r pos frontier live tag i rest root d value key side leaf ret Low Al Pos Ru M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New base bytes cell Apart Own).
Qed.
End QdlM.

Module Qaft.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Import Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qdl Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qex.

Import QZa Qvx Q1D.
Import QHa Q1g.
Import Qja QgP QiL.
Import Q27 QIC Q2V.
Import Q4p.
Import QwH Q4q.
Import Q54 Q2i Q6L QwX Qr4 Qc9.
Import Q8Y Q5B QJ1 Q1h QlD QYM QYB.
Import alignment.
Import Parameters.
Import Q4T.

Import Qabc Q3Z Qk3 Q66 QvE QDq QMh QX4 Q2H.
Import QHy QkU Qaec QGK QKv Qac Qad1.
Import QabT QOt QmM QsO Qd0 Q2w.
Import Q0N.
Import Qdk QFL QabX QAu Qar Qa4.
Import QcVn Qaq.
Import QaeI QcVo QdlM.
Theorem YeT0 {F}(s t:state 64 F)r pos frontier live tag i rest root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yv r in let size:=Yas r in let order:=array_order a in
let cap:=YcT a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Ybyd s r pos frontier live tag(i::rest)root ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
YkQ size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,Ynz base bytes tab keys nodes order cap stride ->YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row M T V K Width Run.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Before & Index & Parts & Prefix).
pose proof Index as(R & _ & Len & _ & Ns & _ & Root & (Tree & Top & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & Str & Ks & _).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & Read & R1 & ->).
change(eval s(YeB 0)=Some len)in Read;rewrite(Ydn _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str & last2 & ReadS & R2 & ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeB 8)=Some str)in ReadS.
rewrite(Ydn _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as <-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YanT entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf & -> & Valid & Path).
destruct(Yakb entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other & Eq & _ & Terminal);injection Eq as <-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzV entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr & last & KR & End & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in * end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yaj lookup_end tab 32 keys)by(change(Yaj(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeB 32)=Some keyptr)in KR;rewrite(Ydn _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as <-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in * end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ym6 YrW panLang.Skip)Ysg,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ym6=Some(ValWord(n2w 0))).
{ cbn[Ym6 eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 YpW=Some(ValWord(stored leaf))).
{ unfold YpW,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros base bytes cell Apart Own;change(memory last cell=memory s cell);rewrite <-(f_equal(@memory 64 F)F0:memory st0=memory s).
refine(YkVE st0 last r pos frontier live tag i rest root value key leaf ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base bytes cell Apart Own).
- exact Low.
- exact Al.
- exact Pos.
- apply(YdTN s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact(YP _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YwD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qaft.

Module QxQ.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli.
Import QabY QOY Qaq QfJ QVn.
Import QYV Qbf QR4.
Import Qafc.
Import Qaft QaeI.
Theorem YJ9 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let cap:=YcT a in
Ybb s hp r ->Yo s hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap Ready Heap Limit M T K V Run cell High.
assert(Apart:Ynz cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)).
{ apply(proj1(YeZ(fun b n=>b=cell /\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w[-> ->]Seg;right;destruct Ready as(Base & Width & Wide & Contents);pose proof(Ycu s hp _ _ _ _ Contents Base Wide c w Seg)as(_ & _ & End);lia. }
assert(Own:YA cell 8 cell)by(unfold YA;lia).
pose proof Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & pos & frontier & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & Routed)].
- exact(YbF6 s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- change(0<w2n frontier<=cap)in Nx;destruct slots as[|i rest].
+ assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YbMB s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier(Word value)key ret _(proj1 Nx)ltac:(lia)ltac:(lia)_ Heap _ Limit M T V K Width Run cell High).
* split;[exact(conj Lay Head)|exists root,live,tag;auto].
* change(1<=array_half a)in Min;unfold cap,YcT;lia.
* change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+ refine(YeT0 s t r pos frontier live tag i rest root(Word value)key ret Low An Pos _ M T V K Width Run cell 8 cell Apart Own).
exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound Routed)))))).
Qed.
End QxQ.

Module QbNp.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli Qbf.
Import QabY QOY Qaq QfJ QVn.
Theorem YkjG {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let cap:=YcT a in
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->
w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->
Ynz base bytes tab(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r) ->
YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready & Shape)Heap Limit Older M T K V Run base bytes cell Base Len Top Apart Own.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
- exact(YbF6 s t hp r _ ret Ready Empty M T V Run base bytes cell Apart Own).
- destruct Ready as(Low & Width & Wide & Min & Ak & An & Ao & End & Rep).
destruct slots as[|i rest].
+ destruct(YbJm s r pos frontier live tag root Row)as(Fresh & rt & l & g & (Routed & Journal) & Bound).
destruct Row as(Lay & Head & Pool & Bal & Nx & _);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold YsZ in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR & NR & OR) & KL & KN & _);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YatJ s t tab(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap frontier hp key value ret base bytes M Heap _ Limit _ T K V _ Base Len Top Apart Run cell Own).
* change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
* change(1<=array_half a)in Min;unfold cap,YcT;lia.
* right;split;[exact Width|split;[split;[exact Fresh|exists rt,l,g;auto]|lia || (repeat split;lia)]].
+ exact(YgHK s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row(or_intror Older)ltac:(pose proof(w2n_lt tab);lia)M T V K Width Run base bytes cell Apart Own).
Qed.
End QbNp.

Module QbCv.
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
Import QT QU QN Qat Qay QaH QuL Qme Qfi QQ Qb6 QmE Qgn QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgV QZ Qae QaF QaJ QaX Qav Qak QaC QN QT QfZ QmG Qa7 Qbd QaY Qap Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.
Import Qid.
Import QlN QsR.
Import Qea Qd0.
Import QaI QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl QcD QmM Qac.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Parameters.
Import Qf4 QeQ Qr4 QNv.
Import QgP QPp Qvx.
Import Qe0 QP0 Qra QPK Qa4.
Import alignment.
Import Qar QQz QaG QkQ Qe0 QHy QQo Qgr QaA Qa9.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb Qjo QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QcD QeQ.
Import QT1 QTT Qcd QnD.
Import QBo Qfu.
Import Qoi QUQ QTH QUH Qfp QbT Qli Qbf.
Theorem YeT1 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order).
Proof.
intros a tab size(Ready & Shape)Heap Al Lim Older M T K V Run.
destruct Shape as[Empty|(pos & frontier & live & tag & slots & root & Pos & Row)].
{ left;exact(proj2(YaGV s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcT a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> & Full)|Spare].
- assert(Q:Yoi tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qar.table_stride r)key size).
{ pose proof(proj1 Row)as Lay;pose proof Lay as((_ & NR & _) & KL & _).
destruct Ready as(_ & _ & _ & _ & _ & _ & _ & End & _).
change(w2n tab+88<=w2n(array_keys a))in KL;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR.
pose proof(proj1(proj1 Lay))as Lo;change(w2n tab+88<=w2n(array_nodes a))in Lo.
change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
split;[apply YbMT;lia|split;[lia|apply(YbMS s tab(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)cap key Lay);[apply YbMT;lia|lia]]]. }
exact(YewE s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Y9K frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YsZ in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcT in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
assert(Fit:w2n key+size<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(Ycwz s t r pos frontier live tag slots root value key ret Base An Pos Row Room(or_intror Older)Fit M T V K Width Run)as[Old|(p & d & New)].
+ split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+ pose proof Lay as((_ & _ & Limit) & _ & _ & Bound & _);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(YaaD t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End QbCv.

Module QaBw.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import QHy Qh6 Qe0 Qa4 Qra.
Import QaA2 Qaja QFL QaG QnD Qcd QAu Qar Qk2 QVm Q80.
Theorem YeFK {F}(s t:state 64 F)r pos next live tag slots root:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in let stride:=table_stride r in let lanes:=table_lanes r in
let ks:=array_keys a in let ns:=array_nodes a in let ord:=array_order a in let cap:=YcT a in
aligned 3 ks ->YkQ size ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,YV r b len ->YA b len cell ->memory t cell=memory s cell) ->
YqJ s r pos next live tag slots root ->YqJ t r pos next live tag slots root.
Proof.
intros a tab size stride lanes ks ns ord cap Al Width Dom Endian Same(Layout & Head & Pool & Balance & Nx & Bound & (Idx & Parents & Entries) & Part & Prefix).
change(YdP s tab ks ns ord pos size stride cap)in Layout;change(0<w2n next<=cap)in Nx.
assert(Step:stride=8*lanes)by reflexivity.
change(forall b n cell,Ytq tab ks ns ord cap stride b n ->YA b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor & NR & OR) & KF & KN & Pc & Small & Len & Str & Ks & Ns & Count & Ord).
assert(Slot:forall off v,off<=80 ->Yaj s tab off v ->Yaj t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YA;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(YbJ ns i(n2w off))=memory s(YbJ ns i(n2w off))).
{ intros i off Valid O;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YA;rewrite(YqO ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(YbJ ns i(n2w off))=memory s(YbJ ns i(n2w off)))by(intros;eapply AnyNode;auto).
assert(Routed:YyW t tab ns ord root size pos cap live tag(fun i=>QkU.slot_address ks i stride)).
{ pose proof Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
split.
+ split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y0j s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i & Read & Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YA;rewrite(YMs ord j cap OR ltac:(lia));lia.
+ set(bits:=n2w(size*8):word 64)in *.
assert(Tree0:Yqv s ns bits live tag)by(unfold bits;rewrite <-word_mul_n2w;exact(proj1 Tree)).
apply(YccZ s t ns ns bits live tag Tree0(fun i=>QkU.slot_address ks i stride)(fun i=>QkU.slot_address ks i stride));[| |exact Part|exact Prefix].
* intros i side Alive _;unfold YjY;destruct side;rewrite Node by(assumption||lia);reflexivity.
* intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(YbOW ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_ & Cells).
assert(A:QkU.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold QkU.slot_address,byte_offset;rewrite <-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold Yc6,Yg7,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
split.
- change(YdP t tab ks ns ord pos size stride cap);pose proof(proj1 Layout)as Range;unfold YdP;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+ intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+ split.
* destruct Pool as(H & U & All & Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(YakF s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
* split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
split;[|exact(proj2 Routed)];split;[exact(proj1 Routed)|split].
-- pose proof Idx as(_ & _ & _ & _ & _ & _ & _ & (Tree & Top & _) & _).
exact(YcyE s(memory t)ns ns root(n2w size*n2w 8)%w live tag Parents Tree Top Node).
-- intros j J;destruct(Entries j J)as(i & E & I & Tag & Back);exists i;split.
++ change(memory t(Ye8 ord j)=Word i);rewrite(Same ord((cap+1)*8));[exact E|right;right;right;auto|].
unfold YA;rewrite(YMs ord j cap OR ltac:(lia));lia.
++ split;[exact I|split;[exact Tag|change(Yfz(memory t)ns i 16=j);unfold Yfz;rewrite Node by(exact I||lia);exact Back]].
Qed.
End QaBw.

Module QeE.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QaI QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL QY.
Import QHy Qh6 Qe0 Qa4 Qra.
Import QaA2 Qaja QFL QaG QnD Qcd QAu Qar Qk2 QVm Q80.
Import QaL QaBw QzM Qjo Qbf.
Lemma Yed {F}(s t:state 64 F)hp r:
YaM s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len cell,YV r b len ->YA b len cell ->memory t cell=memory s cell) ->
YaM t hp r.
Proof.
intros((Base & Width & Wide & Rep) & Shape)Dom Byte Same;pose proof Rep as(Min & Al & An & Ao & End & pos & next & live & slots & Layout & _).
split.
- split;[exact Base|split;[exact Width|split;[exact Wide|exact(Ylh s t hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte Same)]]].
- destruct Shape as[Empty|(p & q & vl & tag & free & root & Pos & Linked)].
+ left;unfold Yd5,Yj in *.
rewrite(Same(Yv r)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Layout as((Floor & NR & OR) & _);unfold YA;rewrite Yq by(pose proof(w2n_lt(array_nodes(table_arrays_at r)));lia);lia.
+ right;exists p,q,vl,tag,free,root;split;[exact Pos|exact(YeFK s t r p q vl tag free root Al Width Dom Byte Same Linked)].
Qed.
Lemma YbR0 {F}(s t:state 64 F)hp changed other:
YaM s hp other ->Yat(YV other)changed ->
memaddrs t=memaddrs s ->be t=be s ->Yva(YCM changed)(memory s)(memory t) ->
YaM t hp other.
Proof.
intros Row Sep D B W;apply(Yed s t hp other Row D B).
intros b len addr Seg Cell;apply W;apply(YazG changed b len addr);[intros c k e n[-> ->]S;exact(Sep b len e n Seg S)|exact Cell].
Qed.
End QeE.
