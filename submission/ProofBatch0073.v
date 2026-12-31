From Candidate Require Import ProofBatch0072 ProofBatch0026 ProofBatch0023 ProofBatch0007 ProofBatch0057 ProofBatch0045 ProofBatch0012 ProofBatch0000 ProofBatch0064 ProofBatch0066 ProofBatch0059 ProofBatch0021 ProofBatch0025 ProofBatch0002 ProofBatch0022 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0024 ProofBatch0008 ProofBatch0010 ProofBatch0058 ProofBatch0034 ProofBatch0005 ProofBatch0032 ProofBatch0063 ProofBatch0042 ProofBatch0049 ProofBatch0029 ProofBatch0001 ProofBatch0052 ProofBatch0039 ProofBatch0046 ProofBatch0038 ProofBatch0041 ProofBatch0068 ProofBatch0040 ProofBatch0009 ProofBatch0020 ProofBatch0053 ProofBatch0030 ProofBatch0043 ProofBatch0069 ProofBatch0051 ProofBatch0070 ProofBatch0061 ProofBatch0044 ProofBatch0050 ProofBatch0027 ProofBatch0031 ProofBatch0033 ProofBatch0065 ProofBatch0062 ProofBatch0071 ProofBatch0019 ProofBatch0067 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require ZArith FunctionalExtensionality PropExtensionality.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
Module QQa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QJy QrX Qao Qp8 QJ QN QT Qko SiteTracker Qcs Qr0 Qys QbA Qaq.
Open Scope N_scope.
Import Qayd QEW.
  Definition YeR7(ev a:word 64) := (w2n a<w2n ev \/w2n ev+280<=w2n a) \/ (exists off, ((off=168 \/off=176) \/off=8 \/off=16 \/off=232) /\ a=(ev+n2w off)%w).
Theorem YeR8 {F}
(caller u:state 64 F)f args body ls rt e value offset dst v ev a:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->reached body(set_locals ls(dec_clock caller))(Store e value)u ->YH ev ->YeR7 ev a ->Yj6 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words a dst(flatten v).
Proof.
intros C Family Entry Active Reach Fr[Away|(i&Off& ->)]Offset Address Value.
- exact(YeQl caller u f args body ls rt e value offset dst v ev a C Family Entry Active Reach Fr Away Offset Address Value).
- exact(YeQr caller u f args body ls rt e value offset dst v ev i C Family Entry Active Reach Fr Off Offset Address Value).
Qed.
Theorem YeR9 {F}
summary(caller:state 64 F)f args body ls rt ev a:code caller=Yi ->YpT f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Yj6 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YN site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->Ypf a s pc ls0) ->Ypf a caller body ls.
Proof.
intros Code Name Entry Active Record Above Outside en Raw Bytes Called r t Run Flow.
refine(YeQf summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeQj caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yj6 e)as[offset|]eqn:Place.
*exact(YeR8 caller s f args body ls rt e e0 offset dst v ev a Code Name Entry Active(YkG _ _ _ _ _ _ _ At)Record Outside Place Address Value).
*apply YZ3.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import Qys QFT QAy Qaye QqD QdK QfO Qd5 Qao QbA Qcs QpC SiteEm QJ QN QT.
Import QKG.
Local Example buffer_read_quiet:YeY(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YeRA {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->YzJ f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->Ypf a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits.
destruct Outside as[Beyond|(off&Handle& ->)].
{ exact(YeR6 s f args body ls rt ev a rs Code Standard Entry Active Record Above Beyond Need Fits). }
set(a:= (ev+n2w off)%w)in*.
unfold YzJ in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeQv s t f args body ls rt r Code Heap Entry Run a).
- apply(YGI s f args body ls rt a Code Entry).
exact(YeR5 s f args body ls rt scratchStart rs(Yso _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yso in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YGI s _ args body ls rt a Code Entry).
exact(YdiV s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YGI s _ args body ls rt a Code Entry).
exact(YdiW s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdiY s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+intros r t Run Flow.
refine(YeQw s t args body ls rt r ev Code Active Entry Run Flow a _ _).
all:intro Eq;apply(f_equal w2n)in Eq;unfold a in Eq;rewrite !YwQ in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QQa.
Module QLd.
Import Base Classical.
Import list.
Import panLang.
Import panSem.
Import Qko Qcf Qey SiteTracker QJ Qaq Qaf QN QpC SiteEm.
Definition YeRB(summary:funname->bool)(root:prog 64)(helpers:list funname) (target:funname)(accept:list(exp 64)->bool):bool:=let bodies:=root::map Qcf.bodyof helpers in forallb(fun b=>forallb(fun f=>summary f||memb f helpers)(callees b))bodies&&forallb(fun b=>forallb accept(allcalls target b))bodies.
Local Lemma YeRC {F}
summary root(start:state 64 F)helpers b entry p s:code start=Yi -> (forall bd f,In bd(root::map Qcf.bodyof helpers) ->In f(callees bd) ->summary f=false ->In f helpers) ->act summary root start b entry p s ->In b(root::map Qcf.bodyof helpers) /\ lreach b entry p s.
Proof.
intros Code Closed.
induction 1 as[q u Local|b0 en site x f args bd ls rt q u At IH Here Ordinary Enter Path].
- exact(conj(or_introl eq_refl)Local).
- destruct IH as(InBody&Local).
pose proof(YJ _ _ Code _ _(YkG summary _ _ _ _ _ _ At))as SiteCode.
pose proof(entry_body x f args bd ls rt SiteCode Enter)as ->.
split;[right;apply in_map|exact Path].
apply(Closed b0 f InBody);[|exact Ordinary].
exact(YKG _ _ _ _(lreach_sub _ _ _ _ Local)Here).
Qed.
Theorem YeRD {F}
summary root(start:state 64 F)helpers target accept b entry p s args:code start=Yi ->YeRB summary root helpers target accept=true ->act summary root start b entry p s ->YN p target args ->accept args=true.
Proof.
intros Code Check Active Here.
unfold YeRB in Check.
apply andb_true_iff in Check as(Edges&Sites).
assert(Closed:forall bd f,In bd(root::map Qcf.bodyof helpers) ->In f(callees bd) ->summary f=false ->In f helpers).
{ intros bd f Member Occurs Ordinary.
pose proof(proj1(forallb_forall _ _)Edges bd Member)as Body.
pose proof(proj1(forallb_forall _ _)Body f Occurs)as Allowed.
change(((summary f)||memb f helpers)=true)in Allowed.
rewrite Ordinary in Allowed;apply(Yso _ _ Allowed). }
destruct(YeRC summary root start helpers b entry p s Code Closed Active)as(Checked&Local).
exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Sites b Checked)args(Yf2 _ _ _ _ _ _ Local Here)).
Qed.
Definition YTS(summary:funname->bool)(root:prog 64)(helpers:list funname) (allowed:funname->bool):bool:=let bodies:=root::map Qcf.bodyof helpers in forallb(fun b=>forallb(fun f=>if summary f then allowed f else memb f helpers)(callees b))bodies.
Theorem YU4 {F}
summary root(start:state 64 F)helpers allowed b entry p s f args:code start=Yi ->YTS summary root helpers allowed=true ->act summary root start b entry p s ->YN p f args ->summary f=true ->allowed f=true.
Proof.
intros Code Check Active Here Summarized.
unfold YTS in Check.
assert(Closed:forall bd g,In bd(root::map Qcf.bodyof helpers) ->In g(callees bd) ->summary g=false ->In g helpers).
{ intros bd g Member Occurs Ordinary.
pose proof(proj1(forallb_forall _ _)Check bd Member)as Body.
pose proof(proj1(forallb_forall _ _)Body g Occurs)as Allowed.
change((if summary g then allowed g else memb g helpers)=true)in Allowed.
rewrite Ordinary in Allowed;apply(Yso _ _ Allowed). }
destruct(YeRC summary root start helpers b entry p s Code Closed Active)as(Checked&Local).
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Check b Checked)f(YKG _ _ _ _(lreach_sub _ _ _ _ Local)Here))as Allowed.
change((if summary f then allowed f else memb f helpers)=true)in Allowed.
rewrite Summarized in Allowed;exact Allowed.
Qed.
End QLd.
Module Qayf.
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
Import SiteEm QiP Qd2 PlacedSites HandlerFam3 Quw CoreSites2 Qp8 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko Qag Qvk QxX SiteTracker Qcf QbA Qcs.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YeRE:=Yh guestFn_ripemd160_block.
Definition YeRF:renv:=[(strlit "rmd_x",128)].
Definition rb_env:renv:=[(strlit "hp",40)].
Definition rbC:=map strlit["rmd_f";"rmd_k";"rmd_kp"].
Example rb_checked:itrk[]YeRF[]rb_env[]YeRE=true/\ forallb(fun q=>match q with panLang.Store de _=>match Yj6 de with None=>true|_=>false end|StoreByte _ _=>false|_=>true end)(subs YeRE)=true/\ Yqn YeRE=true/\keeps_key(strlit "rmd_x")(sallow(strlit "rmd_x"))YeRE=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rbC_ok:forallb(fun f=>memb f rbC)(callees YeRE)=true/\ forallb(fun g=>forallb(fun f=>memb f rbC)(callees(bodyof g)))rbC=true/\ forallb(fun g=>forallb nostore(subs(bodyof g)))rbC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeRG {F}(en out:state 64 F)rv(h x addr:word 64):code en=Yi ->Ya en(strlit "hp")h ->FLOOKUP(globals en)(strlit "rmd_x")=Some(ValWord x) ->w2n h+40<=w2n addr ->w2n x+128<=w2n addr ->evaluate(YeRE,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr.
Proof.
intros C Hh Gx Bh Bx E.
pose proof(w2n_lt addr)as Ha;set(H:=w2n addr).
destruct rb_checked as(A&Syn&Chk&Kw).
assert(O:okH H rb_env en).
{ intros y c p[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hh;rewrite Hh in L;injection L as<-;unfold H;lia. }
assert(Oi:iok[]en)by(intros y lo hi[]).
assert(Cl:forallb(entry_ok(strlit "rmd_x")(sallow(strlit "rmd_x")))(functions guestAst)=true)by exact(YHI _ 128(or_intror(or_intror(or_intror(or_introl eq_refl))))).
assert(HG:forall p(y:state 64 F),lreach YeRE en p y ->okG H YeRF y).
{ intros p y Ry g c p0[Eq|[]]L;injection Eq as<- <-.
rewrite(proj2(Yai _ _ Cl YeRE en p y C Kw(Yaa _ _ _ _ Ry)))in L;rewrite Gx in L;injection L as<-;unfold H;lia. }
assert(RK:forall p(y:state 64 F),lreach YeRE en p y ->rok[]y)by(intros p y _ a b wa wb[]).
assert(So:sok[]en)by(intros y sh G;discriminate G).
destruct rbC_ok as(A1&A2&A3).
assert(Split:forall q0(u:state 64 F),reached YeRE en q0 u ->lreach YeRE en q0 u \/exists g,In g rbC/\In q0(subs(bodyof g))).
{ intros q0 u Ru;exact(YdiB YeRE en rbC C(fun f I=>Yso f rbC(proj1(forallb_forall _ _)A1 f I)) (fun g f Ig If=>Yso f rbC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))q0 u Ru). }
assert(Lay:Yft YeRE en addr).
{ split.
- intros de dv0 s dst v Rs D V;destruct(Split _ _ Rs)as[L|(g&Ig&Iq)].
+pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;cbn in K.
destruct(Yj6 de)eqn:Ko;[discriminate K|].
pose proof(Ydi7[]YeRF H YeRE en ltac:(unfold H;change(dimword 64)with 18446744073709551616 in Ha|-*;lia)HG RK[]rb_env[]de dv0 s dst v A O Oi So L Ko D V)as Bd.
apply YZ3;unfold H in Bd;lia.
+exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
- intros de dv0 s dst Rs D;exfalso;destruct(Split _ _ Rs)as[L|(g&Ig&Iq)].
+pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;discriminate K.
+pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS. }
exact(YhE YeRE en addr C Lay(YeRE,en)(reached_root _ _)Chk _ out E).
Qed.
End Qayf.
Module Qayg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import QU QaZ QbB QdO QaY.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeRH f(args:list(exp 64)):prog 64:=Seq(Call(Some(None,None))f args) (Assign Local(strlit "i")(increment(strlit "i")(n2w 64))).
Definition YeRI length_key f args:prog 64:=While(Cmp NotLower(Var Local length_key)(increment(strlit "i")(n2w 64))) (YeRH f args).
  Local Lemma YeRJ j:w2n(n2w(j*64):word 64)+64<=dimword 64.
Proof.
rewrite w2n_n2w.
change((j*64)mod(288230376151711744*64)+64<=18446744073709551616).
rewrite N.Div0.mul_mod_distr_r.
pose proof(N.mod_lt j 288230376151711744 ltac:(discriminate));lia.
Qed.
Local Lemma YeRK {F}(s:state 64 F)length_key len block:Ya s length_key len ->Ya s(strlit "i")(n2w(block*64)) ->dimword 64<=w2n len+64 ->eval s(Cmp asm.NotLower(Var Local length_key)(increment(strlit "i")(n2w 64)))=Some(ValWord(n2w 1)).
Proof.
intros Len Cursor Big.
cbn[eval];rewrite(Ybg _ _ _ _ Cursor),Len,word_add_n2w.
replace(block*64+64)with((block+1)*64)by lia.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n.
pose proof(YeRJ(block+1))as CursorRange.
destruct(N.ltb_spec(w2n len) (w2n(n2w((block+1)*64):word 64)));[lia|reflexivity].
Qed.
Local Lemma YeRL {F}(s t:state 64 F)length_key f args len block:length_key<>strlit "i" ->Ya s length_key len ->Ya s(strlit "i")(n2w(block*64)) ->evaluate(YeRH f args,s)=(None,t) ->Ya t length_key len/\Ya t(strlit "i")(n2w((block+1)*64)).
Proof.
intros Distinct Len Cursor Run.
destruct(Ya2 _ _ _ _ Run)as(mid&Compression&Advance).
pose proof(Yig _ _ _ _ Compression)as Keep.
assert(AtCursor:Ya mid(strlit "i")(n2w(block*64))).
{ unfold Ya in*;rewrite Keep;exact Cursor. }
destruct(YcZ _ _ _ _ Advance)as(index&Add& ->).
rewrite(Ybg mid _ _ _ AtCursor),word_add_n2w in Add.
injection Add as<-.
replace(block*64+64)with((block+1)*64)by lia.
split;[|reflexivity].
unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keep;destruct(decide _);congruence.
Qed.
Theorem YeRM {F}(s t:state 64 F)length_key f args len block:length_key<>strlit "i" ->Ya s length_key len ->Ya s(strlit "i")(n2w(block*64)) ->evaluate(YeRI length_key f args,s)=(None,t) ->w2n len+64<dimword 64.
Proof.
intros Distinct Len Cursor Run.
destruct(N.lt_ge_cases(w2n len+64) (dimword 64))as[Bound|Big];[exact Bound|exfalso].
remember(clock s)as fuel eqn:Rank;revert s Rank block Len Cursor Run.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros entry ->j Nw Iw Exit.
unfold YeRI in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite(YeRK entry length_key len j Nw Iw Big)in Exit;cbn[ValWord]in Exit.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Exit.
destruct(clock entry=?0)eqn:Tick in Exit;[discriminate Exit|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Exit.
destruct(evaluate((YeRH f args),dec_clock entry))as[[flow|]next]eqn:Step in Exit.
- pose proof(YfF(YeRH f args)eq_refl _ _ _ Step)as Bad.
destruct flow;try discriminate Exit;contradiction.
- assert(Smaller:clock next<clock entry).
{ pose proof(evaluate_clock _ _ _ _ Step);cbn[clock dec_clock set_clock]in*;lia. }
destruct(YeRL(dec_clock entry)next length_key f args len j Distinct Nw Iw Step)as(NextLength&NextCursor).
exact(IH(clock next)Smaller next eq_refl(j+1)NextLength NextCursor Exit).
Qed.
End Qayg.
Module QL6.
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
Import RunInvCont QqB.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QeZ QaY QaP Qo7 Qbb QpC CoreSites3 Qa1 QaD Qr0 Qko Qag Qvk.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qayf QaHk Qdc QU QaY QaD Qa1 QaZ QaA QdO QqB QbB Qef Qbb QpZ Qi7 QId Qaa Qag Qvk QeZ Qayg.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition rg k:exp 64:=Var Global(strlit k).
Definition YeRN:=Seq(discard "ripemd160_block"[rg "rmd_h";Op asm.Add[loc "p";loc "i"]])(Assign Local(strlit "i")(increment(strlit "i")(n2w 64))).
Definition YeRO:=While(Cmp asm.NotLower(loc "n")(increment(strlit "i")(n2w 64)))YeRN.
Definition YeRP:=Seq(discard "st_le32"[Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]];panLang.Load One(Op asm.Add[rg "rmd_h";Panop Mul[loc "i";Const(n2w 8)]])]) (Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition YeRQ:=While(Cmp asm.Less(loc "i")(Const(n2w 5)))YeRP.
Definition YeRR src:=discard "ripemd160_block"[rg "rmd_h";src].
Definition YeRS:=Seq(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))]) (Seq(YeRR(rg "rmd_pad"))(Seq(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(YeRR(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip) (Seq(Assign Local(strlit "i")(Const(n2w 0)))(Seq YeRQ(panLang.Return(Const(n2w 0))))))).
Definition YeRT:=Seq(discard "memzero"[rg "rmd_pad";Const(n2w 128)])(Seq(discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]) (Seq(StoreByte(Op asm.Add[rg "rmd_pad";loc "rem"])(Const(n2w 128))) (Dec(strlit "total")One(Const(n2w 64))(Seq(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)YeRS)))).
Definition YeRU:=Dec(strlit "i")One(Const(n2w 0))(Seq YeRO(Dec(strlit "rem")One(Op asm.Sub[loc "n";loc "i"])YeRT)).
Example rmd_shape:exists c0 c1 c2 c3 c4,Yh guestFn_ripemd160=Seq(Store(rg "rmd_h")(Const c0))(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 8)])(Const c1)) (Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 16)])(Const c2))(Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 24)])(Const c3)) (Seq(Store(Op asm.Add[rg "rmd_h";Const(n2w 32)])(Const c4))YeRU)))).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Definition YE9 {F}(s:state 64 F)(h x pad:word 64):=FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h) /\FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x) /\FLOOKUP(globals s)(strlit "rmd_pad")=Some(ValWord pad).
Definition keeps3(p:prog 64):bool:=keeps_key(strlit "rmd_h")(sallow(strlit "rmd_h"))p&&keeps_key(strlit "rmd_x")(sallow(strlit "rmd_x"))p&&keeps_key(strlit "rmd_pad")(sallow(strlit "rmd_pad"))p.
Lemma keep3 {F} p(s t:state 64 F)r h x pad:code s=Yi ->keeps3 p=true ->evaluate(p,s)=(r,t) ->YE9 s h x pad ->YE9 t h x pad.
Proof.
intros C K E(Gh&Gx&Gp);unfold keeps3 in K;repeat rewrite andb_true_iff in K;destruct K as((Kh&Kx) &Kp).
split;[|split].
- rewrite(Yap _ _(YHI _ 40(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))))(p,s)C Kh r t E);exact Gh.
- rewrite(Yap _ _(YHI _ 128(or_intror(or_intror(or_intror(or_introl eq_refl)))))(p,s)C Kx r t E);exact Gx.
- rewrite(Yap _ _(YHI _ 128(or_intror(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))))(p,s)C Kp r t E);exact Gp.
Qed.
Lemma YeRV {F}(s t:state 64 F)e c rest ret p B:code s=Yi ->eval s e=Some(ValWord p) ->w2n p+8<=B ->evaluate(Seq(panLang.Store e(Const c))rest,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(rest,u)=(Some(panSem.Return ret),t) /\locals u=locals s/\globals u=globals s/\code u=Yi/\ forall a,B<=w2n a ->memory u a=memory s a.
Proof.
intros C Ev Fit E;destruct(YaE(panLang.Store e(Const c))rest s t ret eq_refl E)as(u&St&R).
destruct(YdIG s u e(Const c)p St Ev ltac:(intros v V;cbn[eval]in V;injection V as<-;eauto))as(G&L&Cu&w&_&_&Other).
exists u;split;[exact R|split;[exact L|split;[exact G|split;[rewrite Cu;exact C|]]]].
intros a Ba;apply Other;intro Q;subst a;lia.
Qed.
Lemma YeRW {F}(s:state 64 F)g h c:eval s g=Some(ValWord h) ->eval s(Op asm.Add[g;Const c])=Some(ValWord(h+c)%w).
Proof. intro G;cbn[eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(h+(c+n2w 0))%w)=Some(ValWord(h+c)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Example rb_decl:FLOOKUP Yi(strlit "ripemd160_block")=Some([(strlit "hp",One);(strlit "blk",One)],(YeRE,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeRX {F}(s t:state 64 F)src h x:code s=Yi ->FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h) ->FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x) ->evaluate(YeRR src,s)=(None,t) ->locals t=locals s/\forall a:word 64,w2n h+40<=w2n a ->w2n x+128<=w2n a ->memory t a=memory s a.
Proof.
intros C Ph Px Run;split;[exact(Yig _ _ _ _ Run)|].
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&B&_& ->).
cbn[extra.OPT_MMAP eval rg]in Args;rewrite Ph in Args;destruct(eval s src)as[w|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,rb_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
intros a Bh Bx.
lazymatch type of B with evaluate(_,?en)=_=>exact(YeRG en z val h x a C eq_refl Px Bh Bx B)end.
Qed.
Lemma YeRY {F}(s:state 64 F)n i:Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->eval s(Cmp asm.NotLower(loc "n")(increment(strlit "i")(n2w 64)))=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;cbn[eval loc];rewrite(Ybg _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem YeRZ {F}(s t:state 64 F)h x pad n i:code s=Yi ->YE9 s h x pad ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->evaluate(YeRO,s)=(None,t) ->exists j,Ya t(strlit "i")(n2w j) /\j<=n/\n-j<64/\YE9 t h x pad/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\(forall a:word 64,w2n h+40<=w2n a ->w2n x+128<=w2n a ->memory t a=memory s a).
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C RG N I Le Bound E;unfold YeRO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YeRY s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[exact RG|split;[auto|intros a _ _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YeRN,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfF YeRN eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya2 _ _ _ _ Row)as(v&Call&Inc).
destruct RG as(Gh&Gx&Gp).
destruct(YeRX(dec_clock s)v _ h x C Gh Gx Call)as(L&W).
assert(RGv:YE9 v h x pad)by exact(keep3(YeRR(Op asm.Add[loc "p";loc "i"]))(dec_clock s)v None h x pad C ltac:(vm_compute;reflexivity)Call(conj Gh(conj Gx Gp))).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcZ _ _ _ _ Inc)as(y&Add& ->);rewrite(Ybg _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence||reflexivity).
assert(Iz:Ya next(strlit "i")(n2w(i+64)))by reflexivity.
destruct(IH(n-(i+64))ltac:(lia)next(i+64)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)RGv ltac:(unfold Ya;rewrite Names by discriminate;exact N)Iz More Bound E)as(j&J&B&R&Gt&Keys&Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact Gt|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Bh Bx;exact(eq_trans(Wt a Bh Bx)(W a Bh Bx)).
Qed.
Lemma YeRa i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Theorem YeRb {F}(s t:state 64 F)o i:code s=Yi ->Ya s(strlit "out")o ->Ya s(strlit "i")(n2w i) ->i<=5 ->w2n o+20<=dimword 64 ->evaluate(YeRQ,s)=(None,t) ->forall a:word 64,w2n o+20<=w2n a ->memory t a=memory s a.
Proof.
remember(5-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i ->C O I Le Fit E.
assert(G:eval s(Cmp asm.Less(loc "i")(Const(n2w 5)))=Some(ValWord(if i<?5 then n2w 1 else n2w 0))).
{ cbn[eval loc];unfold Ya in I;rewrite I;cbn[asm.word_cmp ValWord];rewrite YeRa by lia;destruct(i<?5);reflexivity. }
unfold YeRQ in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(N.ltb_spec i 5)as[More|Done].
2:{ injection E as<-;intros a _;reflexivity. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YeRP,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(YfF YeRP eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(Ya2 _ _ _ _ Row)as(v&Call&Inc).
assert(D:eval s(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w)).
{ unfold Ya in O,I;cbn[eval loc extra.OPT_MMAP];rewrite O,I;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(W4:w2n(o+(n2w i*n2w 4))%w=w2n o+4*i).
{ assert(Mi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd;rewrite YZc;rewrite ?Mi;change(w2n(n2w 4:word 64))with 4;try lia. }
destruct(Yc43 _ _ _ _ _ little_word_decl ltac:(discriminate)Yc44 F(dec_clock s)v _ _ _ C(D:eval(dec_clock s)(Op asm.Add[loc "out";Panop Mul[loc "i";Const(n2w 4)]])=Some(ValWord(o+(n2w i*n2w 4))%w))ltac:(rewrite W4;lia)Call)as(L&Wv).
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite L;exact I).
destruct(YcZ _ _ _ _ Inc)as(y&Add& ->);rewrite(Ybg _ _ _ _ Iv),word_add_n2w in Add;injection Add as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+1)))v)in*.
assert(On:Ya next(strlit "out")o)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _)as[Q|_];[discriminate Q|exact O]).
pose proof(IH(5-(i+1))ltac:(lia)next(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)On eq_refl ltac:(lia)Fit E)as Wt.
intros a Ba;change(memory t a=memory s a);rewrite(Wt a Ba);change(memory v a=memory(dec_clock s)a);apply Wv;rewrite W4;lia.
Qed.
Definition YeRc(a h x pad o:word 64):=w2n h+40<=w2n a/\w2n x+128<=w2n a/\w2n pad+128<=w2n a/\w2n o+20<=w2n a.
Example st64_decl:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeRd {F}(s t:state 64 F)h x pad o total ret:code s=Yi ->YE9 s h x pad ->Ya s(strlit "total")(n2w total) ->Ya s(strlit "out")o -> (total=64 \/total=128) ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(YeRS,s)=(Some(panSem.Return ret),t) ->forall a,YeRc a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Tot O Size PadFit OutFit Run a(Ah&Ax&Ap&Ao).
pose proof RG as(Gh&Gx&Gp).
destruct(YaE(discard "st_le64" _)_ s t ret eq_refl Run)as(u&St&R).
assert(D:eval s(Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)])=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold Ya in Tot;cbn[eval extra.OPT_MMAP loc rg];rewrite Gp,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply Yo;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(Yc43 _ _ _ _ _ st64_decl ltac:(discriminate)Yc46 F s u _ _ _ C D ltac:(rewrite P;lia)St)as(Lu&Wu).
assert(RGu:YE9 u h x pad)by exact(keep3(discard "st_le64"[Op asm.Sub[Op asm.Add[rg "rmd_pad";loc "total"];Const(n2w 8)];panLang.Shift ast.Lsl(loc "n")(Const(n2w 3))])s u None h x pad C ltac:(vm_compute;reflexivity)St RG).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ St);exact C).
destruct(YaE(YeRR(rg "rmd_pad"))_ u t ret eq_refl R)as(v&First&More).
destruct(YeRX u v _ h x Cu(proj1 RGu)(proj1(proj2 RGu))First)as(Lv&Wv).
assert(RGv:YE9 v h x pad)by exact(keep3(YeRR(rg "rmd_pad"))u v None h x pad Cu ltac:(vm_compute;reflexivity)First RGu).
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
destruct(YaE(If(Cmp asm.Equal(loc "total")(Const(n2w 128)))(YeRR(Op asm.Add[rg "rmd_pad";Const(n2w 64)]))panLang.Skip)_ v t ret eq_refl More)as(z&Second&Tail).
assert(SF:locals z=locals v/\code z=Yi/\memory z a=memory v a).
{ destruct(Yq9 _ _ _ _ Second)as[(w&_&_&Call)| ->];[|split;[reflexivity|split;[exact Cv|reflexivity]]].
destruct(YeRX v z _ h x Cv(proj1 RGv)(proj1(proj2 RGv))Call)as(Lz&Wz).
split;[exact Lz|split;[rewrite(evaluate_code_invariant _ _ _ _ Call);exact Cv|exact(Wz a Ah Ax)]]. }
destruct SF as(Lz&Cz&Wz).
destruct(YaE(Assign Local(strlit "i")(Const(n2w 0)))_ z t ret eq_refl Tail)as(y&As&Tail2).
destruct(YcZ _ _ _ _ As)as(val&Ev& ->);cbn[eval]in Ev;injection Ev as<-.
destruct(QaA.YdA YeRQ _ _ t ret(fun x0 y0 v0 X=>YfF YeRQ eq_refl x0 y0 _ X)Tail2)as(w&Out&Ret).
assert(Oy:Ya(set_var(strlit "i")(ValWord(n2w 0))z)(strlit "out")o).
{ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Lz,Lv,Lu;exact O. }
pose proof(YeRb(set_var(strlit "i")(ValWord(n2w 0))z)w o 0 Cz Oy eq_refl ltac:(lia)OutFit Out a Ao)as Ww.
rewrite(Yp4 _ _ _ Ret);change(memory w a=memory s a);rewrite Ww;change(memory z a=memory s a);rewrite Wz,(Wv a Ah Ax).
apply Wu;rewrite P;lia.
Qed.
Lemma YeRe {F}(s t:state 64 F)h x pad o r ret:code s=Yi ->YE9 s h x pad ->Ya s(strlit "rem")(n2w r) ->r<64 ->Ya s(strlit "out")o ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(YeRT,s)=(Some(panSem.Return ret),t) ->forall a,YeRc a h x pad o ->memory t a=memory s a.
Proof.
intros C RG Rem Small O PadFit OutFit E a Ab.
pose proof RG as(Gh&Gx&Gp).
destruct(YaE(discard "memzero" _)_ s t ret eq_refl E)as(u&Zero&R).
destruct(YQr s u(rg "rmd_pad")(Const(n2w 128))pad 128 C Gp eq_refl ltac:(vm_compute;reflexivity)ltac:(lia)Zero)as(Lu&Gu&Wu).
set(copy:=discard "memcpy"[rg "rmd_pad";Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(YaE copy _ u t ret eq_refl R)as(v&Copy&R2).
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact C).
assert(RGu:YE9 u h x pad)by(unfold YE9;rewrite Gu;exact RG).
assert(Pu:eval u(rg "rmd_pad")=Some(ValWord pad))by exact(proj2(proj2 RGu)).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w r)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w r)));rewrite Lu;exact Rem).
pose proof(QeZ.copy_call_range u v(rg "rmd_pad")(Op asm.Add[loc "p";loc "i"])(loc "rem")pad r Cu Pu Ru ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as Wv.
assert(RGv:YE9 v h x pad)by exact(keep3 copy u v None h x pad Cu ltac:(vm_compute;reflexivity)Copy RGu).
pose proof(Yig _ _ _ _ Copy)as Lv.
assert(Cv:code v=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
destruct(Yb9T _ _ _ _ _ _ R2)as(z&Tag&R3).
assert(TagAddr:eval v(Op asm.Add[rg "rmd_pad";loc "rem"])=Some(ValWord(pad+n2w r)%w)).
{ cbn[eval extra.OPT_MMAP rg loc];rewrite(proj2(proj2 RGv));change(FLOOKUP(locals v)(strlit "rem"))with(FLOOKUP(locals v)(strlit "rem"));rewrite Lv,Lu,Rem.
change(Some(ValWord(pad+(n2w r+n2w 0))%w)=Some(ValWord(pad+n2w r)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w r)%w=w2n pad+r)by(apply Yo;lia).
destruct(YF4 _(Const(n2w 128))v z _(w2n pad)128 TagAddr ltac:(lia)Tag)as(Lz&Gz&Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value&fin& [= <-] &R4& ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(YaE(If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))(Assign Local(strlit "total")(Const(n2w 128)))panLang.Skip)YeRS head fin ret eq_refl R4)as(q&Test&End).
assert(Tested:exists total,(total=64 \/total=128) /\Ya q(strlit "total")(n2w total) /\globals q=globals z/\memory q=memory z/\Ya q(strlit "out")o).
{ destruct(Yq9 _ _ _ _ Test)as[(w&_&_&A)| ->].
- destruct(YcZ _ _ _ _ A)as(y& [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total&Sz&Tq&Gq&Mq&Oq).
assert(Cq:code q=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Tag);exact Cv).
assert(RGq:YE9 q h x pad)by(unfold YE9;rewrite Gq,Gz;exact RGv).
pose proof(YeRd q fin h x pad o total ret Cq RGq Tq Oq Sz PadFit OutFit End a Ab)as Wf.
destruct Ab as(_&_&Ap&_).
change(memory fin a=memory s a);rewrite Wf,Mq.
rewrite Wz by lia;rewrite Wv by lia;apply Wu;lia.
Qed.
Theorem YeRf {F}(s t:state 64 F)h x pad o n ret:code s=Yi ->YE9 s h x pad ->Ya s(strlit "out")o ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->w2n h+40<=dimword 64 ->w2n pad+128<dimword 64 ->w2n o+20<=dimword 64 ->evaluate(Yh guestFn_ripemd160,s)=(Some(panSem.Return ret),t) ->forall a,YeRc a h x pad o ->memory t a=memory s a.
Proof.
intros C RG O N Width HFit PadFit OutFit E a Ab.
pose proof RG as(Gh&Gx&Gp).
destruct rmd_shape as(c0&c1&c2&c3&c4&Sh);rewrite Sh in E.
pose proof Ab as(Ah&_&_&_).
assert(Wk:forall k,k+8<=40 ->w2n(h+n2w k)%w=w2n h+k)by(intros k K;apply Yo;lia).
destruct(YeRV s _(rg "rmd_h")_ _ _ h(w2n h+40)C(Gh:eval s(rg "rmd_h")=Some(ValWord h))ltac:(lia)E)as(u1&E1&L1&G1&C1&W1).
destruct(YeRV u1 _ _ _ _ _ _(w2n h+40)C1(YeRW u1(rg "rmd_h")h(n2w 8)ltac:(change(FLOOKUP(globals u1)(strlit "rmd_h")=Some(ValWord h));rewrite G1;exact Gh))ltac:(rewrite(Wk 8)by lia;lia)E1)as(u2&E2&L2&G2&C2&W2).
destruct(YeRV u2 _ _ _ _ _ _(w2n h+40)C2(YeRW u2(rg "rmd_h")h(n2w 16)ltac:(change(FLOOKUP(globals u2)(strlit "rmd_h")=Some(ValWord h));rewrite G2,G1;exact Gh))ltac:(rewrite(Wk 16)by lia;lia)E2)as(u3&E3&L3&G3&C3&W3).
destruct(YeRV u3 _ _ _ _ _ _(w2n h+40)C3(YeRW u3(rg "rmd_h")h(n2w 24)ltac:(change(FLOOKUP(globals u3)(strlit "rmd_h")=Some(ValWord h));rewrite G3,G2,G1;exact Gh))ltac:(rewrite(Wk 24)by lia;lia)E3)as(u4&E4&L4&G4&C4&W4).
destruct(YeRV u4 _ _ _ _ _ _(w2n h+40)C4(YeRW u4(rg "rmd_h")h(n2w 32)ltac:(change(FLOOKUP(globals u4)(strlit "rmd_h")=Some(ValWord h));rewrite G4,G3,G2,G1;exact Gh))ltac:(rewrite(Wk 32)by lia;lia)E4)as(u5&E5&L5&G5&C5&W5).
assert(RG5:YE9 u5 h x pad)by(unfold YE9;rewrite G5,G4,G3,G2,G1;exact RG).
assert(Lk:forall k,FLOOKUP(locals u5)k=FLOOKUP(locals s)k)by(intro k;rewrite L5,L4,L3,L2,L1;reflexivity).
assert(M5:memory u5 a=memory s a)by(rewrite W5,W4,W3,W2,W1 by lia;reflexivity).
unfold YeRU in E5.
destruct(returned_decl _ _ _ _ _ _ _ E5)as(v0&fin& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(QaA.YdA YeRO _ head fin ret(fun x0 y v X=>YfF YeRO eq_refl x0 y _ X)Phase)as(z&Blocks&After).
assert(Nh:Ya head(strlit "n")(n2w n))by(unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact N).
pose proof(YeRM head z(strlit "n")(strlit "ripemd160_block") [rg "rmd_h";Op asm.Add[loc "p";loc "i"]](n2w n)0 ltac:(discriminate)Nh eq_refl Blocks)as Small.
rewrite w2n_n2w,N.mod_small in Small by exact Width.
destruct(YeRZ head z h x pad n 0 C5 RG5 Nh eq_refl ltac:(lia)Small Blocks)as(j&Iz&Le&R&RGz&Keys&Wz).
assert(Nz:Ya z(strlit "n")(n2w n))by(unfold Ya;rewrite Keys by discriminate;exact Nh).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value&last&V&Body& ->).
unfold Ya in Iz,Nz;cbn[eval extra.OPT_MMAP loc]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;rewrite<-n2w_sub in V by lia;injection V as<-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Ob:Ya b(strlit "out")o).
{ unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|].
rewrite Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[discriminate Q|];rewrite Lk;exact O. }
assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Blocks);exact C5).
pose proof(YeRe b last h x pad o(n-j)ret Cz RGz eq_refl R Ob PadFit OutFit Body a Ab)as Wt.
destruct Ab as(_&Ax&_&_).
change(memory last a=memory s a);rewrite Wt;change(memory z a=memory s a);rewrite Wz by lia;exact M5.
Qed.
End QL6.
Module QMW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbJ QL6 QJ QG.
Theorem YeRg input ctxt initial k p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)p s ->exists h x pad,YE9 s h x pad.
Proof.
intros Decls Visit.
assert(Installed:forall key,declared_word key false guestAst=true ->Yiq s key).
{ intros key Check;apply(YrR _ _ _ _ key Visit).
change(Yiq initial key).
eapply(Y3K key guestAst _ initial false);[discriminate|exact Decls|exact Check]. }
destruct(Installed(strlit "rmd_h")ltac:(vm_compute;reflexivity))as(h&H).
destruct(Installed(strlit "rmd_x")ltac:(vm_compute;reflexivity))as(x&X).
destruct(Installed(strlit "rmd_pad")ltac:(vm_compute;reflexivity))as(pad&Pad).
exists h,x,pad;exact(conj H(conj X Pad)).
Qed.
End QMW.
Module Qayh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qayg QaSH QaSE QJH QT QU QaY QaA Qa1 QdO QaD.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeRh {F}(s t:state 64 F)len ret:Ya s(strlit "len")len ->evaluate(Yh guestFn_sha256,s)=(Some(panSem.Return ret),t) ->w2n len+64<dimword 64.
Proof.
intros Len Run.
destruct(YaE Ycdf _ s t ret eq_refl Run)as(u&Init&Rest).
pose proof(Yig _ _ _ _ Init)as CallerLocals.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(value&done& [= <-] &Phase& ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(QaA.YdA YcdH _ head done ret(fun x y v E=>YfF YcdH eq_refl x y _ E)Phase)as(end_blocks&Blocks&_).
assert(LenAtHead:Ya head(strlit "len")len).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,CallerLocals;exact Len. }
exact(YeRM head end_blocks(strlit "len") (strlit "sha256_block") [Var Global(strlit "sha_st");YGH]len 0 ltac:(discriminate)LenAtHead eq_refl Blocks).
Qed.
End Qayh.
Module ShaEffect.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP QrB Qao Qaa QZ QaG QlI Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qdl Qbs QQ ProtectedGlobal Qae QY.
Import Qds Qhy QmL QmY QdM QZ Qaa Qjh Qff QfX QbD Qaq Qbj Qa9 Qac Qaf QeU Qf6 QbK QaF Qn4 Qaz Qap Qbn Qmn Qej.
Import Qxh QgP QlM Qnb QmZ Qb9 Qa2 Qk1 Qmr Qty QcQ Qxd RunInvCont QqB Qxl QiH Qws.
Import SiteEm Qvq Qv0 QiP Ql7 QmR Qo6 Qav Qd2 Qwm PlacedSites Qmi HandlerFam3 Quw Qwb Qvg CoreSites2 QvR Qwh Qp8 Qus QrI QgS QvZ QvX QfO QaU Qad Qar Qax Qbw QbH SiteTracker Qwj QrP Qq6 QvJ Qam QjF Qe7 Qh0 Qbc Qwa Qv7 Qi7 QvK Qak Qaj QuY Qj4 Qft Qvp Qwd Qc2 Qbm Qow Qa6 QeL Qq1 QrD Qku QwC Qv1 Qgc QeZ QaY QaP QrB Qwu Qo7 Qhm Qbb Qwp Qv3 Qwl QpC CoreSites3 Qa1 QaD Qut QbA Qey Qcs QvG QnA QCg QCm QcV Qr0 Qrw Qko QAy Qag QFN Qvk Qf2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qym QCB QCq QaSH Qan QyK Qac QDF QQ Qayh.
Local Opaque Yi guestAst evaluate dispatcher.
  Example sha_below_scratch:w2n YQ6+64<=scratchStart/\w2n YTu+128<=scratchStart.
Proof. vm_compute;split;discriminate. Qed.
Example sha_keys:forallb(fun r=>keeps_key(strlit "sha_st")(sallow(strlit "sha_pad"))(bodyof r) &&keeps_key(strlit "sha_pad")(sallow(strlit "sha_pad"))(bodyof r))closed3=true/\ forallb(entry_ok(strlit "sha_st")(sallow(strlit "sha_pad")))(functions guestAst)=true/\ forallb(entry_ok(strlit "sha_pad")(sallow(strlit "sha_pad")))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sha_params:FLOOKUP Yi(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_sha256,One)).
Proof. vm_compute;reflexivity. Qed.
Section ShaEffect.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
  Hypothesis ShaStart:YLm start YQ6 YTu.
Theorem YeRi b0 e0 p(s:state 64 F)args bd ls rt ret(t:state 64 F):act isW3(bodyof r)start b0 e0 p s ->YN p(strlit "sha256")args ->QJ.entry_call s(strlit "sha256")args bd ls rt ->evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros A Here En Run.
pose proof(YkG isW3 _ _ _ _ _ _ A)as Rp.
pose proof(YJ _ _ C _ _ Rp)as Cs.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct(YeQG r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl)as(rs&Req&Rooms).
destruct sha_keys as(K&Cl1&Cl2);rewrite forallb_forall in K;pose proof(K r Ir)as Kr;apply andb_true_iff in Kr as(K1&K2).
pose proof(proj2(Yai _ _ Cl1 _ start _ _ C K1 Rp))as G1.
pose proof(proj2(Yai _ _ Cl2 _ start _ _ C K2 Rp))as G2.
destruct En as(vs&Args&L&Cl).
destruct args as[|src[|len[|dst[|x rest]]]];cbn in Req;try discriminate Req.
injection Req as<-.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s src)as[vsrc|]eqn:Es;[|discriminate Args].
destruct(eval s len)as[vlen|]eqn:El;[|discriminate Args].
destruct(eval s dst)as[vdst|]eqn:Ed;[|discriminate Args].
injection Args as<-.
rewrite Cs in L;destruct(YcrV _ _ _ _ sha_params _ _ _ _ L)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Lk:FLOOKUP(locals en)(strlit "len")=Some vlen/\FLOOKUP(locals en)(strlit "out")=Some vdst).
{ unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Lk as(Llen&Lout).
assert(Word1:forall x v,sget(params(strlit "sha256"))x=Some One ->FLOOKUP(locals en)x=Some v ->exists w,v=ValWord w).
{ intros x v G Lx;destruct(So x One G)as(v' &Lx' &Sh);rewrite Lx in Lx';injection Lx' as<-.
destruct v as[[w]|vs'|nm fs];[exists w;reflexivity|cbn in Sh;discriminate Sh|cbn in Sh;discriminate Sh]. }
destruct(Word1(strlit "len")vlen ltac:(vm_compute;reflexivity)Llen)as(wl& ->).
destruct(Word1(strlit "out")vdst ltac:(vm_compute;reflexivity)Lout)as(o& ->).
pose proof(Rooms dst 32 o(or_introl eq_refl)Ed)as Ro.
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ Mst Rp).
assert(Men:mapped en)by(destruct Ms as(Cm&Dm);split;[exact Cm|exact Dm]).
assert(Gen:YLm en YQ6 YTu).
{ destruct ShaStart as(S1&S2);split;[change(FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord YQ6));rewrite G1;exact S1|change(FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord YTu));rewrite G2;exact S2]. }
assert(Hl:Ya en(strlit "len")(n2w(w2n wl)))by(unfold Ya;rewrite n2w_w2n;exact Llen).
assert(ActualLen:Ya en(strlit "len")wl)by exact Llen.
pose proof(YeRh en t wl ret ActualLen Run)as LB.
destruct sha_below_scratch as(Bs&Bp).
destruct(Ycdh en t YQ6 YTu o(w2n wl)ret Men Gen Lout Hl LB ltac:(lia)ltac:(lia)ltac:(lia)Run)as(Gt&Mt).
split;[exact Gt|].
intros a Ha;change(memory s a)with(memory en a);apply Mt.
split;[|split];right;lia.
Qed.
End ShaEffect.
End ShaEffect.
Module RmdEffect.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP QrB Qao Qaa QZ QaG QlI Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qdl Qbs QQ ProtectedGlobal Qae QY.
Import Qds Qhy QmL QmY QdM QZ Qaa Qjh Qff QfX QbD Qaq Qbj Qa9 Qac Qaf QeU Qf6 QbK QaF Qn4 Qaz Qap Qbn Qmn Qej.
Import Qxh QgP QlM Qnb QmZ Qb9 Qa2 Qk1 Qmr Qty QcQ Qxd RunInvCont QqB Qxl QiH Qws.
Import SiteEm Qvq Qv0 QiP Ql7 QmR Qo6 Qav Qd2 Qwm PlacedSites Qmi HandlerFam3 Quw Qwb Qvg CoreSites2 QvR Qwh Qp8 Qus QrI QgS QvZ QvX QfO QaU Qad Qar Qax Qbw QbH SiteTracker Qwj QrP Qq6 QvJ Qam QjF Qe7 Qh0 Qbc Qwa Qv7 Qi7 QvK Qak Qaj QuY Qj4 Qft Qvp Qwd Qc2 Qbm Qow Qa6 QeL Qq1 QrD Qku QwC Qv1 Qgc QeZ QaY QaP QrB Qwu Qo7 Qhm Qbb Qwp Qv3 Qwl QpC CoreSites3 Qa1 QaD Qut QbA Qey Qcs QvG QnA QCg QCm QcV Qr0 Qrw Qko QAy Qag QFN Qvk Qf2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qym QL6 ShaEffect QyK Qac QDF QQ.
Local Opaque Yi guestAst evaluate dispatcher.
  Example rmd_params:FLOOKUP Yi(strlit "ripemd160")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_ripemd160,One)).
Proof. vm_compute;reflexivity. Qed.
Section RmdEffect.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed3.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
  Hypothesis RmdStart:exists h x pad,YE9 start h x pad.
Theorem YeRj b0 e0 p(s:state 64 F)args bd ls rt ret(t:state 64 F):act isW3(bodyof r)start b0 e0 p s ->YN p(strlit "ripemd160")args ->QJ.entry_call s(strlit "ripemd160")args bd ls rt ->evaluate(bd,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros A Here En Run.
pose proof(YkG isW3 _ _ _ _ _ _ A)as Rp.
pose proof(YJ _ _ C _ _ Rp)as Cs.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct(YeQG r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl)as(rs&Req&Rooms).
pose proof(okG_reached H(bodyof r)start C(YeQE r Ir)Start _ _ Rp)as G.
pose proof(YeQE r Ir)as K;unfold root_keeps in K;rewrite forallb_forall in K.
assert(Keep:forall k c,In(k,c)statT ->FLOOKUP(globals s)k=FLOOKUP(globals start)k).
{ intros k c I;exact(proj2(Yai _ _(YHI k c I)_ start _ _ C(K(k,c)I)Rp)). }
destruct RmdStart as(h&x&pad&Gh&Gx&Gp).
assert(Sh:FLOOKUP(globals s)(strlit "rmd_h")=Some(ValWord h))by(rewrite(Keep(strlit "rmd_h")40 ltac:(cbn;tauto));exact Gh).
assert(Sx:FLOOKUP(globals s)(strlit "rmd_x")=Some(ValWord x))by(rewrite(Keep(strlit "rmd_x")128 ltac:(cbn;tauto));exact Gx).
assert(Sp:FLOOKUP(globals s)(strlit "rmd_pad")=Some(ValWord pad))by(rewrite(Keep(strlit "rmd_pad")128 ltac:(cbn;tauto));exact Gp).
pose proof(G(strlit "rmd_h")40 h ltac:(cbn;tauto)Sh)as Rh.
pose proof(G(strlit "rmd_x")128 x ltac:(cbn;tauto)Sx)as Rx.
pose proof(G(strlit "rmd_pad")128 pad ltac:(cbn;tauto)Sp)as Rpd.
destruct En as(vs&Args&L&Cl).
destruct args as[|src[|len[|dst[|x0 rest]]]];cbn in Req;try discriminate Req.
injection Req as<-.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s src)as[vsrc|]eqn:Es;[|discriminate Args].
destruct(eval s len)as[vlen|]eqn:El;[|discriminate Args].
destruct(eval s dst)as[vdst|]eqn:Ed;[|discriminate Args].
injection Args as<-.
rewrite Cs in L;destruct(YcrV _ _ _ _ rmd_params _ _ _ _ L)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Lk:FLOOKUP(locals en)(strlit "n")=Some vlen/\FLOOKUP(locals en)(strlit "out")=Some vdst).
{ unfold en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity. }
destruct Lk as(Llen&Lout).
assert(Word1:forall y v,sget(params(strlit "ripemd160"))y=Some One ->FLOOKUP(locals en)y=Some v ->exists w,v=ValWord w).
{ intros y v Gy Ly;destruct(So y One Gy)as(v' &Ly' &Shp);rewrite Ly in Ly';injection Ly' as<-.
destruct v as[[w]|vs'|nm fs];[exists w;reflexivity|cbn in Shp;discriminate Shp|cbn in Shp;discriminate Shp]. }
destruct(Word1(strlit "n")vlen ltac:(vm_compute;reflexivity)Llen)as(wl& ->).
destruct(Word1(strlit "out")vdst ltac:(vm_compute;reflexivity)Lout)as(o& ->).
pose proof(Rooms dst 20 o(or_introl eq_refl)Ed)as Ro.
assert(Hl:Ya en(strlit "n")(n2w(w2n wl)))by(unfold Ya;rewrite n2w_w2n;exact Llen).
assert(RGen:YE9 en h x pad)by(split;[exact Sh|split;[exact Sx|exact Sp]]).
intros a Ha;change(memory s a)with(memory en a).
apply(YeRf en t h x pad o(w2n wl)ret Cs RGen Lout Hl(w2n_lt wl)ltac:(lia)ltac:(lia)ltac:(lia)Run).
split;[|split;[|split]];lia.
Qed.
End RmdEffect.
End RmdEffect.
Module QLR.
Import Base Classical.
Import words.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QrX QMG QMf Qym QMW QL6 RmdEffect ShaEffect QCq QCB Qan Qko Qvk Qcf QJ Qaq QG QQ QN Qae QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YVC input ctxt initial k site caller r args root ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YpT r=true ->YN site r args ->QJ.entry_call caller r args root ls rt ->let en:=set_locals ls(dec_clock caller)in mapped en/\okG scratchStart statT en/\YLm en YQ6 YTu/\ (exists h x pad,YE9 en h x pad) /\ (forall y sh args0 tail s,reached root en(DecCall y sh(strlit "alloc")args0 tail)s ->exists hp,Yn s hp/\w2n hp<=scratchStart).
Proof.
intros Decls Visit Name Here Enter.
assert(Mark:YNR site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YeOg input ctxt initial k site caller Decls Visit Mark)as(Map&Rooms&Sha).
pose proof(YeRg input ctxt initial k site caller Decls Visit)as Rmd.
pose proof(YeOl input ctxt initial k site caller Decls Visit Mark)as Heap.
pose proof(Qcf.entry_body caller r args root ls rt(proj1 Map)Enter)as Root;subst root.
set(en:=set_locals ls(dec_clock caller)).
change(mapped en)in Map;change(okG scratchStart statT en)in Rooms.
change(YLm en YQ6 YTu)in Sha.
change(exists h x pad,YE9 en h x pad)in Rmd.
refine(conj Map(conj Rooms(conj Sha(conj Rmd _)))).
intros y sh arguments tail s At.
destruct(YeOi en s r(w2n YG)y sh arguments tail Name(proj1 Map)Heap At)as(hp&Ptr&_&Upper).
exists hp;exact(conj Ptr Upper).
Qed.
Local Lemma batch3_portable r:In r closed3 ->YpT r=true.
Proof.
cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End QLR.
Module QAT.
Import QQa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ZArith.
Import Ast.
Import SourceSemantics Parameters.
Import QEw QIB Qf2 Qko QHc LinRel QEW QJy QKG QLd QqD Qys Qao QFT QdK QfO QuE QLR QyT QDK QJ Qaq Qaf QN QT QG QpC SiteEm QrX QU Qvk.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition modular_helpers f:=YeQs f||memb f(map strlit["charge_gas";"buffer_read";"memcpy";"memzero";"bn_divmnu"]).
Local Example modular_helpers_checked:YTS isWR(Qf2.bodyof mR)rS modular_helpers=true.
Proof. vm_compute;reflexivity. Qed.
Local Example modular_portable:YpT mR=true.
Proof. vm_compute;reflexivity. Qed.
Local Example Yqp:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example memcpy_decl:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example memzero_decl:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_decl:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One); (strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example buffer_quiet:YeY(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example division_decl:FLOOKUP Yi(strlit "bn_divmnu")=Some(map(fun key=>(strlit key,One))["q";"r";"u";"m";"v";"n";"un";"vn"], (Yh guestFn_bn_divmnu,One)).
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rS].
Local Opaque Yi.
Local Lemma evaluated_nth {A B}(f:A->option B)xs ys i x y:extra.OPT_MMAP f xs=Some ys ->nth_error xs i=Some x ->f x=Some y ->nth_error ys i=Some y.
Proof.
revert ys i;induction xs as[|a rest IH];intros ys i M Index E;[destruct i;discriminate Index|].
cbn[extra.OPT_MMAP]in M;destruct(f a)as[b|]eqn:Read;[|discriminate M].
destruct(extra.OPT_MMAP f rest)as[List|]eqn:Map;[|discriminate M].
injection M as<-;destruct i as[|j];cbn[nth_error]in Index|-*.
- injection Index as<-;rewrite Read in E;exact E.
- exact(IH List j eq_refl Index E).
Qed.
Local Lemma relative_argument_room {F}(s:state 64 F)args vs i j dx ex dst len:extra.OPT_MMAP(eval s)args=Some vs ->nth_error args i=Some dx ->nth_error args j=Some ex ->eval s dx=Some(ValWord dst) ->eval s ex=Some(ValWord len) ->YUy scratchStart(i,(0%Z,[(j,1%Z)]))vs ->w2n dst+w2n len<=scratchStart.
Proof.
intros Map D L EvalD EvalL Room.
pose proof(evaluated_nth _ _ _ _ _ _ Map D EvalD)as AtD.
pose proof(evaluated_nth _ _ _ _ _ _ Map L EvalL)as AtL.
destruct(Room dst AtD)as(pv&PV&Fit).
unfold pval in PV;cbn[fst snd]in PV;rewrite(YeQW vs j 1%Z[]len AtL),YeQV in PV.
cbn[option_map]in PV;injection PV as<-.
apply N2Z.inj_le;rewrite N2Z.inj_add.
change((Z.of_N(w2n dst)+(0+(1*Z.of_N(w2n len)+0))<=Z.of_N scratchStart)%Z)in Fit.
rewrite Z.mul_1_l,!Z.add_0_r,Z.add_0_l in Fit;exact Fit.
Qed.
Local Lemma mapped_argument_length {A B}(f:A->option B)xs ys:extra.OPT_MMAP f xs=Some ys ->length xs=length ys.
Proof.
revert ys;induction xs as[|x xs IH];intros ys E;cbn[extra.OPT_MMAP]in E.
- injection E as<-;reflexivity.
- destruct(f x)as[v|];[|discriminate E].
destruct(extra.OPT_MMAP f xs)as[vals|];[|discriminate E].
injection E as<-;cbn[length];rewrite(IH vals eq_refl);reflexivity.
Qed.
Local Lemma entered_values_length {F}(s:state 64 F)f params(vs:list(panSem.v 64))body ls rt rt0:code s=Yi ->lookup_code(code s)f vs=Some(body,(ls,rt)) -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length vs=length params.
Proof.
intros Code Lookup(program&Decl);unfold lookup_code in Lookup;rewrite Code,Decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shape);apply bool_decide_spec in Shape.
symmetry;exact(YQ2 _ _ Shape).
Qed.
Local Lemma entered_arguments_length {F}(s:state 64 F)f args body ls rt params rt0:code s=Yi ->QJ.entry_call s f args body ls rt -> (exists program,FLOOKUP Yi f=Some(params,(program,rt0))) ->length args=length params.
Proof.
intros Code(vs&Args&Lookup&Tick)Decl.
rewrite(mapped_argument_length _ _ _ Args).
exact(entered_values_length s f params vs body ls rt rt0 Code Lookup Decl).
Qed.
Local Lemma modular_copy_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memcpy")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(2%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memcpy_decl))as Arity.
destruct args as[|dst[|src[|size[|extra remaining]]]];cbn[length]in Arity;try lia.
destruct(Ydv s(strlit "memcpy")[dst;src;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memcpy_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memcpy")[dst;src;size]_ ls rt _ _ _ 2%nat(strlit "n")size Code Enter memcpy_decl eq_refl eq_refl)as(len&_&EvalL&Count).
pose proof(relative_argument_room s _ vs 0%nat 2%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
assert(Length:Ya(set_locals ls(dec_clock s))(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;exact Count).
exact(Ybet(set_locals ls(dec_clock s))base(w2n len)a Base Length ltac:(pose proof Yqp;lia)ltac:(lia)).
Qed.
Local Lemma modular_zero_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "memzero")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(0%nat,(0%Z,[(1%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ memzero_decl))as Count.
destruct args as[|dst[|size[|extra remaining]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "memzero")[dst;size]body ls rt _ _ _ 0%nat(strlit "dst")dst Code Enter memzero_decl eq_refl eq_refl)as(base& -> &EvalD&Base).
destruct(Ydv s(strlit "memzero")[dst;size]_ ls rt _ _ _ 1%nat(strlit "n")size Code Enter memzero_decl eq_refl eq_refl)as(len&_&EvalL&Length).
pose proof(relative_argument_room s _ vs 0%nat 1%nat dst size base len Map eq_refl eq_refl EvalD EvalL Room)as Fits.
apply(YGI s _ _ _ ls rt a Code Enter).
refine(YcOO(set_locals ls(dec_clock s))base(w2n len)a Base _ _ _).
- rewrite n2w_w2n;exact Length.
- pose proof Yqp;lia.
- lia.
Qed.
Local Lemma modular_buffer_frame {F}(s:state 64 F)args vs body ls rt a:code s=Yi ->QJ.entry_call s(strlit "buffer_read")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->YUy scratchStart(4%nat,(0%Z,[(3%nat,1%Z)]))vs ->scratchStart<=w2n a ->Ypf a s body ls.
Proof.
intros Code Enter Map Room Above.
pose proof(entered_arguments_length s _ _ _ _ _ _ _ Code Enter(ex_intro _ _ buffer_decl))as Count.
destruct args as[|buf[|len[|start[|size[|out[|extra remaining]]]]]];cbn[length]in Count;try lia.
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]body ls rt _ _ _ 4%nat(strlit "out")out Code Enter buffer_decl eq_refl eq_refl)as(dst& -> &EvalD&Dst).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 3%nat(strlit "size")size Code Enter buffer_decl eq_refl eq_refl)as(n&_&EvalL&Size).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 1%nat(strlit "buf_len")len Code Enter buffer_decl eq_refl eq_refl)as(total&_&_&Length).
destruct(Ydv s(strlit "buffer_read")[buf;len;start;size;out]_ ls rt _ _ _ 2%nat(strlit "start")start Code Enter buffer_decl eq_refl eq_refl)as(off&_&_&Offset).
pose proof(relative_argument_room s _ vs 4%nat 3%nat out size dst n Map eq_refl eq_refl EvalD EvalL Room)as Fits.
intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")_ _ ls rt r Code buffer_quiet Enter Run Flow)as(ret& ->).
pose proof Yqp as Narrow.
destruct(YbVm(set_locals ls(dec_clock s))t dst n total off ret Code Dst Size Length Offset ltac:(lia)ltac:(lia)Run)as(_&Outside).
change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;lia.
Qed.
Definition modexp_division_room(vs:list(panSem.v 64))(H:N):Prop:=exists q r u m v n un vn,vs=[q;r;u;ValWord m;v;ValWord n;un;vn] /\ w2n n<=w2n m/\1<=w2n n/\w2n m<=4096/\ (forall p,q=ValWord p ->w2n p+8*w2n m<=H) /\ (forall p,r=ValWord p ->w2n p+8*w2n n<=H) /\ (forall p,un=ValWord p ->w2n p+8*w2n m+8<=H) /\ (forall p,vn=ValWord p ->w2n p+8*w2n n<=H).
Definition modular_division_memory_frame {F}(a:word 64):Prop:=forall(s:state 64 F)args vs body ls rt,code s=Yi ->QJ.entry_call s(strlit "bn_divmnu")args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->modexp_division_room vs scratchStart ->Ypf a s body ls.
Theorem YeRk input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site mR args ->QJ.entry_call caller mR args(Qf2.bodyof mR)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YeR7 ev a -> @modular_division_memory_frame HostMemory.HostMemory a ->Ypf a caller(Qf2.bodyof mR)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside Division.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller mR args _ ls rt Decls Visit modular_portable Here Entry)as(Map&Statics&_&_&Alloc).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Hd:scratchStart<dimword 64)by(pose proof Yqp;lia).
refine(YeR9 isWR caller mR args _ ls rt ev a Code modular_portable Entry Active Record Above Outside _ _ _).
- exact(actR_store isWR ralts(fun g=>memb g rS)statT retsR prelR prrR rrelR scratchStart(Qf2.bodyof mR)en[] [] ([],[])Code Hd(N.le_refl _)Alloc(proj1 b7_ok) (b7_HG scratchStart en Code Statics)(okH7 _ _)(okR_nil _ _)(sok7 _)(YeQS)retsR_sound rrelR_sound).
- exact(YeQT scratchStart en Code Hd(N.le_refl _)Alloc Statics).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkG isWR _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ en Code _ _ AtSite)as Cs.
pose proof(YU4 isWR(Qf2.bodyof mR)en rS modular_helpers b be p s f actual Code modular_helpers_checked At Called Summary)as Checked.
pose proof Enter as(vs&Operands&Lookup&Tick).
destruct(YeQU scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s f actual vs At Called Operands)as(Relative&Relations).
unfold modular_helpers in Checked;apply orb_true_iff in Checked as[Heap|Other].
+intros r out Run _;exact(YeQv s out f actual bd als art r Cs Heap Enter Run a).
+apply Yso in Other;cbn[map In]in Other;destruct Other as[<-|[<-|[<-|[<-|[<-|[]]]]]].
*pose proof(YDE caller mR args _ ls rt ev Code modular_portable Entry Active _ _ AtSite)as Current.
exact(YeRA s(strlit "charge_gas")actual bd als art ev a[]Cs eq_refl Enter Current Record Above Outside eq_refl ltac:(intros e n addr Empty;contradiction)).
*exact(modular_buffer_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_copy_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*exact(modular_zero_frame s actual vs bd als art a Cs Enter Operands(Relative _(or_introl eq_refl))Above).
*apply(Division s actual vs bd als art Cs Enter Operands).
pose proof(entered_values_length s _ _ vs bd als art _ Cs Lookup(ex_intro _ _ division_decl))as Arity.
destruct vs as[|q[|r[|u[|m[|v[|n[|un[|vn[|extra remaining]]]]]]]]];cbn[length map]in Arity;try lia.
destruct(YeQX scratchStart en Code Hd(N.le_refl _)Alloc Statics b be p s actual q r u m v n un vn At Called Operands)as(mw&nw& -> & -> &Order&Pos&Limit&Q&R&Un&Vn).
exists q,r,u,mw,v,nw,un,vn;auto 8.
Qed.
End QAT.
Module QOL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qko QMe QMV QM6 QLU QNw QNo QNx QNK QNL QNU.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP.
Import Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qmi.
Import Quw PlacedSites Qa6.
Import RunInvCont SiteEm.
Import Qi7 QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qp8.
Import Qow CoreSites3 Qbb.
Import QcV SiteTracker QuY Qj4 QeL.
Import QrD Qku QwC Qo7 QkC Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa QCC.
Import Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import extra.
Import finite_map alist.
Import QNV QOa.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Section H2Pairs.
Let stat:=hstat.
Fixpoint h2pairs(se:senv)(env ix:renv)(p:prog 64):list(exp 64*exp 64*bool):=match p with|Seq a b=>h2pairs se env ix a++h2pairs se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b|If _ a b=>h2pairs se env ix a++h2pairs se env ix b|While g b=>h2pairs se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b|Dec y sh e b=>h2pairs((y,sh)::se)(decenv stat y e env)(ck(neqv y)ix)b|DecCall y sh f args b=>h2pairs((y,sh)::se)(cbdc3 y f args env)(ck(neqv y)ix)b|panLang.Call o f args=>match o with Some(_,Some(_,(key,h)))=>h2pairs(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h|_=>[]end|panLang.Store de dv=>[(de,dv,match Yj6 de with Some _=>true|None=>match vsize se dv with Some n=>YQY stat env ix de(8*n) |None=>false end end)] |StoreByte de dv=>[(de,dv,YQY stat env ix de 1)] |_=>[]end.
End H2Pairs.
  End QOL.
Module QIM.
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
Import QN QT QJ Qaf Qf9 Qw7 QFo Qvn Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Definition YeRl f:=existsb(fun n=>bool_decide(f=strlit n)) ["tx_encode_generic";"keccak256";"secp256k1_recover"].
Definition YeRm f:=bool_decide(f=strlit "trap_with") ||YeRl f.
Example public_recovery_writers_checked:effect_body YcTG(fun _ _=>false)(returning_tree YeRm 16)YbJE=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeRn {F}(en z:state 64 F)a rv:code en=Yi ->Ybki YbJE en a YeRl ->evaluate(YbJE,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros C Calls Run;assert(Front:Ybki YbJE en a YeRm).
{ intros f vs p ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[Trap|Remaining].
- apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with).
exact(f_equal(fun m=>m a)(Yaeg u t _ Body)).
- exact(Calls _ _ _ _ _ Remaining Look _ _ _ At Body). }
exact(Ybkk _ en a C YcTG(fun _ _=>false) (returning_tree YeRm 16) (YcTI _ _ en a C Front 16) (YcTH _ en a)ltac:(intros;discriminate)_ public_recovery_writers_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.
End QIM.
Module Qayi.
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
Import QT QN QU QaO Qaj QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaeg QaM QJ QfA Qaei QFo Qaej Qr5 QaD QaA QhS Qa5 QfL Qba Qad.
Definition mul2:=Yh guestFn_ec_mul2.
Definition YeRo:=match mul2 with Seq _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))))=>q|_=>Skip end.
Definition loop_mark(p:prog 64):=match p with Seq(While _ _)_=>true|_=>false end.
Definition YeRp:=Seq YdNA(Seq YbJN(panLang.Return(Const(n2w 0)))).
Lemma YeRq:prefix_target loop_mark[YdN4;strlit "mark"]YeRo=Some YeRp.
Proof. vm_compute;reflexivity. Qed.
Lemma YeRr:lower_prefix loop_mark(strlit "sum")5 YeRo=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeRs {F} (s t:state 64 F)sum out mark ret:mapped s ->Ya s(strlit "sum")sum ->Ya s YdN4 out ->Ya s(strlit "mark")mark ->w2n out+95<dimword 64 ->w2n sum+95<dimword 64 ->evaluate(YeRo,s)=(Some(panSem.Return ret),t) ->forall a,w2n a<w2n sum ->w2n a<w2n out ->memory t a=memory s a.
Proof.
intros M Sum Out Mark Fo Fs E a S O.
destruct(Yhc _ _ _ _ YeRq _ _ _ _ _(reached_root _ s)E)as(u&last&Path&Site&Slots&End).
pose proof(YdNJ _ _ _ _ _ _ _ Path YeRr sum M Sum Fs a S)as Start.
destruct(Ysl _ _ _ _ _ Path _ _ End)as(orig&Total&Same).
rewrite E in Total;injection Total as<-.
assert(Mu:mapped u)by(split;[rewrite(YlT _ _ _ _ Site);apply M|rewrite(YbJ _ _ _ _ Site);apply M]).
assert(Ou:Ya u YdN4 out)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Out).
assert(Marku:Ya u(strlit "mark")mark)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact Mark).
destruct(YdA YdNA _ u last ret(YOc(fun _=>false) (fun _=>False)ltac:(intros x H;discriminate H)YdNA eq_refl)End)as(v&Loop&Tail).
pose proof(YdNB u v out None Mu Ou Fo Loop a O)as Mid.
assert(Mv:Ya v(strlit "mark")mark)by(unfold Ya;rewrite(Ybf(strlit "mark")YdNA eq_refl _ _ _ Loop Logic.I);exact Marku).
destruct(YaE YbJN _ v last ret eq_refl Tail)as(z&Release&R).
destruct(YdNM v z mark(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 Mu))Mv Release)as(_&Z).
destruct(Yml z last(Const(n2w 0)) (n2w 0)ret eq_refl R)as(-> & ->).
change(Yx t)with(memory t,globals t)in Same;pose proof(f_equal(fun x=>fst x a)Same)as Final;change(memory t a=memory z a)in Final;rewrite Final;rewrite Z,Mid;exact Start.
Qed.
Theorem YeRt {F} (s t:state 64 F)hp out ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s YdN4 out ->w2n out+95<dimword 64 ->evaluate(YbJC(strlit "sum")96 YeRo,s)=(Some(panSem.Return ret),t) ->forall a,w2n a<w2n out ->w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros M Hp Hi Out Fit E a Ao Ah.
destruct(YdNK s t(strlit "sum")96 YeRo hp ret(proj1 M)Hp Hi ltac:(discriminate)eq_refl E)as(u&last&Run&Cu&Mark&Sum&Mu&Gu&Room&End&Slots&Gt&Mt&Du).
assert(Map:mapped u)by(split;[exact Cu|rewrite Du;apply M]).
assert(Ou:Ya u YdN4 out)by(unfold Ya;rewrite Slots by discriminate;exact Out).
rewrite Mt,(YeRs u last hp out hp ret Map Sum Ou Mark Fit ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)Run a Ah Ao),Mu;reflexivity.
Qed.
End Qayi.
Module Qayj.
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
Import QT QJ QFo Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qayi QfI QaO Qaeg Qaeh Qa2 ProtectedGlobal QU QQ Qax QFo Qad.
Definition YeRu(p:prog 64):=forall F(s t:state 64 F)hp out ret a,mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s YdN4 out ->w2n out+95<dimword 64 ->w2n a<w2n hp ->w2n a<w2n out ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YeRv:YeRu(YbJC(strlit "sum")96 YeRo).
Proof. intros F s t hp out ret a M H Hi O Fo L1 L2 E;exact(YeRt s t hp out ret M H Hi O Fo E a L2 L1). Qed.
Lemma YeRw key sh f args body:key<>YdN4 ->arithmetic_function 7 f=true ->YeRu body ->YeRu(DecCall key sh f args body).
Proof.
intros Ne Checked Continue F s t hp out ret a M H Hi O Fo L1 L2 E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&A&Look&Call&Rest& ->).
rewrite(proj1 M)in Look.
pose proof(YtZ 7 f Checked _ _ _ _ Look(set_locals ls(dec_clock s))mid _(proj1 M)Call)as Data.
lazymatch type of Rest with evaluate(_,?u)=_=>set(bound:=u)in*end.
assert(Ob:Ya bound YdN4 out).
{ unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact O. }
assert(Hb:FLOOKUP(globals bound)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp));rewrite(f_equal snd Data:globals mid=globals s);exact H).
change(memory last a=memory s a);rewrite(Continue F bound last hp out ret a(YI _(set_locals ls(dec_clock s))_ _ Call M)Hb Hi Ob Fo L1 L2 Rest);exact(f_equal(fun g=>fst g a)Data).
Qed.
Lemma YeRx p q:YdNG YdN4 7 p=true ->QaO.framed YdN4 p=true ->call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")7)p=true ->YeRu q ->YeRu(Seq p q).
Proof.
intros Checked Local Heap Next F s t hp out ret a M H Hi O Fo L1 L2 E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]mid]eqn:Part.
- injection E as -> <-;exact(YdNH _ _ _ Checked s mid out _ M O Fo Part a L2).
- pose proof(YdNH _ _ _ Checked s mid out _ M O Fo Part a L2)as Keep.
assert(Om:Ya mid YdN4 out)by(unfold Ya;rewrite(Ybf _ _ Local _ _ _ Part Logic.I);exact O).
assert(Hm:FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord hp))by(rewrite(YbN _ _(@YbK F _ 7)_ Heap _ _ _(proj1 M)Part);exact H).
rewrite(Next F mid t hp out ret a(YI _ _ _ _ Part M)Hm Hi Om Fo L1 L2 E);exact Keep.
Qed.
Theorem YeRy:YeRu mul2.
Proof.
repeat first[apply YeRv|apply YeRx;[vm_compute;reflexivity|reflexivity|vm_compute;reflexivity|]|apply YeRw;[discriminate|vm_compute;reflexivity|]].
Qed.
End Qayj.
Module QIu.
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
Import QT QJ Qaf Qf9 Qw7 Qvn Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Definition YeRz f:=existsb(fun n=>bool_decide(f=strlit n))["secp256k1_decompress_r";"ec_mul2";"ec_to_affine";"u256_to_be32";"fn_mul";"trap_with"].
Example curve_writes_checked:effect_body YcTG(fun _ _=>false)(returning_tree YeRz 19)(Yh guestFn_secp256k1_recover)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaeh Qayj Qayi QDF Qo7 Qvn QQ Qac QU Qad.
Definition Y5o:=Yh guestFn_secp256k1_recover.
Definition YeS0 {F}(en:state 64 F) (a:word64):= (forall u,reached Y5o en(Yh guestFn_secp256k1_decompress_r)u ->exists b,Ya u(strlit "out")b/\w2n a<w2n b/\w2n b+95<dimword 64) /\ (forall u,reached Y5o en mul2 u ->exists hp b,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=w2n Yy/\Ya u(strlit "out")b/\w2n b+95<dimword 64/\w2n a<w2n hp/\w2n a<w2n b) /\ (forall u,reached Y5o en(Yh guestFn_ec_to_affine)u ->exists b,Ya u(strlit "pt")b/\w2n a<w2n b/\w2n b+95<dimword 64) /\ (forall u,reached Y5o en YdNT u ->exists b,Ya u(strlit "out")b/\w2n a+8<=w2n b/\w2n b+32<=dimword 64).
Theorem YeS1 {F}(en z:state 64 F)a rv:mapped en ->Ybki Y5o en a(fun f=>bool_decide(f=strlit "fn_mul")) ->YeS0 en a ->evaluate(Y5o,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Product(D&Mul&Aff&Emit)Run.
assert(Front:Ybki Y5o en a YeRz).
{ intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold YeRz in Ok;apply existsb_exists in Ok as(n&In&Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- lookup_merge_table_body Look(Yh guestFn_secp256k1_decompress_r);destruct(D _ At)as(b&Hb&Low&Fit).
exact(YdNI u t b _ Mu Hb Fit Body a Low).
- lookup_merge_table_body Look(Yh guestFn_ec_mul2);destruct(Mul _ At)as(hp&b&Hp&Hi&Out&Fit&L1&L2).
exact(YeRy F u t hp b v a Mu Hp Hi Out Fit L1 L2 Body).
- lookup_merge_table_body Look(Yh guestFn_ec_to_affine);destruct(Aff _ At)as(b&Hb&Low&Fit).
exact(Ycrd u t b _ Mu Hb Fit Body a Low).
- lookup_merge_table_body Look(Yh guestFn_u256_to_be32);destruct(Emit _ At)as(b&Hb&Low&Fit).
exact(YdNZ u t b v Mu Hb Fit Body a Low).
- exact(Product(strlit "fn_mul")vs p ls rt eq_refl Look _ _ _ At Body).
- lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun m=>m a)(Yaeg u t _ Body)). }
exact(Ybkk _ en a(proj1 M)YcTG(fun _ _=>false) (returning_tree YeRz 19)(YcTI _ _ en a(proj1 M)Front 19)(YcTH _ en a)ltac:(intros;discriminate)_ curve_writes_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.
End QIu.
Module Qayk.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import panLang.
Import panSem.
Import mlstring.
Import SourceSemantics.
Import Ast.
Import QU QT.
Open Scope N_scope.
Import asm.
Import Qa1N Qa1P.
Local Opaque evaluate.
Import QaXs QaXu QaXt QaXv QaXw QaVa QaXx QaAA QdO.
Definition YeS2 key(g:exp 64):(N*N):=match g with|Cmp asm.Lower(panLang.Const z)(Var Local k)=>if decide(z=n2w 0/\k=key)then(1,16)else(0,16) |Cmp asm.Lower(Var Local k)(Var Local bound)=>if decide(k=key/\(bound=strlit "m" \/bound=strlit "n"))then(0,15)else(0,16) |_=>(0,16)end.
Lemma YeS3 {F}(s:state 64 F)key m n lo hi g w:w2n m<=16 ->w2n n<=16 ->hi<=16 ->YcsI key m n lo hi s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->let '(l,h):=YeS2 key g in YcsI key m n(N.max lo l)(N.min hi h)(dec_clock s).
Proof.
intros M N H(C&Mm&Nn&R)G Nz.
assert(Default:YcsI key m n(N.max lo 0)(N.min hi 16)(dec_clock s)).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros v V;destruct(R _ V);lia. }
unfold YeS2;destruct g;try exact Default.
destruct c;try exact Default;destruct g1;try exact Default.
- destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & ->)|];[|exact Default].
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L&U).
cbn[eval]in G;rewrite A in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 0:word 64))with 0 in G.
destruct(N.ltb_spec 0(w2n a));[lia|injection G as<-;contradiction].
- destruct v;try exact Default;destruct g2;try exact Default;destruct v;try exact Default;destruct(decide _)as[(-> & [->| ->])|];try exact Default.
all:split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;change(Ya s key a)in A;destruct(R _ A)as(L&U);cbn[eval]in G;rewrite A in G;rewrite Mm in G||rewrite Nn in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;lazymatch type of G with context[(w2n a<? ?v)%N]=>destruct(N.ltb_spec(w2n a)v)end;[lia|injection G as<-;contradiction].
Qed.
Lemma YeS4 {F} key m n l h k: (k=strlit "m" \/k=strlit "n") ->w2n m<=16 ->w2n n<=16 ->@YcsT F key m n l h(Var Local k).
Proof. intros[-> | ->]M N s w(_&Mm&Nn&_)E;cbn[eval]in E;rewrite Mm in E||rewrite Nn in E;injection E as<-;lia. Qed.
Lemma YeS5 {F} key m n l h k: ((k=key/\0<l/\h<=16) \/(k=strlit "m" /\1<=w2n m<=16) \/(k=strlit "n" /\1<=w2n n<=16)) -> @YcsT F key m n l h(Op asm.Sub[Var Local k;panLang.Const(n2w 1)]).
Proof.
intros Bound s w(_&M&Nn&K)E.
cbn[eval extra.OPT_MMAP]in E;destruct(FLOOKUP(locals s)k)as[[[a]| |]|]eqn:A;try discriminate E;injection E as<-.
assert(Fit:1<=w2n a<=16).
{ destruct Bound as[(-> &L&H)|[(-> &L)|(-> &L)]].
- destruct(K a A);lia.
- change(Ya s(strlit "m")a)in A;unfold Ya in M,A;rewrite M in A;injection A as<-;lia.
- change(Ya s(strlit "n")a)in A;unfold Ya in Nn,A;rewrite Nn in A;injection A as<-;lia. }
change(w2n(a-n2w 1)%w<=16);rewrite word_sub_w2n;[lia|apply WORD_LS;change(1<=w2n a);lia].
Qed.
Lemma YeS6 {F} key m n l h:1<=w2n n ->w2n n<=w2n m<=16 ->@YcsT F key m n l h QaAA.count_expr.
Proof.
intros Pos MN s w(_&M&Nn&_)E;change(eval s(Op asm.Add[Op asm.Sub[Var Local(strlit "m");Var Local(strlit "n")];panLang.Const(n2w 1)])=Some(ValWord w))in E;cbn[eval extra.OPT_MMAP]in E;rewrite M,Nn in E.
change(Some(ValWord((m-n)+(n2w 1+n2w 0))%w)=Some(ValWord w))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
rewrite count_value;[lia|lia|change(w2n m+1<18446744073709551616);lia].
Qed.
Section Control.
Context {F:Type}(key:mlstring)(m n:word 64).
Local Abbreviation St:=(YcsI(F:=F)key m n).
Local Abbreviation Aud:=(YcsM(F:=F)key m n).
Lemma YeS7 g b l h:w2n m<=16 ->w2n n<=16 ->h<=16 ->ordinary_with_bytes b=true ->Aud b(fst(YeS2 key g))(snd(YeS2 key g)) ->Aud(While g b)l h.
Proof.
intros M N Cap O B;apply YcsP;refine(Yck4(While g b) (St 0 16)(St 0 16)(St 0 16)(St l h)(St 0 16)_ _ _);[intros s P;exact(YcsN key m n l h s Cap P)|intros;assumption|].
eapply Yck8 with(T:=St(fst(YeS2 key g))(snd(YeS2 key g)));[|exact O|].
- intros s w H G Nz;pose proof(YeS3 s key m n 0 16 g w M N(N.le_refl _)H G Nz)as On.
destruct(YeS2 key g)as[lo hi];cbn[fst snd]in*;destruct On as(C&Mm&Nn&Bounds).
split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros a A;destruct(Bounds a A);lia.
- refine(Yck4 b _ _ _ _ _ _ _ B);[intros;assumption|].
intros s Q;apply(YcsO key m n b(fst(YeS2 key g))(snd(YeS2 key g))s);[|exact Q].
unfold YeS2;destruct g;try reflexivity;destruct c;try reflexivity;destruct g1;try reflexivity;destruct g2;try reflexivity;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;cbn;lia.
Qed.
End Control.
Ltac wide_divider_assignment:=first[apply YcsU|apply YeS4;[left;reflexivity|lia|lia] |apply YeS4;[right;reflexivity|lia|lia] |apply YeS5;first[solve[left;split;[reflexivity|split;closed_nat_range]]|solve[right;left;split;[reflexivity|lia]]|solve[right;right;split;[reflexivity|lia]]] |apply YcsX;closed_nat_range|apply YeS6;lia].
Ltac wide_divider_audit_step:=first[solve[apply YcsR;vm_compute;reflexivity] |apply counter_store;closed_nat_range|apply Ycse;[discriminate|discriminate|wide_divider_assignment] |apply YcsS;[closed_nat_range| |] |apply Ycsg;[closed_nat_range| |] |apply YeS7;[lia|lia|closed_nat_range|vm_compute;reflexivity|] |apply Ycsf;[discriminate|discriminate|closed_nat_range|wide_divider_assignment|] |apply Ycsb;[discriminate|discriminate|discriminate|closed_nat_range|] |apply Ycsc;[discriminate|discriminate|discriminate|closed_nat_range|reflexivity|]].
Theorem YeS8 {F} m n:2<=w2n n<=w2n m ->w2n m<=16 ->YcsM(F:=F)(strlit "i")m n(Yh guestFn_divmnu)0 16/\ YcsM(F:=F)(strlit "j")m n(Yh guestFn_divmnu)0 16.
Proof.
intros Low Cap;split;cbn[Yh guestFn_divmnu body];repeat wide_divider_audit_step.
Qed.
End Qayk.
Module QN1.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Import Parameters.
Import QQ QT QaM QaD QaY QaA QU QaP Qbb.
Import QbL QY QFt QDF QLl QaX QG QN QaXn Qaa QfI QJ8 QwZ QaXp Qa1 QKg Qac QNC QaXs QaXx QaXy QaXz Qeq Qag Qa9v Qa9w.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaXp Qayk.
Definition YeS9 {F} root(s:state 64 F)q r addr:=forall en out ret m n,reached root s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->w2n n<=8/\w2n m<=16 ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr.
Theorem YeSA {F}(s t:state 64 F)q r m n addr:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "mm")m ->Ya s(strlit "n")n ->0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->r<>addr -> (forall en out ret,reached YZD s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->evaluate(YZD,s)=(None,t) ->memory t addr=memory s addr.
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
Theorem YeSB {F}(s t:state 64 F)q r m n addr ret:mapped s ->YW1 s q r m n ->0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr -> (forall en out rv,reached division_tail s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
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
pose proof(YeSA b v q r m n addr(proj1 MapB)Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia) (fun en out rv R=>Multi en out rv(reached_trans _ _ _ _ _ _ Reach R))Divide)as D.
pose proof(YTH _(YtZ 4)Yb0A ltac:(vm_compute;reflexivity)v t _(eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB))Finish)as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
Theorem YeSC {F}(s t:state 64 F)q r m n addr ret:mapped s ->YW1 s q r m n ->0<w2n n ->w2n m<=16 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr -> (forall en out rv,reached scan_suffix s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite YaO1 in Run.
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
{ rewrite YaO1;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(YeSB g last q r m n addr ret Mg Lg(conj Pos Le)Cap ltac:(lia)Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv(reached_trans _ _ _ _ _ _ Reach R)Q Rem Mm Nn);lia||assumption.
Qed.
Theorem YeSD {F}(s t:state 64 F)q r v u m addr ret:mapped s ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "v")v ->Ya s(strlit "u")u ->Ya s(strlit "m")m ->YRx s(strlit "d") ->w2n m<=16 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->w2n v+64<=w2n addr ->YeS9 Ycre s q r addr ->evaluate(Ycre,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Q Rem V U Mm Nz Cap Qroom Rroom Vroom Multi Run.
destruct(YaE YbUF Yb05 s t ret eq_refl Run)as(a&Pack&Pair).
destruct(YcsE s a v addr(proj1 M)V Nz Vroom Pack)as(Mem&i&digit&I&Dom&Cell&Nonzero).
pose proof(Yig _ _ _ _ Pack)as La;pose proof(YI _ _ _ _ Pack M)as Ma.
assert(Va:Ya a(strlit "v")v)by(unfold Ya;rewrite La;exact V).
destruct(YcsF a t "n" "v" (panLang.Const(n2w 8))_ v(n2w 8)ret(proj1 Ma)Va eq_refl Pair)as(n&mid&z&Nbound&Mg&Positive&Nsite&Tail&End).
specialize(Positive i digit eq_refl I Dom Cell Nonzero);change(w2n n<=8)in Nbound.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en)in*end.
assert(Mb:mapped b)by(exact(path_mapped _ _ _ _ Ma Nsite)).
assert(Bm:Ya b(strlit "m")m/\Ya b(strlit "u")u)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
destruct Bm as(Bm&Bu).
destruct(YcsF b z "mm" "u" (local_arg "m")scan_suffix u m ret(proj1 Mb)Bu Bm Tail)as(mm&mid2&last&Mbound&Mg2&_&Msite&End2&Ez).
lazymatch type of End2 with evaluate(_,?en)=_=>set(c:=en)in*end.
assert(MapC:mapped c)by(exact(path_mapped _ _ _ _ Mb Msite)).
assert(Lc:YW1 c q r mm n)by(unfold YW1,c,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,La;auto).
assert(Reach:reached Ycre s scan_suffix c)by(eapply reached_trans;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]|exact Nsite]|exact Msite]).
rewrite End,Ez,(YeSC c last q r mm n addr ret MapC Lc ltac:(lia)ltac:(lia)Qroom Rroom).
- change(memory mid2 addr=memory s addr);rewrite(f_equal fst Mg2:memory mid2=memory b);change(memory mid addr=memory s addr);rewrite(f_equal fst Mg:memory mid=memory a);exact Mem.
- intros en out rv R Qe Re Me Ne B;exact(Multi en out rv mm n(reached_trans _ _ _ _ _ _ Reach R)Qe Re Me Ne B ltac:(split;lia)).
- exact End2.
Qed.
Theorem YeSE {F}(s:state 64 F)ws addr:mapped s ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->w2n ws+640<=w2n addr ->YeS9 QFt.scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr.
Proof.
intros M W Room en out ret m n At Q R Mm Nn Length(Ncap&Cap)Run.
set(div:=Yh guestFn_divmnu)in*.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
assert(Stable:keeps_key Yib YLZ div=true)by reflexivity.
assert(We:FLOOKUP(globals en)Yib=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _ workspace_table_checked QFt.scan_body s div en(proj1 M)eq_refl At));exact W. }
pose proof(Ycst s en(proj1 M)At)as Fresh.
assert(Free:forall key,List.In key(map strlit["i";"j";"un";"vn"]) ->forall cap,Ycso en key cap).
{ intros key In bound w H;unfold Ya in H;rewrite(Fresh _ In)in H;discriminate. }
assert(Ptrs:forall key off,((key=strlit "q" /\off=216) \/(key=strlit "r" /\off=352) \/(key=strlit "un" /\off=0) \/(key=strlit "vn" /\off=144)) ->forall a e u,reached div en(panLang.Store a e)u ->Ycso u key(w2n ws+off)).
{ intros key off Choices;apply(Ycsq en div ws key off C We Stable).
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];vm_compute;reflexivity.
- destruct Choices as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
+intros w H;unfold Ya in Q,H;rewrite Q in H;injection H as<-;rewrite Yo by(pose proof(w2n_lt addr);lia);lia.
+intros w H;unfold Ya in R,H;rewrite R in H;injection H as<-;rewrite Yo by(pose proof(w2n_lt addr);lia);lia.
+apply Free;simpl;auto.
+apply Free;simpl;auto. }
destruct(YeS8(F:=F)m n Length Cap)as(I&J).
assert(Idx:forall k,k=strlit "i" \/k=strlit "j" ->forall a e u,reached div en(panLang.Store a e)u ->YcsI k m n 0 16 u).
{ intros k K;assert(S:YcsI k m n 0 16 en).
{ split;[exact C|split;[exact Mm|split;[exact Nn|]]];intros w H;split;[lia|apply(Free k ltac:(destruct K as[->| ->];simpl;auto)16 w H)]. }
destruct K as[->| ->];[exact(fun a e u=>proj2 I en u a e S)|exact(fun a e u=>proj2 J en u a e S)]. }
apply(YbRc en out(w2n ws)addr(Some(panSem.Return ret))C Room);[|exact Run].
intros pat e u dst Member Site Dest key b w Bound H.
destruct(Idx _(or_introl eq_refl)_ _ _ Site)as(_&Mu&Nu&Ui).
unfold YbRQ,YbRO in Bound.
destruct(decide(key=strlit "q"))as[->|Nq];[injection Bound as<-;exact(Ptrs _ _(or_introl(conj eq_refl eq_refl))_ _ _ Site w H)|].
destruct(decide(key=strlit "r"))as[->|Nr];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_introl(conj eq_refl eq_refl)))_ _ _ Site w H)|].
destruct(decide(key=strlit "vn"))as[->|Nv];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "un"))as[->|Nu0];[injection Bound as<-;exact(Ptrs _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))_ _ _ Site w H)|].
destruct(decide(key=strlit "n"))as[->|Nn0];[injection Bound as<-;unfold Ya in H,Nu;rewrite Nu in H;injection H as<-;cbn[YbRP fst snd];lia|].
cbn[List.existsb]in Bound.
destruct(bool_decide(key=strlit "i"))eqn:Ki;[apply bool_decide_spec in Ki;subst key;injection Bound as<-;exact(proj2(Ui _ H))|].
destruct(bool_decide(key=strlit "j"))eqn:Kj;[apply bool_decide_spec in Kj;subst key;injection Bound as<-;exact(proj2(proj2(proj2(proj2(Idx _(or_intror eq_refl)_ _ _ Site)))_ H))|].
destruct(bool_decide(key=strlit "m"))eqn:Km;[apply bool_decide_spec in Km;subst key;injection Bound as<-;unfold Ya in H,Mu;rewrite Mu in H;injection H as<-;cbn[YbRP fst snd];lia|discriminate Bound].
Qed.
Theorem YeSF {F}(s t:state 64 F)ws u m addr ret:mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "u")u ->Ya s(strlit "m")m ->YRx s(strlit "d") ->w2n m<=16 ->w2n ws+640<=w2n addr ->YeS9 scan_body s(ws+n2w 216)%w(ws+n2w 352)%w addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M W U Mm(j&limb&J&Read&Nz)Cap Room Multi E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(q&z&Q&T1& ->).
change(eval s(Ycrf 216)=Some q)in Q;rewrite(Ycrg s ws 216 W)in Q;injection Q as<-.
destruct(returned_decl _ _ _ _ _ _ _ T1)as(r&z2&Rr&T2& ->).
lazymatch type of Rr with eval ?st _=_=>change(eval st(Ycrf 352)=Some r)in Rr;rewrite(Ycrg st ws 352 W)in Rr end;injection Rr as<-.
destruct(returned_decl _ _ _ _ _ _ _ T2)as(v&z3&Pv&T3& ->).
lazymatch type of Pv with eval ?st _=_=>change(eval st(Ycrf 560)=Some v)in Pv;rewrite(Ycrg st ws 560 W)in Pv end;injection Pv as<-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Reach:reached scan_body s Ycre h).
{ unfold h;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;[exact(Ycrg s ws 216 W)|reflexivity]]|apply dec_run;[exact(Ycrg _ ws 352 W)|reflexivity]]|apply dec_run;[exact(Ycrg _ ws 560 W)|reflexivity]]. }
assert(Slots:Ya h(strlit "q")(ws+n2w 216)%w/\Ya h(strlit "r")(ws+n2w 352)%w/\Ya h(strlit "v")(ws+n2w 560)%w/\Ya h(strlit "u")u/\Ya h(strlit "m")m/\FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals s)(strlit "d"))by(unfold h,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 7).
destruct Slots as(Qh&Rh&Vh&Uh&Mh&D).
assert(Nh:YRx h(strlit "d"))by(exists j,limb;split;[exact J|split;[cbn[eval]in Read|- *;rewrite D;exact Read|exact Nz]]).
pose proof(w2n_lt addr)as Fit.
eapply(YeSD h z3 _ _ _ _ _ addr ret M Qh Rh Vh Uh Mh Nh Cap);try solve[rewrite Yo by lia;lia].
- intros en out rv mm n R;apply(Multi en out rv mm n(reached_trans _ _ _ _ _ _ Reach R)).
- exact T3.
Qed.
Corollary YeSG {F}(s t:state 64 F)ws u m addr ret:mapped s ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "u")u ->Ya s(strlit "m")m ->YRx s(strlit "d") ->w2n m<=16 ->w2n ws+640<=w2n addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Ws U Len D Cap Room Run;apply(YeSF s t ws u m addr ret M Ws U Len D Cap Room); [exact(YeSE s ws addr M Ws Room)|exact Run].
Qed.
End QN1.
Module Q6V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QaUz Qc4 Qmt Qsq Qak QaX QbH QcC Qc9 QbL QJ QG Qac QQ QN QT Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition YeSH(p:prog 64):=match p with|Seq(Store _(RField 0(Var Local k)))(Seq(Store _(RField 1(Var Local j)))_)=>bool_decide(k=strlit "enc") &&bool_decide(j=strlit "enc") |_=>false end.
Example encoder_record_route:unique_route[seq_second;seq_second;binding_tail]YeSH Yaf Yche.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeSI {F}(s t:state 64 F)base stop hp:YchX s base stop hp ->evaluate(YbEL,s)=(None,t) ->YchX t base stop hp.
Proof.
intros R Write;unfold YbEL in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(eval s _)as[idx|]in Write;[|discriminate Write];destruct(is_valid_value _ _ _ _)in Write;[injection Write as<-|discriminate Write].
pose proof R as(_&Ptr&_&Limit&_).
apply(YchY s _ _ _ hp hp R eq_refl);[cbn[set_kvar set_global set_globals globals];try rewrite FLOOKUP_UPDATE;reflexivity|unfold Yn;cbn[set_kvar set_global set_globals globals];try rewrite FLOOKUP_UPDATE;exact Ptr|lia|intros;reflexivity].
Qed.
Lemma YeSJ {F} mark k f args b(s u:state 64 F):unique_route[binding_tail]mark(DecCall k(Comb[One;One])f args b)b ->code s=Yi ->child_run(DecCall k(Comb[One;One])f args b)s b u ->exists bytes len,FLOOKUP(locals u)k=Some(panSem.RStruct[ValWord bytes;ValWord len]).
Proof.
intros(((Decl&_) &_) &Tail)C Edge;inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yb31(YJ9[]mark)Ymt Decl _ _ _ _ _ _ C E(YbRB _ _ _ _ Tail))as Bad;discriminate Bad end.
- match goal with Sh:shape_of ?v=Comb[One;One] |- _=>destruct(QbL.YIh v Sh)as(bytes&len& ->)end.
exists bytes,len;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Theorem YeSK {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yche u -> (exists base stop hp,YchX u base stop hp) /\exists bytes len,FLOOKUP(locals u)(strlit "enc")=Some(panSem.RStruct[ValWord bytes;ValWord len]).
Proof.
intros Map Base Site.
destruct(YeW _ _ _ _ start u encoder_record_route(proj1 Map)Site)as(s&Tx&q&z& [= <-] &E1&q2&enc& [= <-] &E2&q3&out_& [= <-] &E3&_& <-).
assert(First:evaluate(YbEK,s)=(None,z))by(inversion E1;subst;assumption).
assert(Index:evaluate(YbEL,z)=(None,enc))by(inversion E2;subst;assumption).
assert(FreshAt:reached QG.entry_call start fresh_tx_call s)by(eapply reached_child;[exact Tx|rewrite YavI;apply seq_left_run]).
destruct(YcQ6 start s z Map Base FreshAt First)as(base&stop&Ts&Ptr&Al&R&Rows).
assert(Init:YchX z base stop stop)by(split;[exact Ts|split;[exact Ptr|split;[lia|split;[lia|exact Rows]]]]).
pose proof(YeSI z enc _ _ _ Init Index)as Ready.
assert(Me:mapped enc)by(exact(YI _ _ _ _ Index(YI _ _ _ _ First(path_mapped _ _ _ _ Map Tx)))).
split;[|exact(YeSJ YeSH _ _ _ _ enc out_(proj2(proj2 encoder_record_route)) (proj1 Me)E3)].
destruct(Yl0[]YeSH _ _ _ _ _ Yche enc out_(proj2(proj2 encoder_record_route)) (proj1 Me)E3)as(pc&ls&rt&v&last& (vs&A&L&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(Yh guestFn_encode_transaction,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
destruct(YchZ(set_locals ls(dec_clock enc))last base stop stop v Me Ready Run)as(next&Keep).
exists base,stop,next;exact Keep.
Qed.
End Q6V.
Module QE3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QaM QaX QJ QN QT.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition YeSL(p:prog 64):=match p with DecCall k _ f _(Seq(panLang.Call _ h _)_)=>bool_decide(k=strlit "sender")&&bool_decide(f=strlit "alloc")&&bool_decide(h=strlit "recover_sender_with_chain_id")|_=>false end.
End QE3.
Module QI0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qx8 QaM QaX QJ QN QT.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Definition YeSM(p:prog 64):=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "recover_sender_with_chain_id")|_=>false end.
Example recovery_sender_route:unique_route[binding_tail]YeSM YEf sender_body.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QI0.
Module QID.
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
Import QG QJ Qav Qbp QQ QlY QlJ QaX QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY Qeq QlG Qd1 Qcb Qvj QaS Qfj Qaq Qpa QY.
Definition before_digit_output_calls(f:funname):=YHP f||bool_decide(f=strlit "u256_ws_init").
Example digit_output_init_exclusion:forallb(YaF Yim before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeSN {F} a b(s dest:state 64 F)p:code s=Yi ->Yim(Seq a b)=false ->excludes_site Yim before_digit_output_calls a=true ->Yim p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _ digit_output_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YeSO {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yib=Some(ValWord(n2w 0)) ->Yim p=true ->reached QG.entry_call s p u ->exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)Yib=Some(ValWord ws)) /\YaK(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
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
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(YeSN(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(YeSN(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(YeSN Ybf7 _ e u p Ce eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y05,a)=(None,e))by(unfold Y05;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(YbfB _ _ None Ma(Yy4 entry a M Base Mem)Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yib=Some(ValWord(n2w 0))).
{ rewrite(YbfC Y05 _ _(proj1 Ma)eq_refl Before), (YbfC YgB entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybf9 e f ws Ce H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split;[intros q t R;exact(Stable q t(reached_trans _ _ _ _ _ _ T6 R))|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed&_).
refine(YnQ after_workspace f(w2n ws+640)Cf _ Yim(proj2 output_record_floor_checks)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yab ws(n2w 640));auto)p u T6 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QID.
Module QI1.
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
Import QT QJ Qaf Qf9 Qw7 Qvn Qeg.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import QQ Qac QaP QU QN1 QKg QFt QrL Qaa Qvn Qaf Qf9 Qw7.
Definition YeSP:=Yh guestFn_fn_mul.
Definition YeSQ(f:funname):=bool_decide(f=strlit "u256_to_digits") ||(bool_decide(f=strlit "digits_divmod")||bool_decide(f=strlit "trap_with")).
Example scalar_product_writers_checked:effect_body YcTG(fun _ _=>false)(returning_tree YeSQ 12)YeSP=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeSR {F}(en:state 64 F) (ws:word64):= (forall u,reached YeSP en(Yh guestFn_u256_to_digits)u ->exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640) /\ (forall u,reached YeSP en QFt.scan_body u ->exists buf m,FLOOKUP(globals u)(strlit "u256_ws")=Some(ValWord ws) /\Ya u(strlit "u")buf/\Ya u(strlit "m")m/\ YRx u(strlit "d") /\w2n m<=16).
Theorem YeSS {F}(en z:state 64 F)ws a rv:mapped en ->w2n ws+640<=w2n a ->YeSR en ws ->evaluate(YeSP,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Bound(Pack&Dig)Run.
assert(Front:Ybki YeSP en a YeSQ).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(Pack _ At)as(p&Ptr&Fit).
apply(Yaek _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(Yaeg u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(Dig _ At)as(buf&m&W&U&L&N&Cap).
exact(YeSG u t ws buf m a v(path_mapped _ _ _ _ M At)W U L N Cap Bound Body). }
exact(Ybkk _ en a(proj1 M)YcTG(fun _ _=>false) (returning_tree YeSQ 12)(YcTI _ _ en a(proj1 M)Front 12)(YcTH _ en a)ltac:(intros;discriminate)_ scalar_product_writers_checked _ _ _(reached_root _ _)Run Logic.I).
Qed.
End QI1.
Module Qayl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QdL.
Open Scope N_scope.
Import QaO.
Fixpoint tail_framed key(p:prog 64) :bool:=match p with|Assign Local name _=>negb(bool_decide(key=name)) |Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>tail_framed key b|Seq a b|If _ a b=>tail_framed key a&&tail_framed key b|Call None _ _=>true|Call(Some(None,None))_ _=>true|Call(Some(Some(Local,name),None))_ _=>negb(bool_decide(key=name)) |panLang.Return _|Raise _ _|panLang.Skip|Store _ _|StoreByte _ _|Assign Global _ _=>true|_=>false end.
Lemma YeST {F} key p:tail_framed key p=true -> @Ya7S F key p.
Proof.
induction p;intro C;try discriminate C;try solve[apply Ya7T,IHp,C].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7U key m st u);[exact(IHp C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct v;[|reflexivity];cbn[tail_framed]in C;cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[tail_framed]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
- destruct(eval st e)as[[[w]|xs|nm xs]|],(eval st e0);try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as<- <-;reflexivity.
- destruct(eval st e)as[[[a]| |]|],(eval st e0)as[[[b]| |]|];try solve[injection E as<- <-;reflexivity].
destruct(mem_store_byte _ _ _ _ _);injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IHp1 A _ _ _ U ok).
+rewrite(IHp2 B _ _ _ E ok);exact(IHp1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IHp1 A _ _ _ E ok)|exact(IHp2 B _ _ _ E ok)].
- destruct o as[[[[kind name]|][handler|]]|];try destruct kind;try discriminate C.
all:destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction];destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E;destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as<- <-;contradiction];destruct(negb _);[injection E as<- <-;contradiction|].
+destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-.
cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[cbn[tail_framed]in C;match type of C with context[bool_decide ?P]=>assert(T:bool_decide P=true)by(apply bool_decide_spec;reflexivity);rewrite T in C end;discriminate C|reflexivity].
+injection E as<- <-;reflexivity.
+injection E as<- <-;contradiction.
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(Ya7U key m st u);[exact(IHp C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
End Qayl.
Module Qaym.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhQ QbL QaM QaX QbH Qayl.
Fixpoint branch_slot_route(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_first::rest,Seq a b=>tail_framed key a&&branch_slot_route key rest a|conditional_yes::rest,If _ a _=>true&&branch_slot_route key rest a|conditional_no::rest,If _ _ b=>true&&branch_slot_route key rest b|seq_second::rest,Seq a b=>tail_framed key a&&branch_slot_route key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&branch_slot_route key rest b|_,_=>false end.
Theorem YeSU {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->branch_slot_route key ds p=true ->code s=Yi ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(YfB _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;first[apply andb_true_iff in Frame as(Safe&Next)|rename Frame into Next];rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];eapply(YeST _ _ Safe);[eassumption|exact Logic.I].
+inversion Edge;subst;[reflexivity|];eapply(YeST _ _ Safe);[eassumption|exact Logic.I].
+inversion Edge;reflexivity.
+inversion Edge;reflexivity.
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y4M;exact Safe.
+destruct(Yl0 _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y4M;exact Safe.
Qed.
End Qaym.
Module QNy.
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
Import Qaf.
Import ProtectedGlobal.
Import QbL Qaym QKg.
Definition YeSV:=Yh guestFn_u256_mulmod.
Definition YeSW:=match YeSV with Seq g _=>g|_=>panLang.Skip end.
Definition YeSX i:exp 64:=RField i(Var Local(strlit "m")).
Lemma YeSY {F}(s t:state 64 F):evaluate(YeSW,s)=(None,t) ->YRx s(strlit "m").
Proof.
change YeSW with(If(Cmp asm.Equal(Op asm.Or[YeSX 0;YeSX 1;YeSX 2;YeSX 3])(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip).
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
destruct(eval s(YeSX 0))as[a|]eqn:A;[|discriminate E].
destruct(eval s(YeSX 1))as[b|]eqn:B;[|discriminate E].
destruct(eval s(YeSX 2))as[c|]eqn:C;[|discriminate E].
destruct(eval s(YeSX 3))as[d|]eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0))as[->|X];[|exists 0,x;split;[lia|auto]].
destruct(decide(y=n2w 0))as[->|Y];[|exists 1,y;split;[lia|auto]].
destruct(decide(z=n2w 0))as[->|Z];[|exists 2,z;split;[lia|auto]].
destruct(decide(w=n2w 0))as[->|W];[|exists 3,w;split;[lia|auto]].
change(evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;lazymatch type of E with context[eval ?st ?ex]=>destruct(eval st ex)end;[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
Definition YeSZ(n:N):prog 64:=panLang.Call None(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const(n2w n);Var Local(strlit "m")].
Definition YeSa(n:N)(p:prog 64):=match p with|panLang.Call None f[_;panLang.Const w;Var Local k]=>bool_decide(f=strlit "digits_divmod" /\w=n2w n/\k=strlit "m")|_=>false end.
Definition YeSb(short:bool):=[seq_second;declaration_tail]++if short then[seq_first;conditional_yes;binding_tail;seq_second;seq_second]else[seq_second;binding_tail;seq_second;seq_second].
Example product_tail_routes short:let n:=if short:bool then 4 else 16 in unique_route(YeSb short)(YeSa n)YeSV(YeSZ n) /\branch_slot_route(strlit "m")(YeSb short)YeSV=true.
Proof. destruct short;vm_compute;repeat split;reflexivity. Qed.
Theorem YeSc {F} short(start s:state 64 F):code start=Yi ->reached QG.entry_call start(YeSZ(if short:bool then 4 else 16))s ->YRx s(strlit "m").
Proof.
intros C At;destruct(product_tail_routes short)as(U&Slot).
destruct(YeW _ _ _ _ _ _ U C At)as(v&V&Path).
pose proof(YeSU _ _ _ _ _ _ _ U Slot(YJ _ _ C _ _ V)Path)as Same.
destruct Path as(q&u& [= <-] &Edge&_).
assert(Selected:evaluate(YeSW,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(YeSY _ _ Selected)as(j&x&J&D&X).
exists j,x;split;[exact J|split;[cbn[eval]in D|- *;rewrite Same;exact D|exact X]].
Qed.
End QNy.
Module QIJ.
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
Import QG QJ QaX QbH QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qag Qaf.
Import ProtectedGlobal.
Import QbL Qeq Qaym QNy Qbx QLl.
Inductive pack_variant:=short_product|low_product|high_product.
Definition YeSd:=match YeSV with Seq _ b=>b|_=>panLang.Skip end.
Definition YeSe:=match YeSd with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition YeSf k:=match k with|short_product=>[seq_first;conditional_yes;binding_tail;seq_second;seq_first] |low_product=>[seq_second;binding_tail;seq_first] |high_product=>[seq_second;binding_tail;seq_second;seq_first]end.
Fixpoint lexical_at ds p:=match ds with[]=>p|d::rest=>match descend d p with Some b=>lexical_at rest b|None=>panLang.Skip end end.
Definition YeSg k:=lexical_at(YeSf k)YeSe.
Definition YeSh k(p:prog 64):=match p with|panLang.Call(Some(None,None))f[_;panLang.RStruct(RField i(Var Local x)::_)]=>bool_decide(f=strlit "u256_to_digits" /\ x=strlit(match k with short_product=>"p"|_=>"f" end) /\i=match k with high_product=>4|_=>0 end) |_=>false end.
Example product_pack_routes k:unique_route(declaration_tail::YeSf k)(YeSh k)YeSd(YeSg k) /\ branch_slot_route(strlit "u")(YeSf k)YeSe=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YeSi {F} k(start s:state 64 F)ws:code start=Yi ->reached QG.entry_call start(YeSg k)s ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->Ya s(strlit "u")(ws+n2w 424)%w.
Proof.
intros C At W;destruct(product_pack_routes k)as(U&Slot).
destruct(YeW _ _ _ _ _ _ U C At)as(v&V&Way).
pose proof(YJ _ _ C _ _ V)as Cv;pose proof(YdH _ _ _ _ _ Way)as R.
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _ Cv(eq_refl:keeps_key Yib YLZ YeSd=true)R))in W.
destruct Way as(q&u&D&Edge&Steps);change(Some YeSe=Some q)in D;injection D as<-.
pose proof(YeSU _ _ _ _ _ _ _(proj2 U)Slot(YfB _ _ _ _ Cv Edge)Steps)as Same.
unfold Ya;rewrite Same;inversion Edge;subst.
match goal with A:eval ?st ?e=Some ?val|-_=>change(eval st(Ycrf 424)=Some val)in A;rewrite(Ycrg st ws 424 W)in A;injection A as<- end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QIJ.
Module QN2.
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
Import Qaf QY.
Import ProtectedGlobal.
Import QI1 QM1 QcC QFt QbL QNy QLD QKg Qaq QaW.
Definition YeSj f:=existsb(fun k=>bool_decide(f=strlit k))["digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fn_mul";"mul64x64";"nlz32";"trap_with";"u256_divmod";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_to_digits";"udivmod"].
Definition YeSk(p:prog 64):=Ycs0 p||(YeSa 4 p||YeSa 16 p).
Definition YeSl(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")&&negb(YeSk p)|_=>false end.
Example scalar_divisor_catalogue:forallb(YaF YeSl YeSj)(functions guestAst)=true/\ excludes_site YeSl YeSj YeSP=true/\ YeM(YeSa 4)QG.entry_call=[YeSZ 4] /\ YeM(YeSa 16)QG.entry_call=[YeSZ 16].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeSm tab(body:prog 64)inp(m:word64)d pc ls rt:FLOOKUP tab(strlit "digits_divmod")=Some(Yb0D,(body,Comb[One;One;One;One])) ->lookup_code tab(strlit "digits_divmod")[inp;ValWord m;d]=Some(pc,(ls,rt)) ->FLOOKUP ls(strlit "d")=Some d.
Proof. intros Fn L;unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate];reflexivity. Qed.
Lemma YeSn {F}(st:state 64 F)key n pc ls rt:code st=Yi ->QJ.entry_call st(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const(n2w n);Var Local key]pc ls rt ->YRx st key ->YRx(set_locals ls(dec_clock st))(strlit "d").
Proof.
intros C(vs&Args&Look&_) (j&x&J&Read&Nz).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals st)(strlit "u"));[|discriminate].
destruct(FLOOKUP(locals st)key)as[d|]eqn:D;[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(Yb0D,(QFt.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(YeSm _ _ _ _ _ _ _ _ Fn Look)as Den.
exists j,x;split;[exact J|split;[|exact Nz]];cbn[eval]in Read|- *;rewrite D in Read;cbn[set_locals locals];rewrite Den;exact Read.
Qed.
Theorem YeSo {F}(start en u:state 64 F):code start=Yi ->reached QG.entry_call start YeSP en ->reached YeSP en QFt.scan_body u ->YRx u(strlit "d").
Proof.
intros C Root R;pose proof(YJ _ _ C _ _ Root)as Ce;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA false)(fun _=>false)(fun f=>bool_decide(f=Y7I false))Decls Parents _ en u _ Ce(eq_refl:excludes_site(Yip(YctA false)(fun _=>false))(fun _=>true)YeSP=true)eq_refl R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_divisor_catalogue as(All&Safe&Four&Wide);pose proof(YaU _ _ All _ _ _ _ Ce Safe At)as Good.
assert(Sel:YeSk p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with YeSl ?q=false=>change(negb(YeSk q)=false)in Good end;now apply negb_false_iff in Good. }
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc3 _ _ _ _ _ C Full Pk)as I;rewrite(proj2(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[]].
change(strlit "digits_divmod"=Y7I false/\ Yb0F=args)in Call;destruct Call as[_<-].
exact(YeSn st(strlit "b")8 _ _ _(YJ _ _ C _ _ Full)Entry(Ycs1 _ _ C Full)).
- apply orb_true_iff in P as[P|P];pose proof(Yc3 _ _ _ _ _ C Full P)as I;[rewrite Four in I|rewrite Wide in I];destruct I as[<-|[]];destruct Call as[_<-];[exact(YeSn st(strlit "m")4 _ _ _(YJ _ _ C _ _ Full)Entry(YeSc true _ _ C Full))|exact(YeSn st(strlit "m")16 _ _ _(YJ _ _ C _ _ Full)Entry(YeSc false _ _ C Full))].
Qed.
End QN2.
Module QN3.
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
Import QJ Qav QQ QaX QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qeq Qaq Qag Qaf.
Import ProtectedGlobal.
Import QI1 QM1 QcC QFt QbL.
Definition YeSp(args:list(exp 64)):=match args with|[_;panLang.Const w;_]=>w2n w<=?16|_=>false end.
Definition YeSq(p:prog 64):=match p with|panLang.Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "digits_divmod") &&negb(YeSp args) |_=>false end.
Example digit_counts_checked:forallb(YaF YeSq(fun _=>true))(functions guestAst)=true/\ excludes_site YeSq(fun _=>true)YeSP=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeSr {F}(s:state 64 F)args vs:YeSp args=true ->OPT_MMAP(eval s)args=Some vs ->exists inp m d,vs=[inp;ValWord m;d] /\ w2n m<=16.
Proof.
destruct args as[|a[|b[|d[|x rest]]]];try discriminate;destruct b;try discriminate.
cbn[YeSp OPT_MMAP eval];intros Cap V;apply N.leb_le in Cap.
destruct(eval s a),(eval s d);try discriminate;injection V as<-;eauto.
Qed.
Lemma YeSs tab(body:prog 64)inp(m:word64)d pc ls rt:FLOOKUP tab(strlit "digits_divmod")=Some(Yb0D,(body,Comb[One;One;One;One])) ->lookup_code tab(strlit "digits_divmod")[inp;ValWord m;d]=Some(pc,(ls,rt)) ->exists buf,FLOOKUP ls(strlit "u")=Some(ValWord buf) /\FLOOKUP ls(strlit "m")=Some(ValWord m).
Proof.
intros Fn L;unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool eqn:Sh;[injection L as<- <- <-|discriminate].
apply andb_true_iff in Sh as(_&Rel);apply bool_decide_spec in Rel;inversion Rel as[|a x aa xx Shape Rest];subst.
destruct(YfD inp(eq_sym Shape))as[buf ->]. exists buf;split;reflexivity.
Qed.
Theorem YeSt {F}(en u:state 64 F):code en=Yi ->reached YeSP en QFt.scan_body u ->exists buf m,Ya u(strlit "u")buf/\Ya u(strlit "m")m/\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA false)(fun _=>false)(fun f=>bool_decide(f=Y7I false))Decls Parents _ en u _ C(eq_refl:excludes_site(Yip(YctA false)(fun _=>false))(fun _=>true)YeSP=true)eq_refl R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call& (vs&Args&Lookup&_) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All&Root);pose proof(YaU _ _ All _ _ _ _ C Root At)as Good.
assert(Count:YeSp args=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];change(negb(YeSp args)=false)in Good;now apply negb_false_iff in Good. }
destruct(YeSr st args vs Count Args)as(inp&m&d& -> &Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(Yb0D,(QFt.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YJ _ _ C _ _ At)in Lookup.
destruct(YeSs _ _ _ _ _ _ _ _ Fn Lookup)as(buf&U&L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Import Qeq QKg.
Theorem YeSu {F}(en z:state 64 F)ws a rv:mapped en ->FLOOKUP(globals en)Yib=Some(ValWord ws) ->w2n ws+640<=w2n a -> (forall u,reached YeSP en(Yh guestFn_u256_to_digits)u ->exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640) -> (forall u,reached YeSP en QFt.scan_body u ->YRx u(strlit "d")) ->evaluate(YeSP,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M W Room Pack Nonzero Run;apply(YeSS en z ws a rv M Room);[split;[exact Pack|]|exact Run].
intros u R;destruct(YeSt en u(proj1 M)R)as(buf&m&U&L&Cap).
exists buf,m;split;[|exact(conj U(conj L(conj(Nonzero u R)Cap)))].
change(FLOOKUP(globals u)Yib=Some(ValWord ws)).
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(proj1 M) (eq_refl:keeps_key Yib YLZ YeSP=true)R));exact W.
Qed.
End QN3.
Module QJs.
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
Import QG QJ Qav QQ QaX QU QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qag Qaf QY.
Import ProtectedGlobal.
Import QI1 QM1 QcC QbL Qaq QaW QIJ QN2 QNl Qeq QN3 QDF Qaa.
Definition YeSv(p:prog 64):=Yct5 p||existsb(fun k=>YeSh k p)[short_product;low_product;high_product].
Definition YeSw(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_digits")&&negb(YeSv p)|_=>false end.
Example scalar_pack_catalogue:forallb(YaF YeSw YeSj)(functions guestAst)=true/\ excludes_site YeSw YeSj YeSP=true/\ (forall k,YeM(YeSh k)QG.entry_call=[YeSg k]).
Proof. split;[vm_compute;reflexivity|split;[reflexivity|intros[];vm_compute;reflexivity]]. Qed.
Lemma YeSx {F}(s:state 64 F)e f p pc ls rt:code s=Yi ->QJ.entry_call s(strlit "u256_to_digits")[e;f]pc ls rt ->eval s e=Some(ValWord p) ->Ya(set_locals ls(dec_clock s))(strlit "p")p.
Proof.
intros C(vs&A&L&_)E;cbn[OPT_MMAP]in A;rewrite E in A;destruct(eval s f);[injection A as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "u256_to_digits")=Some([(strlit "p",One);(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_to_digits,One)))by(vm_compute;reflexivity).
rewrite C in L;destruct(YcrV _ _ _ _ D _ _ _ _ L)as(_& ->);reflexivity.
Qed.
Lemma YeSy {F}num(start st:state 64 F)args ls rt ws:code start=Yi ->reached QG.entry_call start(Ycsz num)st ->FLOOKUP(globals st)Yib=Some(ValWord ws) ->YN(Ycsz num)(Y7I true)args ->QJ.entry_call st(Y7I true)args(Yct9 true)ls rt ->w2n ws+640<dimword 64 ->exists p,Ya(set_locals ls(dec_clock st))(strlit "p")p/\w2n p+64<=w2n ws+640.
Proof.
intros C At W[_<-]Ent Fit;pose proof(Yct3 num start st ws C At W)as Ptr.
exists(ws+n2w(Ycsy num))%w;split;[eapply YeSx;[exact(YJ _ _ C _ _ At)|exact Ent|exact Ptr]|].
destruct num;rewrite Yo by(cbn[Ycsy];lia);cbn[Ycsy];lia.
Qed.
Lemma YeSz {F}k(start st:state 64 F)args ls rt ws:code start=Yi ->reached QG.entry_call start(YeSg k)st ->FLOOKUP(globals st)Yib=Some(ValWord ws) ->YN(YeSg k)(Y7I true)args ->QJ.entry_call st(Y7I true)args(Yct9 true)ls rt ->w2n ws+640<dimword 64 ->exists p,Ya(set_locals ls(dec_clock st))(strlit "p")p/\w2n p+64<=w2n ws+640.
Proof.
intros C At W Call Ent Fit;pose proof(YeSi k start st ws C At W)as Ptr.
destruct k;destruct Call as[_<-].
1,2:exists(ws+n2w 424)%w;split;[eapply YeSx;[exact(YJ _ _ C _ _ At)|exact Ent|exact Ptr]|rewrite Yo by lia;lia].
exists((ws+n2w 424)+n2w 64)%w;split;[|rewrite !Yo by(rewrite ?Yo by lia;lia);lia].
eapply YeSx;[exact(YJ _ _ C _ _ At)|exact Ent|].
change(eval st(Op asm.Add[Var Local(strlit "u");panLang.Const(n2w 64)])=Some(ValWord((ws+n2w 424)+n2w 64)%w)).
cbn[eval OPT_MMAP];unfold Ya in Ptr;rewrite Ptr;reflexivity.
Qed.
Theorem YeT0 {F}(start en z:state 64 F)ws a rv:mapped start ->reached QG.entry_call start YeSP en ->FLOOKUP(globals en)Yib=Some(ValWord ws) ->w2n ws+640<=w2n a ->evaluate(YeSP,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Room Run;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as Ce.
apply(YeSu en z ws a rv Me W Room);[|intros u R;exact(YeSo start en u(proj1 M)Root R)|exact Run].
intros u R;destruct(digits_body_origin true)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA true)(fun _=>false)(fun f=>bool_decide(f=Y7I true))Decls Parents _ en u _ Ce(eq_refl:excludes_site(Yip(YctA true)(fun _=>false))(fun _=>true)YeSP=true)eq_refl R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
destruct scalar_pack_catalogue as(All&Safe&Pack);pose proof(YaU _ _ All _ _ _ _ Ce Safe At)as Good.
assert(Sel:YeSv p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];lazymatch type of Good with YeSw ?q=false=>change(negb(YeSv q)=false)in Good end;now apply negb_false_iff in Good. }
assert(Fit:w2n ws+640<dimword 64)by(pose proof(w2n_lt a);lia).
assert(Wst:FLOOKUP(globals st)Yib=Some(ValWord ws))by(rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _ Ce(eq_refl:keeps_key Yib YLZ YeSP=true)At));exact W).
apply orb_true_iff in Sel as[Pk|P].
- pose proof(Yc3 _ _ _ _ _(proj1 M)Full Pk)as I;rewrite(proj1(proj2(proj2 validation_digit_sites)))in I;destruct I as[<-|[<-|[]]]; [exact(YeSy false start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)|exact(YeSy true start st args ls rt ws(proj1 M)Full Wst Call Entry Fit)].
- apply existsb_exists in P as(k&_&P);pose proof(Yc3 _ _ _ _ _(proj1 M)Full P)as I.
rewrite(Pack k)in I;destruct I as[<-|[]];exact(YeSz k start st args ls rt ws(proj1 M)Full Wst Call Entry Fit).
Qed.
End QJs.
Module QOu.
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
Import QG QJ QaX QbH QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qag Qaf.
Import ProtectedGlobal.
Import QbL Qeq Qaym Qbx QLl QIJ.
Inductive add_site:=add_pack|add_high_one|add_high_zero.
Definition YeT1:=lexical_at[seq_second;binding_tail;declaration_tail;seq_second] (Yh guestFn_u256_addmod).
Definition YeT2:=match YeT1 with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition YeT3 k:=match k with add_pack=>[seq_first]|add_high_one=>[seq_second;seq_first]|add_high_zero=>[seq_second;seq_second;seq_first]end.
Definition YeT4 k:=lexical_at(YeT3 k)YeT2.
Definition add_mark k(p:prog 64):=match k,p with|add_pack,panLang.Call(Some(None,None))f[Var Local ptr;Var Local arg]=>bool_decide(f=strlit "u256_to_digits" /\ptr=strlit "u" /\arg=strlit "sum") |add_high_one,panLang.Store(Op asm.Add[Var Local ptr;Const off])(Const v)=>bool_decide(ptr=strlit "u" /\off=n2w 64/\v=n2w 1) |add_high_zero,panLang.Store(Op asm.Add[Var Local ptr;Const off])(Const v)=>bool_decide(ptr=strlit "u" /\off=n2w 72/\v=n2w 0) |_,_=>false end.
Example add_site_routes k:unique_route(declaration_tail::YeT3 k)(add_mark k)YeT1(YeT4 k) /\branch_slot_route(strlit "u")(YeT3 k)YeT2=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem YeT5 {F} k(start s:state 64 F)ws:code start=Yi ->reached QG.entry_call start(YeT4 k)s ->FLOOKUP(globals s)Yib=Some(ValWord ws) ->Ya s(strlit "u")(ws+n2w 424)%w.
Proof.
intros C At W;destruct(add_site_routes k)as(U&Slot).
destruct(YeW _ _ _ _ _ _ U C At)as(v&V&Way).
pose proof(YJ _ _ C _ _ V)as Cv;pose proof(YdH _ _ _ _ _ Way)as R.
rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _ Cv(eq_refl:keeps_key Yib YLZ YeT1=true)R))in W.
destruct Way as(q&u&D&Edge&Steps);change(Some YeT2=Some q)in D;injection D as<-.
pose proof(YeSU _ _ _ _ _ _ _(proj2 U)Slot(YfB _ _ _ _ Cv Edge)Steps)as Same.
unfold Ya;rewrite Same;inversion Edge;subst.
match goal with A:eval ?st ?e=Some ?val|-_=>change(eval st(Ycrf 424)=Some val)in A;rewrite(Ycrg st ws 424 W)in A;injection A as<- end.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QOu.
Module QOx.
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
Import QN QT QJ Qaf Qeg.
Import alignment.
Import QaP QG QJ QaX QU QN QT Qaf.
Import ProtectedGlobal.
Import QM1 QcC QbL.
Import Qaq QaW QIJ QNl Qeq Qaa QJs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QOu.
Definition YeT6(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Y7I true)|_=>false end.
Example six_pack_sites:YeM YeT6 QG.entry_call= [Ycsz false;Ycsz true;YeT4 add_pack;YeSg short_product;YeSg low_product;YeSg high_product].
Proof. vm_compute;reflexivity. Qed.
Theorem YeT7 {F}(start u:state 64 F)ws:code start=Yi ->reached QG.entry_call start(Yct9 true)u ->FLOOKUP(globals u)Yib=Some(ValWord ws) ->w2n ws+640<dimword 64 ->exists p,Ya u(strlit "p")p/\w2n p+64<=w2n ws+640.
Proof.
intros C R W Fit;destruct(digits_body_origin true)as(Mark&_&Decls&Parents&_).
destruct(Ygi(YctA true)(fun _=>false)(fun f=>bool_decide(f=Y7I true))Decls Parents QG.entry_call start u _ C eq_refl eq_refl R Mark)as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:YeT6 p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc3 _ _ _ _ _ C At Mk)as In;rewrite six_pack_sites in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YeSy false start st args ls rt ws C At W Call Entry Fit).
- exact(YeSy true start st args ls rt ws C At W Call Entry Fit).
- pose proof(YeT5 add_pack start st ws C At W)as Ptr;destruct Call as[_<-].
exists(ws+n2w 424)%w;split;[eapply YeSx;[exact(YJ _ _ C _ _ At)|exact Entry|exact Ptr]|rewrite Yo by lia;lia].
- exact(YeSz short_product start st args ls rt ws C At W Call Entry Fit).
- exact(YeSz low_product start st args ls rt ws C At W Call Entry Fit).
- exact(YeSz high_product start st args ls rt ws C At W Call Entry Fit).
Qed.
End QOx.
Module QOM.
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
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QaX.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition wroots:=[strlit "process_message_call"].
Section WSites.
Context {F:Type}(r:funname)(start:state 64 F).
Hypothesis Ir:In r wroots.
Hypothesis C:code start=Yi.
End WSites.
End QOM.
Module Qxv.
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
Import Parameters SourceSemantics.
Import QN QU Q9h Qa7I Qa6 QcV SiteTracker QjN Qkm Qcf Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition is_store(p:prog 64):bool:=match p with panLang.Store _ _=>true|_=>false end.
Definition YeT8(p:prog 64):bool:=forallb(fun q=>negb(is_store q))(subs p).
Lemma YeT9 {F} p(e:state 64 F)de dv x:YeT8 p=true ->lreach p e(panLang.Store de dv)x ->False.
Proof.
intros Sf L;pose proof(lreach_sub _ _ _ _ L)as I;unfold YeT8 in Sf;rewrite forallb_forall in Sf.
specialize(Sf _ I);discriminate Sf.
Qed.
Lemma store_leaf {F} a b(e:state 64 F)de dv x:lreach(panLang.Store a b)e(panLang.Store de dv)x ->de=a/\dv=b/\x=e.
Proof.
intros L;assert(G:forall q y,lreach(panLang.Store a b)e q y ->q=panLang.Store a b/\y=e).
{ induction 1 as[|p s q u R IH C];[split;reflexivity|destruct IH as[-> ->];inversion C]. }
destruct(G _ _ L)as[E ->];injection E as -> ->;auto.
Qed.
Lemma eq_guard {F}(s:state 64 F)k x c g:Ya s k x ->eval s(Cmp Equal(Var Local k)(panLang.Const c))=Some(ValWord g) ->g=if bool_decide(x=c)then n2w 1 else n2w 0.
Proof. intros H G;cbn[eval]in G;unfold Ya in H;rewrite H in G;cbn in G;injection G as<-;reflexivity. Qed.
Lemma bd_true(P:Prop){d:Decision P}:P ->bool_decide P=true.
Proof. apply bool_decide_spec. Qed.
Lemma one_nz:(n2w 1:word 64)<>n2w 0.
Proof. intro E;apply(f_equal w2n)in E;vm_compute in E;discriminate E. Qed.
Lemma YeTA(v:panSem.v 64):shape_of v=One ->exists y,v=Val y.
Proof. destruct v;cbn;try discriminate;eauto. Qed.
Lemma flatten_one(a dst:word 64)v:(exists y,v=Val y) ->a<>dst ->misses_words a dst(flatten v).
Proof. intros[y ->]D;exact(conj D I). Qed.
Lemma YeTB p q:YeT8 p=true ->In q(subs p) ->YeT8 q=true.
Proof.
unfold YeT8;intros S I;apply forallb_forall;intros r Ir;rewrite forallb_forall in S;exact(S _(YdiA _ _ _ I Ir)).
Qed.
Definition kok(k:varname)(p:prog 64):bool:=match p with|Seq a b=>keeps_local k a||YeT8 b|Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(x=k)) ||YeT8 b|While _ b=>keeps_local k b|panLang.Call(Some(_,Some(_,(key,h))))_ _=>negb(bool_decide(key=k)) ||YeT8 h|_=>true end.
Lemma YeTC {F}(s:state 64 F)x v k:x<>k ->FLOOKUP(locals(set_var x v s))k=FLOOKUP(locals s)k.
Proof. intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k));[contradiction|reflexivity]. Qed.
Lemma YeTD {F} k root(x:state 64 F)q y:forallb(kok k)(subs root)=true ->lreach root x q y ->YeT8 q=true \/FLOOKUP(locals y)k=FLOOKUP(locals x)k.
Proof.
intros Ok;induction 1 as[|p s q u R IH L];[right;reflexivity|].
pose proof(proj1(forallb_forall _ _)Ok _(lreach_sub _ _ _ _ R))as Kp.
destruct IH as[Sf|Hs];[left;exact(YeTB _ _ Sf(lchild_sub _ _ _ _ L))|].
destruct L;cbn[kok]in Kp.
- destruct(bool_decide(x0=k))eqn:B;cbn in Kp;[left;exact Kp|right;rewrite YeTC;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate]].
- right;exact Hs.
- destruct(keeps_local k p)eqn:Kl;cbn in Kp;[right|left;exact Kp].
rewrite(YeN k(p,s)Kl _ _ H(or_introl eq_refl));exact Hs.
- right;exact Hs.
- right;exact Hs.
- right;rewrite(YeN k(p,dec_clock s)Kp _ _ H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity));exact Hs.
- destruct(bool_decide(key=k))eqn:B;cbn in Kp;[left;exact Kp|right].
rewrite YeTC;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate].
- destruct(bool_decide(key=k))eqn:B;cbn in Kp;[left;exact Kp|right].
rewrite YeTC;[exact Hs|intro E;subst;rewrite bd_true in B by reflexivity;discriminate].
Qed.
Definition YeTE {F}(s u:state 64 F)de dv:=locals u=locals s/\globals u=globals s/\code u=code s/\ (forall y,(forall dst v,eval s de=Some(ValWord dst) ->eval s dv=Some v ->misses_words y dst(flatten v)) ->memory u y=memory s y).
Lemma YeTF {F}(s u:state 64 F)de dv:evaluate(panLang.Store de dv,s)=(None,u) ->YeTE s u de dv.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[vv|]eqn:De;[|discriminate];destruct vv as[wl| |];try discriminate;destruct wl as[dst].
destruct(eval s dv)as[v|]eqn:Dv;[|discriminate].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|discriminate];injection E as<-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
intros y Miss;exact(YDz y dst _ _ _ _(Miss dst v De Dv)M).
Qed.
Lemma YeTG {F}(s:state 64 F)k r c dst:Ya s k r ->eval s(Op Add[Var Local k;panLang.Const c])=Some(ValWord dst) ->dst=(r+(c+n2w 0))%w.
Proof. intros H E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in H;rewrite H in E;cbn in E;injection E as<-;reflexivity. Qed.
End Qxv.
Module QCJ.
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
Import Parameters SourceSemantics.
Import QN QU Q9h Qa7I Qa6 Qaa SiteTracker QjN Qkm.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qxv.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YeTH {F}(s:state 64 F)k r c v:Ya s k r ->eval s(panLang.Load One(Op Add[Var Local k;panLang.Const c]))=Some v ->v=Val(memory s(r+(c+n2w 0))%w).
Proof.
intros H E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in H;rewrite H in E;cbn in E.
destruct(classical_dec _);[injection E as<-;reflexivity|discriminate].
Qed.
Lemma op_val {F}(s:state 64 F)op es v:eval s(Op op es)=Some v ->exists y,v=Val y.
Proof.
intros E;cbn[eval]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E;try(injection E as<-;eexists;reflexivity).
all:destruct(wordLang.word_op _ _);cbn in E;[injection E as<-;eexists;reflexivity|discriminate E].
Qed.
Lemma assign_eval {F}(s t:state 64 F)k e:evaluate(Assign Local k e,s)=(None,t) ->exists val,eval s e=Some val/\t=set_var k val s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[val|];[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate].
injection E as<-;exists val;split;reflexivity.
Qed.
Lemma slot_word(slot:BinNums.N):slot<16 ->((n2w 32+(n2w slot*n2w 8+n2w 0))%w:word 64)=n2w(32+8*slot).
Proof.
intros _;rewrite word_mul_n2w,!word_add_n2w;f_equal;lia.
Qed.
Lemma add0w(c:BinNums.N):((n2w c+n2w 0)%w:word 64)=n2w c.
Proof. rewrite word_add_n2w,N.add_0_r;reflexivity. Qed.
Ltac nz0:=try rewrite !add0w in*.
Ltac neq_tac:=let E:=fresh in intro E;apply(f_equal w2n)in E;rewrite ?Yo in E by(match goal with|- w2n ?x+_<_=>pose proof(w2n_lt x)end;lia);repeat match goal with x:word64|- _=>lazymatch goal with _:w2n x<dimword 64|- _=>fail|_=>pose proof(w2n_lt x)end end;lia.
Ltac sfree L:=exfalso;refine(YeT9 _ _ _ _ _ _ L);vm_compute;reflexivity.
End QCJ.
Module QOD.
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
Import Parameters SourceSemantics.
Import QN QU Q9h Qa7I Qa6 SiteTracker QjN Qkm.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QT Qxv QCJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma hw_other {F}(s:state 64 F)x val k r:x<>k ->Ya s k r ->Ya(set_var x val s)k r.
Proof. intros D H;unfold Ya;rewrite YeTC by exact D;exact H. Qed.
Lemma hw_new {F}(s:state 64 F)x r:Ya(set_var x(ValWord r)s)x r.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[reflexivity|contradiction]. Qed.
Lemma slot_addr {F}(s:state 64 F)kb ki b i dst:Ya s kb b ->Ya s ki i ->eval s(Op Add[Var Local kb;panLang.Const(n2w 32);Panop Mul[Var Local ki;panLang.Const(n2w 8)]])=Some(ValWord dst) ->dst=(b+(n2w 32+(i*n2w 8+n2w 0)))%w.
Proof. intros H I E;cbn[eval extra.OPT_MMAP]in E;unfold Ya in H,I;rewrite H,I in E;cbn in E;injection E as<-;reflexivity. Qed.
    End QOD.
Module QON.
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
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qmi HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qku QwC QaP Qo7 Qbb QpC CoreSites3 QcV Qr0 Qko.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QxX Qko Qku QcV SiteTracker Qj0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition fsrc(f:funname)(args:list(exp 64)):option N:=if bool_decide(f=strlit "node_new_leaf")then Some 64 else if bool_decide(f=strlit "node_new_branch")then Some 176 else if bool_decide(f=strlit "node_new_ext")then Some 56 else if bool_decide(f=strlit "node_new_hashed")then Some 32 else if bool_decide(f=strlit "scratch_alloc")then match args with[panLang.Const c]=>Some(w2n c) |_=>None end else None.
Fixpoint fck(se:senv)(env:renv)(p:prog 64):bool:=match p with|Seq a b=>fck se env a&&fck se(ck(fun k=>keeps_local k a)env)b|If _ a b=>fck se env a&&fck se env b|While _ b=>fck se(ck(fun k=>keeps_local k b)env)b|Dec y sh _ b=>fck((y,sh)::se)(ck(neqv y)env)b|DecCall y sh f args b=>fck((y,sh)::se)(match fsrc f args with Some c=>(y,c)::ck(neqv y)env|None=>ck(neqv y)env end)b|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fck(srem key se)(ck(neqv key)env)h|_=>true end|panLang.Store de dv=>match pform de,vsz se dv with Some(x,k),Some n=>match aget env x with Some c=>k+8*n<=?c|None=>false end|_,_=>false end|StoreByte de _=>match pform de with Some(x,k)=>match aget env x with Some c=>k+1<=?c|None=>false end|None=>false end|_=>true end.
Section FC.
Context {F:Type}(low HI:N)(b:prog 64)(e:state 64 F).
Hypothesis HS:forall y sh f args tl(s:state 64 F)c body ls rt val u,lreach b e(DecCall y sh f args tl)s ->fsrc f args=Some c ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->forall w,val=ValWord w ->low<=w2n w/\w2n w+c<=HI.
End FC.
End QON.
Module QNf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qar SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QdF QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qkb Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QlZ QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QON Qa7R QdF Qkb Qar Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma YeTI:FLOOKUP Yi(strlit "node_new_branch")=Some([],(Yh guestFn_node_new_branch,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeTJ:FLOOKUP Yi(strlit "scratch_alloc")=Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeTK(args:list(exp 64)):fsrc(strlit "scratch_alloc")args=match args with[panLang.Const c]=>Some(w2n c) |_=>None end.
Proof. vm_compute;reflexivity. Qed.
Lemma YeTL:w2n Yy=scratchStart.
Proof. vm_compute;reflexivity. Qed.
  Lemma fresh_return {F}(s u:state 64 F)f(args:list(exp 64))c body ls rt val hp fp sp w:code s=Yi ->YaI s hp fp sp ->YbA hp fp sp ->In f[strlit "node_new_leaf";strlit "node_new_branch";strlit "scratch_alloc"] ->fsrc f args=Some c ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->val=ValWord w ->w2n hp<=w2n w/\w2n w+c<=scratchEnd.
Proof.
intros C P O If Fs(vs&Args&Lk&_)Run ->.
pose proof O as(_&Oh&Of&Ofs&Osp&Ah&_).
unfold lookup_code in Lk;rewrite C in Lk.
destruct If as[<-|[<-|[<-|[]]]].
- assert(Lk':lookup_code Yi(strlit "node_new_leaf")vs=Some(body,(ls,rt)))by(unfold lookup_code;exact Lk).
destruct(Yb9B vs body ls rt(dec_clock s)u hp fp sp _ Lk' C P O Run)as(Ev&Fit&Lim&_).
injection Ev as ->;vm_compute in Fs;injection Fs as<-;rewrite YeTL in Lim;lia.
- rewrite YeTI in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
destruct(YaGn(set_locals(FEMPTY|++ [])(dec_clock s))u hp _ C(proj1 P)ltac:(rewrite YeTL;exact Oh)Ah Run)as(Ev&Fit&Lim&_).
injection Ev as ->;vm_compute in Fs;injection Fs as<-;rewrite YeTL in Lim;lia.
- rewrite YeTJ in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
rewrite YeTK in Fs.
destruct args as[|a0[|]];try discriminate Fs;destruct a0;try discriminate Fs;injection Fs as<-.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Hn:Ya(set_locals(FEMPTY|++list.ZIP([strlit "n"],[ValWord w0]))(dec_clock s))(strlit "n")w0).
{ unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct(Yzk w0(set_locals(FEMPTY|++ [(strlit "n",ValWord w0)])(dec_clock s))u _ C Hn Run)as(p0&low0&Sp&Fm&Lq&Up&Ev&_).
destruct P as(_&Pf&Ps);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0))in Sp;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low0))in Fm.
rewrite Ps in Sp;injection Sp as<-;rewrite Pf in Fm;injection Fm as<-.
injection Ev as ->;specialize(Up Ofs);lia.
Qed.
End QNf.
Module QOV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
    Definition one_shape(sh:shape):bool:=match sh with One=>true|_=>false end.
End QOV.
Module QHP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu Qxv QCJ QNf QOV QrZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YeTM:=Yh guestFn_decode_account_from_leaf.
Definition is_lp(q:prog 64):bool:=match q with panLang.Store(Var Local y)_=>bool_decide(y=strlit "lp") |_=>false end.
Lemma YeTN:exists rtf,FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(YeTM,rtf)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YeTO {F} t(x:state 64 F)dv u:forallb(fun q=>negb(is_lp q))(subs t)=true ->lreach t x(panLang.Store(Var Local(strlit "lp"))dv)u ->False.
Proof.
intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;cbn[is_lp]in K.
rewrite bd_true in K by reflexivity;discriminate K.
Qed.
Lemma YeTP {F}(s u:state 64 F)g args:code s=Yi ->evaluate(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)=(None,u) ->u=s/\eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[vv|]eqn:G;[|discriminate E];destruct vv as[[w]| |];try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- exfalso;exact(Y8o s u args None C E I).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|].
apply Bool.negb_false_iff,bool_decide_spec in Z;subst;reflexivity.
Qed.
Lemma YeTQ {F}(s:state 64 F)a b:eval s(Cmp asm.Lower a b)=Some(ValWord(n2w 0)) ->exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\w2n vb<=w2n va.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lo va vb)eqn:Lo;[exfalso;exact(one_nz E)|].
destruct(N.le_gt_cases(w2n vb)(w2n va))as[Le|Gt];[exact Le|].
assert(T:word_lo va vb=true)by(apply(proj2(WORD_LO va vb));exact Gt);congruence.
Qed.
Lemma YeTR(x y:word 64):w2n y<=w2n x ->w2n(x-y)%w=w2n x-w2n y.
Proof.
intros Le;rewrite w2n_sub;pose proof(w2n_lt x);pose proof(w2n_lt y).
replace(w2n x+(dimword 64-w2n y))with((w2n x-w2n y)+1*dimword 64)by lia.
rewrite N.Div0.mod_add;apply N.mod_small;lia.
Qed.
Lemma YeTS {F} g p(e w:state 64 F)k:keeps_local k p=true ->witer g p e w ->FLOOKUP(locals w)k=FLOOKUP(locals e)k.
Proof.
intros K;induction 1 as[|w0 wv r u Wi IH G Nz Ck Run Rr];[reflexivity|].
rewrite(YeN k(p,dec_clock w0)K r u Run ltac:(destruct Rr as[-> | ->];[left|right;right];reflexivity));exact IH.
Qed.
Ltac nolp L:=exfalso;refine(YeTO _ _ _ _ _ L);vm_compute;reflexivity.
Ltac wstep L:=lazymatch type of L with|lreach(Dec _ _ _ _)_ _ _=>apply YmG in L;destruct L as[[E0 _]|(?v& ?Ev& ?Sh&L)];[discriminate E0|] |lreach(DecCall _ _ _ _ _)_ _ _=>apply Ygc in L;destruct L as[[E0 _]|(?bd& ?ls& ?rt& ?vl& ?z& ?En& ?Rn& ?S1& ?S2&L)];[discriminate E0|] |lreach(Seq _ _)_ _ _=>apply YeE in L;destruct L as[[E0 _]|[L|(?x& ?Ex&L)]];[discriminate E0|nolp L|]end.
Ltac walk_to_guard L:=repeat lazymatch type of L with|lreach(Seq(If(Cmp asm.Lower(panLang.Const _)(RField 2(Var Local(strlit "f1"))))_ _)_)_ _ _=>fail|_=>wstep L end.
  Ltac gdestr H:=repeat match type of H with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate H end.
Lemma entry3 {F}(s:state 64 F)f n0 n1 n2 bf rtf args body ls rt:FLOOKUP Yi f=Some([(n0,One);(n1,One);(n2,One)],(bf,rtf)) ->code s=Yi ->QJ.entry_call s f args body ls rt ->body=bf/\exists v0 v1 v2,extra.OPT_MMAP(eval s)args=Some[v0;v1;v2] /\ ls=(FEMPTY|++list.ZIP([n0;n1;n2],[v0;v1;v2])).
Proof.
intros Fn C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,Fn in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;[|discriminate Lk];injection Lk as<- <- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end.
match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
split;[reflexivity|do 3 eexists;split;[exact Args|reflexivity]].
Qed.
End QHP.
Module Qayn.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe9.
Import Ast.
Import QaO QdL QaZ Q9h QbB Qa0K Qa6.
Import option.
Import Qa0M QUz Qa0e Qa0g QfR Qa0J QsC Qa0N.
Local Opaque Yi.
Lemma YeTT {F} (s t:state 64 F)p size off index:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")size ->Ya s(strlit "off")off ->Ya s(strlit "count")index ->evaluate(count_body,s)=(None,t) ->exists enc len,YaBI s(p+off)%w enc len/\ YaBK enc<=w2n(size-off)%w/\ 0<w2n len/\ w2n len<=w2n(size-off)%w/\ Ya t(strlit "off") (off+len)%w/\ Ya t(strlit "count") (index+n2w 1)%w.
Proof.
intros M P L O I E.
change(evaluate(DecCall(strlit "total")One(strlit "rlp_item_total") [Op Add[Var Local(strlit "p");Var Local(strlit "off")];Op Sub[Var Local(strlit "len");Var Local(strlit "off")]]Ya7r,s)=(None,t))in E.
assert(Sub:eval s(Op Sub[Var Local(strlit "len");Var Local(strlit "off")])=Some(ValWord(size-off)%w))by(cbn[eval extra.OPT_MMAP];rewrite L,O;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite(Ya7s _ _ _ _ _ P O),Sub,(proj1 M)in E;cbn[OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:Run;[destruct res|];try discriminate E.
match type of Run with context[panSem.Return ?v] =>destruct(YaBa(dec_clock s)z(p+off)%w(size-off)%w pc ls rt v M Look Run)as(enc&len&Seen&Head&V);destruct(Ya8M Ya8S _ _ _ _ _(dec_clock s)z v M Look Run)as(w&Eq&Pos&Fits);rewrite V in Eq;injection Eq as<-;subst v end.
destruct(_&&_)%bool;[|discriminate E].
match type of E with context[evaluate(Ya7r,?st)]=>set(entry:=st)in*end.
destruct(evaluate(Ya7r,entry))as[r u]eqn:Tail;injection E as -> <-.
assert(X:Ya entry(strlit "off")off/\ Ya entry(strlit "count")index/\ Ya entry(strlit "total")len).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct X as(Xe&Ie&Te).
destruct(Ya2 _ _ _ _ Tail)as(after&First&Last).
destruct(YcZ _ _ _ _ First)as(x&Eval& ->);rewrite(Ya7s _ _ _ _ _ Xe Te)in Eval;injection Eval as<-.
assert(Ia:Ya(set_var(strlit "off") (ValWord(off+len)%w)entry) (strlit "count")index)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ie).
destruct(YcZ _ _ _ _ Last)as(x&Update& ->).
change(eval(set_var(strlit "off") (ValWord(off+len)%w)entry) (increment(strlit "count") (n2w 1))=Some x)in Update.
rewrite(Ybg _ _ _ _ Ia)in Update;injection Update as<-.
exists enc,len;split.
- destruct enc as[b|b width bs];[exact Seen|].
destruct Seen as(Byte&W&Size&Bytes& ->);repeat split;try assumption;exact(Qa0d.YaB6(dec_clock s)s _ _ _ eq_refl eq_refl eq_refl Bytes).
- split;[exact Head|split;[exact Pos|split;[exact Fits|]]].
unfold Ya;cbn[set_var set_locals locals res_var];destruct(FLOOKUP(locals s) (strlit "total"));split;repeat rewrite FLOOKUP_UPDATE;try rewrite DOMSUB_FLOOKUP_NEQ by discriminate;repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Inductive count_history {F} (p size:word 64) :state 64 F ->state 64 F ->N ->nat ->Prop:= |history_end s:count_history p size s s(w2n size)O|history_item s u t off len enc n:evaluate(count_body,dec_clock s)=(None,u) ->YaBI(dec_clock s) (p+n2w off)%w enc len ->off+YaBK enc<=w2n size ->0<w2n len ->off+w2n len<=w2n size ->count_history p size u t(off+w2n len)n ->count_history p size s t off(Datatypes.S n).
Lemma YeTU {F} (s:state 64 F)p size off index:mapped s ->index<=off ->off<=w2n size ->Ya s(strlit "p")p ->Ya s(strlit "len")size ->Ya s(strlit "off") (n2w off) ->Ya s(strlit "count") (n2w index) ->checks s(While count_guard count_body) (fun t=>exists n,count_history p size s t off n/\ index+N.of_nat n<=w2n size/\ Ya t(strlit "count") (n2w(index+N.of_nat n))) (fun _=>False).
Proof.
remember(clock s)as fuel;revert s off index Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s off index ->M Id Bound P L O I r t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(G:eval s count_guard=Some(ValWord(if off<? w2n size then n2w 1 else n2w 0))).
{ unfold count_guard;cbn[eval];rewrite O,L;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by(pose proof(w2n_lt size);lia);reflexivity. }
rewrite G in E;destruct(N.ltb_spec off(w2n size))as[Lt|End].
- destruct(clock s=?0)eqn:Zero;[injection E as<- <-;exact Logic.I|];apply N.eqb_neq in Zero;rewrite fix_clock_evaluate in E.
destruct(evaluate(count_body,dec_clock s))as[out u]eqn:Step.
pose proof(YaBc count_body eq_refl _ _ _ Step)as Ordinary.
destruct out as[res|];[destruct res;try contradiction;injection E as<- <-;exact Logic.I|].
destruct(YeTT(dec_clock s)u p size(n2w off) (n2w index)M P L O I Step)as(enc&len&Seen&Head&Pos&Fit&O' &I').
assert(Off:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt size);lia).
rewrite word_sub_w2n,Off in Head,Fit by(apply WORD_LS;lia).
replace len with(n2w(w2n len):word 64)in O' by apply n2w_w2n;rewrite word_add_n2w in O',I'.
pose proof(evaluate_clock _ _ _ _ Step)as Used;cbn[clock dec_clock set_clock]in Used.
assert(Pu:Ya u(strlit "p")p)by(unfold Ya;rewrite(Ybf(strlit "p")count_body eq_refl _ _ _ Step Logic.I);exact P).
assert(Lu:Ya u(strlit "len")size)by(unfold Ya;rewrite(Ybf(strlit "len")count_body eq_refl _ _ _ Step Logic.I);exact L).
pose proof(IH(clock u)ltac:(lia)u(off+w2n len) (index+1)eq_refl(YI _ _ _ _ Step M)ltac:(lia)ltac:(lia)Pu Lu O' I' _ _ E)as Rec.
destruct r as[res|];[exact Rec|];destruct Rec as(n&H&Max&Count).
exists(Datatypes.S n);split;[eapply history_item;[exact Step|exact Seen|lia|exact Pos|lia|exact H]|].
rewrite Nat2N.inj_succ;replace(index+N.succ(N.of_nat n))with(index+1+N.of_nat n)by lia;auto.
- injection E as<- <-;replace off with(w2n size)by lia;exists Datatypes.O;split;[constructor|].
cbn;rewrite N.add_0_r;split;[lia|exact I].
Qed.
Definition YeTV {F} (s:state 64 F) :=set_var(strlit "off") (ValWord(n2w 0)) (set_var(strlit "count") (ValWord(n2w 0))s).
Theorem YeTW {F} (s t:state 64 F)p size v:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")size ->evaluate(Yh guestFn_rlp_list_count,s)=(Some(panSem.Return v),t) ->exists n u,count_history p size(YeTV s)u 0 n/\ N.of_nat n<=w2n size/\ v=ValWord(n2w(N.of_nat n)) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros M P L E;unfold Yh in E;cbn[guestFn_rlp_list_count body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[evaluate(Dec _ _ _ _,_) ]=>rewrite(evaluate_eqn(Dec _ _ _ _))in E end;cbn[evaluate_body eval]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
change(set_var(strlit "off") (ValWord(n2w 0)) (set_var(strlit "count") (ValWord(n2w 0))s))with(YeTV s)in E.
match type of E with context[evaluate(While _ _,?st)]=>change st with(YeTV s)in E end.
destruct(evaluate(While count_guard count_body,YeTV s))as[out u]eqn:Loop.
assert(Start:Ya(YeTV s) (strlit "p")p/\ Ya(YeTV s) (strlit "len")size/\ Ya(YeTV s) (strlit "off") (n2w 0) /\ Ya(YeTV s) (strlit "count") (n2w 0)).
{ unfold YeTV,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Start as(Pe&Le&Oe&Ie).
pose proof(YeTU(YeTV s)p size 0 0 M ltac:(lia)ltac:(lia)Pe Le Oe Ie _ _ Loop)as History.
change(While _ _)with(While count_guard count_body)in E.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true)by(apply bool_decide_spec;reflexivity).
rewrite Sh,Loop in E;destruct out as[res|];[destruct res;try discriminate E;contradiction|].
destruct History as(n&H&Bound&Count).
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Count in E;destruct(_<=?_)eqn:Small;[|discriminate E].
injection E as<- <-;exists n,u;repeat split;auto.
Qed.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YeTX {F} (s t:state 64 F)p size pc ls sh v:mapped s ->lookup_code Yi(strlit "rlp_list_count") [ValWord p;ValWord size]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->exists n u,count_history p size(YeTV(set_locals ls s))u 0 n/\ N.of_nat n<=w2n size/\ v=ValWord(n2w(N.of_nat n)) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros M L E;unfold lookup_code in L;rewrite count_lookup in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of E with evaluate(_,?st)=_=>set(entry:=st)in*end.
apply(YeTW entry t p size v M);[| |exact E];unfold Ya;cbn[set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qayn.
Module QO0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QcW QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel QHc LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu Qxv QCJ QNf QOV QHP Qayn Qa0e Qa0c QfC Qad.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition crank(p:word 64)(o:N):N:=w2n(p+n2w o)%w+(if w2n p+o<?dimword 64 then 0 else heapEnd).
Lemma add_w2n(p:word 64)o:o<dimword 64 ->w2n(p+n2w o)%w=(w2n p+o)mod dimword 64.
Proof. intros Lt;unfold word_add;rewrite !w2n_n2w,(N.mod_small o)by exact Lt;reflexivity. Qed.
Lemma YeTY x:dimword 64<=x ->x<2*dimword 64 ->x mod dimword 64=x-dimword 64.
Proof. intros L H;replace x with((x-dimword 64)+1*dimword 64)at 1 by lia;rewrite N.Div0.mod_add;apply N.mod_small;lia. Qed.
Lemma YeTZ(p:word 64)o1 o2:o1<o2 ->o2<dimword 64 ->w2n(p+n2w o1)%w<heapEnd ->w2n(p+n2w o2)%w<heapEnd ->crank p o1<crank p o2.
Proof.
intros Lt Hi A1 A2;unfold crank in*;rewrite(add_w2n p o1),(add_w2n p o2)in*by lia;pose proof(w2n_lt p)as Hp.
destruct(w2n p+o1<?dimword 64)eqn:B1,(w2n p+o2<?dimword 64)eqn:B2;try apply N.ltb_lt in B1;try apply N.ltb_lt in B2;try apply N.ltb_ge in B1;try apply N.ltb_ge in B2.
- rewrite(N.mod_small(w2n p+o1)),(N.mod_small(w2n p+o2))in*by lia;lia.
- rewrite(N.mod_small(w2n p+o1))in*by lia;lia.
- lia.
- rewrite(YeTY(w2n p+o1)),(YeTY(w2n p+o2))in*by lia;lia.
Qed.
Lemma YeTa {F}(s:state 64 F)addr b:prefix_byte s addr b ->memaddrs s(byte_align addr).
Proof.
intros(x&H&_);unfold mem_load_byte in H;destruct(memory s(byte_align addr)).
destruct(classical_dec _)as[I|];[exact I|discriminate H].
Qed.
Lemma YeTb {F}(s:state 64 F)addr e len:memaddrs s=ordinaryDomain ->YaBI s addr e len ->w2n addr<heapEnd.
Proof.
intros D O;assert(Pb:exists b,prefix_byte s addr b)by(destruct e;destruct O as(Pb&_);eexists;exact Pb).
destruct Pb as(b&Pb);pose proof(YeTa s addr b Pb)as Dm;rewrite D in Dm;exact(proj2(Ya24 addr Dm)).
Qed.
Lemma YeTc {F}(p size:word 64)(s t:state 64 F)off n:count_history p size s t off n ->memaddrs s=ordinaryDomain ->forall m,n=Datatypes.S m ->crank p off+N.of_nat n<=2*heapEnd.
Proof.
induction 1 as[s|s u t off len enc n Run Obs Hd Pos Fit Rest IH];intros D m E;[discriminate E|clear E].
pose proof(w2n_lt size)as Hs.
assert(Du:memaddrs u=ordinaryDomain)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
pose proof(YeTb(dec_clock s)_ _ _ D Obs)as A0.
assert(R0:crank p off<2*heapEnd)by(unfold crank;destruct(_<?_);lia).
destruct n as[|n].
- cbn[N.of_nat];lia.
- specialize(IH Du n eq_refl).
assert(A1:w2n(p+n2w(off+w2n len))%w<heapEnd).
{ inversion Rest;subst;eapply(YeTb(dec_clock u));[exact Du|eassumption]. }
pose proof(YeTZ p off(off+w2n len)ltac:(lia)ltac:(lia)A0 A1)as Lt.
rewrite Nat2N.inj_succ in*;lia.
Qed.
Theorem YeTd {F}(p size:word 64)(s t:state 64 F)n:count_history p size s t 0 n ->memaddrs s=ordinaryDomain ->N.of_nat n<=2*heapEnd.
Proof. intros H D;destruct n as[|m];[cbn;lia|pose proof(YeTc p size s t 0 _ H D m eq_refl);lia]. Qed.
  Definition YeTe:=Yh guestFn_rlp_list_to_slices.
Lemma YeTf:exists rtf,FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(YeTe,rtf)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma alloc_lookup':FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma one_word(v:panSem.v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. intros S;destruct(YeTA v S)as([w] & ->);exists w;reflexivity. Qed.
Lemma YeTg(I:word 64)k:w2n I<2^60 ->k<16 ->w2n(I*n2w 16+n2w k)%w=16*w2n I+k.
Proof.
intros Hi Hk;replace I with(n2w(w2n I):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small;[lia|].
change(dimword 64)with 18446744073709551616;lia.
Qed.
Example sl_checks:keeps_local(strlit "count")(match YeTe with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true/\ keeps_local(strlit "arr")(match YeTe with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true/\ keeps_local(strlit "p")(match YeTe with DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ b)_))))=>b|_=>panLang.Skip end)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeTh {F}(e u:state 64 F)low(P LEN:word 64)de dv dst v:mapped e ->FLOOKUP(locals e)(strlit "p")=Some(ValWord P) ->FLOOKUP(locals e)(strlit "len")=Some(ValWord LEN) -> (forall y sh args tl(s:state 64 F),lreach YeTe e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,Yn s hp/\low<=w2n hp/\w2n hp<=w2n Yy) ->lreach YeTe e(panLang.Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->low<=w2n dst/\w2n dst+8<=w2n Yy/\exists y,v=Val y.
Proof.
intros M Pe Le HA L D V.
destruct sl_checks as(Kc&Ka&Kp).
pose proof L as L0;unfold YeTe in L;cbn[Yh guestFn_rlp_list_to_slices body]in L.
apply Ygc in L;destruct L as[[E0 _]|(bd&ls&rt&val&z&En&Run&S1&S2&L)];[discriminate E0|].
pose proof En as(vs&Args&Lk&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Pe,Le in Args;cbn in Args;injection Args as<-.
rewrite(proj1 M)in Lk.
destruct(YeTX(dec_clock e)z P LEN bd ls rt val M Lk Run)as(n&c0&Hist&_& -> &_&_).
pose proof(YeTd P LEN _ c0 n Hist(proj2 M))as Nb.
set(x1:=set_var(strlit "count")(ValWord(n2w(N.of_nat n)))(set_locals(locals e)z))in L.
destruct(HA _ _ _ _ x1(SiteTracker.lrs _ _ _ _ _ _(SiteTracker.lr0 _ _)(SiteTracker.l_cont _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)))as(hp&Hh&Lh&Uh).
assert(Cx1:code x1=Yi)by(unfold x1;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M)).
assert(Nx1:FLOOKUP(locals x1)(strlit "count")=Some(ValWord(n2w(N.of_nat n))))by(unfold x1;apply YoU).
assert(HE:heapEnd<2^40)by(vm_compute;reflexivity).
apply Ygc in L;destruct L as[[E0 _]|(bd2&ls2&rt2&val2&z2&En2&Run2&_&_&L)];[discriminate E0|].
destruct En2 as(vs2&Args2&Lk2&_).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Nx1 in Args2;cbn in Args2;injection Args2 as<-.
unfold lookup_code in Lk2;rewrite Cx1,alloc_lookup' in Lk2;destruct(_&&_)%bool in Lk2;[injection Lk2 as<- <- <-|discriminate Lk2].
lazymatch type of Run2 with evaluate(_,?st)=_=>set(ce:=st)in Run2 end.
assert(Hn:Ya ce(strlit "n")(n2w(N.of_nat n)*n2w 16)%w)by(unfold ce,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX ce z2 _ val2 Cx1 Hn Run2)as(p0&Hp0&Room&Lim& -> &_&_).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;unfold Yn in Hh;rewrite Hh in Hp0;injection Hp0 as<-.
assert(Bw:w2n(n2w(N.of_nat n)*n2w 16:word 64)=16*N.of_nat n).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
specialize(Room Uh);rewrite Bw in Room.
set(x2:=set_var(strlit "arr")(ValWord hp)(set_locals(locals x1)z2))in L.
apply YmG in L;destruct L as[[E0 _]|(v3&_&_&L)];[discriminate E0|].
apply YmG in L;destruct L as[[E0 _]|(v4&_&_&L)];[discriminate E0|].
apply YeE in L;destruct L as[[E0 _]|[L|(x5&_&L)]];[discriminate E0| |sfree L].
apply YeOC in L;destruct L as(w&Wi& [[E0 _]|(wv&G&Nz&Ck&L)]);[discriminate E0|].
assert(Cw:FLOOKUP(locals w)(strlit "count")=Some(ValWord(n2w(N.of_nat n)))).
{ rewrite(YeTS _ _ _ _ _ Kc Wi);unfold x2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nx1. }
assert(Aw:FLOOKUP(locals w)(strlit "arr")=Some(ValWord hp)).
{ rewrite(YeTS _ _ _ _ _ Ka Wi);unfold x2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(lower_true _ _ _ _ G Nz)as(iv&cv&Ei&Ec&Lt).
cbn[eval]in Ec;rewrite Cw in Ec;injection Ec as<-.
rewrite w2n_n2w,N.mod_small in Lt by(change(dimword 64)with 18446744073709551616;lia).
cbn[eval]in Ei.
apply Ygc in L;destruct L as[[E0 _]|(bdt&lst&rtt&vt&zt&_&_&St&_&L)];[discriminate E0|].
set(x6:=set_var(strlit "total")vt(set_locals(locals(dec_clock w))zt))in L.
assert(I6:FLOOKUP(locals x6)(strlit "i")=Some(ValWord iv))by(unfold x6;rewrite Yua by discriminate;exact Ei).
assert(A6:FLOOKUP(locals x6)(strlit "arr")=Some(ValWord hp))by(unfold x6;rewrite Yua by discriminate;exact Aw).
assert(T6:FLOOKUP(locals x6)(strlit "total")=Some vt)by(unfold x6;apply YoU).
assert(Ofs:forall(X:word 64),w2n hp+w2n X<dimword 64 ->w2n(hp+X)%w=w2n hp+w2n X).
{ intros X Fx;replace X with(n2w(w2n X):word 64)at 1 by apply n2w_w2n;apply Yo;exact Fx. }
pose proof(w2n_lt Yy)as HL.
apply YeE in L;destruct L as[[E0 _]|[L|(x7&E7&L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
cbn[eval extra.OPT_MMAP]in D;rewrite A6,I6 in D;cbn in D;injection D as<-.
rewrite Ofs,YeTg by(try rewrite YeTg;lia).
split;[lia|split;[lia|exact(op_val _ _ _ _ V)]].
- destruct(YeTF _ _ _ _ E7)as(L7&_&_&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[discriminate E0| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
cbn[eval extra.OPT_MMAP]in D;rewrite L7,A6,I6 in D;cbn in D;injection D as<-;rewrite add0w.
rewrite Ofs,YeTg by(try rewrite YeTg;lia).
cbn[eval]in V;rewrite L7,T6 in V;injection V as<-.
split;[lia|split;[lia|exact(YeTA _ St)]].
Qed.
Lemma entry2w {F}(s:state 64 F)f n0 n1 bf rtf args body ls rt:FLOOKUP Yi f=Some([(n0,One);(n1,One)],(bf,rtf)) ->code s=Yi ->QJ.entry_call s f args body ls rt ->body=bf/\exists w0 w1,ls=(FEMPTY|++list.ZIP([n0;n1],[ValWord w0;ValWord w1])).
Proof.
intros Fn C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,Fn in Lk.
destruct(_&&_)%bool eqn:Lc in Lk;[|discriminate Lk];injection Lk as<- <- _.
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end.
match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end.
split;[reflexivity|].
repeat match goal with Hs:snd _=shape_of _|- _=>cbn[snd]in Hs end.
repeat match goal with Hs:shape_of ?x=One|- _=>destruct(one_word x Hs)as(?w& ->);clear Hs|Hs:One=shape_of ?x|- _=>destruct(one_word x(eq_sym Hs))as(?w& ->);clear Hs end.
do 2 eexists;reflexivity.
Qed.
End QO0.
Module QzA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qbv Qcs.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq Qaf.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qrw Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV Qyg QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import QOb Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc Qyg QIJ QOu QyK Qxv QCJ QNf QOV QHP QO0.
Import QxX Qko Qrw QcV SiteTracker Qey Qj0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition hfams:list funname:=List.map strlit["htab_set";"htab_del";"htab_new_leaf";"htab_new_internal";"htab_new_node";"htab_grow"].
Definition hdr_de(de:exp 64):bool:=match de with|Op asm.Add[Var Local x;panLang.Const c]=>bool_decide(x=strlit "t") &&N.leb(w2n c)80|_=>false end.
Lemma YeTi de:hdr_de de=true ->exists c,de=Op asm.Add[Var Local(strlit "t");panLang.Const c] /\w2n c<=80.
Proof.
intros H;unfold hdr_de in H;gdestr H.
apply andb_true_iff in H as(H1&H2);apply bool_decide_spec in H1;apply N.leb_le in H2;subst;eexists;split;[reflexivity|exact H2].
Qed.
Fixpoint shk(se:senv)(p:prog 64):bool:=match p with|Seq a b=>shk se a&&shk se b|If _ a b=>shk se a&&shk se b|While _ b=>shk se b|Dec y sh _ b=>shk((y,sh)::se)b|DecCall y sh _ _ b=>shk((y,sh)::se)b|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>shk(srem key se)h|_=>true end|panLang.Store de dv=>negb(hdr_de de) ||match vsz se dv with Some 1=>true|_=>false end|_=>true end.
Section SH.
Context {F:Type}(b:prog 64)(e:state 64 F).
Lemma YeTj se p(s:state 64 F)q u:shk se p=true ->sok se s ->lchild p s q u ->exists se',shk se' q=true/\sok se' u.
Proof.
intros A So L.
destruct L;cbn[shk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se);split;[exact A|].
lazymatch goal with Hs:sh=shape_of val|- _=>exact(YFP se s x sh val So(eq_sym Hs))end.
- exists se;split;[tauto|exact So].
- exists se;split;[tauto|exact(sok_SP se s u So(YGn(p,s)None u H(or_introl eq_refl)))].
- exists se;split;[destruct(negb _);tauto|exact So].
- exists se;split;[exact A|intros x sh G;exact(So x sh G)].
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>assert(NE:YcLs r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se;split;[cbn[shk];exact A|exact(sok_SP se(dec_clock s)u So(YGn(p,dec_clock s)r u Ev NE))]end.
- exists(srem key se);split;[exact A|].
apply(YdhR se s _ key So);intros x N;rewrite Yua by(intro Q;exact(N(eq_sym Q)));reflexivity.
- assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exists((key,sh)::se);split;[exact A|exact(YFP se _ key sh val So' ltac:(assumption))].
Qed.
Theorem YeTk se de dv(s:state 64 F)v:shk se b=true ->sok se e ->lreach b e(panLang.Store de dv)s ->hdr_de de=true ->eval s dv=Some v ->LENGTH(flatten v)=1.
Proof.
intros A So R Hd V.
assert(G:exists se',shk se'(panLang.Store de dv)=true/\sok se' s).
{ clear Hd V;induction R as[|p s0 q u R IH L];[exists se;auto|].
destruct IH as(se' &A' &S');exact(YeTj se' p s0 q u A' S' L). }
destruct G as(se' &A' &S');cbn[shk]in A';rewrite Hd in A';cbn in A'.
destruct(vsz se' dv)as[[|[k|k|]]|]eqn:Vs;try discriminate A'.
exact(Ydi0 se' s dv v 1 S' V Vs).
Qed.
End SH.
Lemma YeTl(a dst:word 64)v:LENGTH(flatten v)=1 ->a<>dst ->misses_words a dst(flatten v).
Proof. intros L D;destruct(flatten v)as[|x[|y r]];cbn in L;[discriminate L|exact(conj D I)|exfalso;cbn in L;lia]. Qed.
Example hfams_checks:forallb(fun f=>match FLOOKUP Yi f with|Some(((x,One)::_),(bd,_))=>bool_decide(x=strlit "t") &&forallb(kok(strlit "t"))(subs bd) &&shk(params f)bd|_=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeTm {F}(s:state 64 F)f args b ls rt:In f hfams ->code s=Yi ->QJ.entry_call s f args b ls rt -> (exists ps rf,FLOOKUP Yi f=Some(((strlit "t",One)::ps),(b,rf))) /\forallb(kok(strlit "t"))(subs b)=true/\shk(params f)b=true.
Proof.
intros I C(vs&_&Lk&_).
pose proof(proj1(forallb_forall _ _)hfams_checks f I)as K;cbv beta in K.
unfold lookup_code in Lk;rewrite C in Lk.
destruct(FLOOKUP Yi f)as[[ps0[bd rf]]|]eqn:Fl;[|discriminate K].
destruct ps0 as[|[x sh]ps];[discriminate K|];destruct sh;try discriminate K.
apply andb_true_iff in K as(K&Sh);apply andb_true_iff in K as(Kx&Kt);apply bool_decide_spec in Kx;subst x.
destruct(_&&_)%bool in Lk;[injection Lk as<- _ _|discriminate Lk].
split;[exists ps,rf;reflexivity|split;[exact Kt|exact Sh]].
Qed.
  Theorem YeTn {F}(s u:state 64 F)f args b ls rt T(a:word 64)de dv dst v:In f hfams ->code s=Yi ->QJ.entry_call s f args b ls rt ->FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "t")=Some(ValWord T) ->(w2n a+8<=w2n T \/w2n T+88<=w2n a) ->w2n T+88<=dimword 64 ->lreach b(set_locals ls(dec_clock s))(panLang.Store de dv)u ->hdr_de de=true ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros I C En Te Apart Fit L Hd D V.
destruct(YeTm s f args b ls rt I C En)as(_&Kt&Sh).
destruct(YeTD _ _ _ _ _ Kt L)as[Sf|Eq];[discriminate Sf|].
assert(Tu:Ya u(strlit "t")T)by(unfold Ya;rewrite Eq;exact Te).
pose proof(YeTk b _ _ _ _ _ _ Sh(entry_sok s f args b ls rt C En)L Hd V)as Len.
destruct(YeTi _ Hd)as(c& -> &Hc).
pose proof(YeTG _ _ _ _ _ Tu D)as ->;rewrite(proj1 WORD_ADD_0).
apply YeTl;[exact Len|].
intro E;apply(f_equal w2n)in E;rewrite<-(n2w_w2n c)in E;rewrite Yo in E by lia;lia.
Qed.
  Definition hmem(g:funname):bool:=existsb(fun h=>bool_decide(h=g))hfams.
Lemma YeTo g:hmem g=true ->In g hfams.
Proof. unfold hmem;intros H;apply existsb_exists in H as(h&I&E);apply bool_decide_spec in E;subst;exact I. Qed.
Lemma YeTp g:In g hfams ->hmem g=true.
Proof. intros I;unfold hmem;apply existsb_exists;exists g;split;[exact I|apply bd_true;reflexivity]. Qed.
Definition YeTq(q:prog 64):bool:=match q with|panLang.Call _ g args|DecCall _ _ g args _=>negb(hmem g) ||match args with Var Local x::_=>bool_decide(x=strlit "t") |_=>false end|_=>true end.
Example hcalls_checks:forallb(fun f=>match FLOOKUP Yi f with Some(_,(bd,_))=>forallb YeTq(subs bd) |None=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeTr {F}(s:state 64 F)g x rest b ls rt:In g hfams ->code s=Yi ->QJ.entry_call s g(Var Local x::rest)b ls rt ->FLOOKUP(locals(set_locals ls(dec_clock s)))(strlit "t")=FLOOKUP(locals s)x.
Proof.
intros I C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C in Lk.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local x))as[v0|]eqn:E0;cbn in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
cbn[eval]in E0;rewrite E0.
unfold hfams in I;cbn in I;repeat destruct I as[<-|I];try contradiction; (lazymatch type of Lk with context[FLOOKUP Yi ?f]=>let D:=fresh in assert(D:exists ps,FLOOKUP Yi f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps&D);pose proof D as D';vm_compute in D';injection D' as<-;rewrite D in Lk end);destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _;apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr;repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition kstrict(k:varname)(p:prog 64):bool:=match p with|Seq a _=>keeps_local k a|While _ b=>keeps_local k b|Dec x _ _ _|DecCall x _ _ _ _=>negb(bool_decide(x=k)) |panLang.Call(Some(_,Some(_,(key,_))))_ _=>negb(bool_decide(key=k)) |_=>true end.
Lemma YeTs {F} k root(e:state 64 F)q u:forallb(kstrict k)(subs root)=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros Ok;induction 1 as[|p s q u R IH L];[reflexivity|rewrite<-IH].
pose proof(proj1(forallb_forall _ _)Ok _(lreach_sub _ _ _ _ R))as Kp.
destruct L;cbn[kstrict]in Kp.
- apply Yua;intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp.
- reflexivity.
- exact(YeN k(p,s)Kp None u H(or_introl eq_refl)).
- reflexivity.
- reflexivity.
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>exact(YeN k(p,dec_clock s)Kp r u Ev ltac:(destruct Hr as[-> | ->];[left|right;right];reflexivity))end.
- rewrite Yua;[reflexivity|intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp].
- rewrite Yua;[reflexivity|intro Q;subst;rewrite bd_true in Kp by reflexivity;discriminate Kp].
Qed.
Example hstrict_checks:forallb(fun f=>match FLOOKUP Yi f with Some(_,(bd,_))=>forallb(kstrict(strlit "t"))(subs bd) |None=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Definition YeTt {F}(a:word 64)(e:state 64 F):=exists T,FLOOKUP(locals e)(strlit "t")=Some(ValWord T) /\ (w2n a+8<=w2n T \/w2n T+88<=w2n a) /\w2n T+88<=dimword 64.
Definition ext_call {F}(en:state 64 F)p(s:state 64 F):=lreach Ybe en p s \/exists p' s' g args' b' ls' rt',reached Ybe en p' s' /\YN p' g args' /\~In g hfams/\ QJ.entry_call s' g args' b' ls' rt' /\lreach b'(set_locals ls'(dec_clock s'))p s.
  Definition YeTu {F}(en:state 64 F)(a:word 64):=forall p s f args b ls rt,ext_call en p s ->YN p f args ->In f hfams ->QJ.entry_call s f args b ls rt ->YeTt a(set_locals ls(dec_clock s)).
Definition hctx {F}(en:state 64 F)a q(u:state 64 F):=lreach Ybe en q u \/exists p s g args b ls rt,reached Ybe en p s/\YN p g args/\QJ.entry_call s g args b ls rt/\ lreach b(set_locals ls(dec_clock s))q u/\(In g hfams ->YeTt a(set_locals ls(dec_clock s))).
Lemma call_apart {F}(en:state 64 F)a p s f args b ls rt:code en=Yi ->YeTu en a ->reached Ybe en p s ->hctx en a p s ->YN p f args ->In f hfams ->QJ.entry_call s f args b ls rt ->YeTt a(set_locals ls(dec_clock s)).
Proof.
intros C HP R Cx Hc If En.
destruct Cx as[Lr|(p0&s0&g&args0&b0&ls0&rt0&R0&H0&E0&L0&Ag)];[exact(HP _ _ _ _ _ _ _(or_introl Lr)Hc If En)|].
destruct(classic(In g hfams))as[Ig|Ng];[|exact(HP _ _ _ _ _ _ _(or_intror(ex_intro _ p0(ex_intro _ s0(ex_intro _ g(ex_intro _ args0(ex_intro _ b0(ex_intro _ ls0(ex_intro _ rt0(conj R0(conj H0(conj Ng(conj E0 L0))))))))))))Hc If En)].
destruct(Ag Ig)as(T&Te&Ap&Fit).
pose proof(YJ _ _ C _ _ R0)as C0.
destruct(YeTm s0 g args0 b0 ls0 rt0 Ig C0 E0)as((ps&rf&Fg) &Kt&_).
pose proof(proj1(forallb_forall _ _)hcalls_checks g Ig)as Hk;cbv beta in Hk;rewrite Fg in Hk.
pose proof(proj1(forallb_forall _ _)Hk _(lreach_sub _ _ _ _ L0))as Q.
destruct p;cbn[YN]in Hc;try contradiction;destruct Hc as[-> ->];cbn[YeTq]in Q;rewrite YeTp in Q by exact If;cbn in Q; (destruct args as[|a0 rest];[discriminate Q|];destruct a0;try discriminate Q;lazymatch goal with vk:varkind|- _=>destruct vk;try discriminate Q end;apply bool_decide_spec in Q;subst).
all:pose proof(YJ _ _ C _ _ R)as Cs.
all:exists T;split;[|exact(conj Ap Fit)].
all:rewrite(YeTr s _ _ _ _ _ _ If Cs En).
all:pose proof(proj1(forallb_forall _ _)hstrict_checks g Ig)as Ks;cbv beta in Ks;rewrite Fg in Ks.
all:rewrite(YeTs _ _ _ _ _ Ks L0);exact Te.
Qed.
End QzA.
Module QOO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qcs.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbA QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import QvZ Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qut Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qrw Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QaA QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QaL QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QxX Qcf QwZ Qe9 QOj Qh5 QmM Qhl QdN Qes Qj7 Qh7 Qe2 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 Qym QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QyK Qxv QCJ QOD QNf QOV QHP QO0 QzA.
Import QxX Qko Qrw QcV SiteTracker Qey Qj0.
Import QdN Qs1 Qwo QpB QqH Qes Qae QaL QoE Qek Qe2 QZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Lemma YeTv {F}(s:state 64 F)tab keys nodes order pos size stride cap(idx:word 64):YdQ s tab keys nodes order pos size stride cap ->w2n idx<=cap ->size+32<dimword 64 ->YzT s tab idx size stride keys nodes order pos cap.
Proof.
intros(R&Lk&Rk&P&W&S0&S8&S32&S40&S24&S48)I Sz.
refine(conj R(conj I(conj P(conj Lk(conj _(conj Sz(conj S0(conj S8(conj S32(conj S40(conj S24 S48)))))))))));nia.
Qed.
Lemma YeTw {F}(s t:state 64 F)tab idx size stride keys nodes order pos cap:YzT s tab idx size stride keys nodes order pos cap ->memaddrs t=memaddrs s -> (forall off,off=0 \/off=8 \/off=24 \/off=32 \/off=40 \/off=48 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w) ->YzT t tab idx size stride keys nodes order pos cap.
Proof.
intros(R&I&P&Lk&Rk&Sz&S0&S8&S32&S40&S24&S48)D Fr.
assert(K:forall off w,off=0 \/off=8 \/off=24 \/off=32 \/off=40 \/off=48 ->Yao s tab off w ->Yao t tab off w).
{ intros off w O(Ma&G);split;[rewrite D;exact Ma|unfold Yl;rewrite Fr by exact O;exact G]. }
exact(conj R(conj I(conj P(conj Lk(conj Rk(conj Sz(conj(K 0 _ ltac:(tauto)S0)(conj(K 8 _ ltac:(tauto)S8) (conj(K 32 _ ltac:(tauto)S32)(conj(K 40 _ ltac:(tauto)S40)(conj(K 24 _ ltac:(tauto)S24)(K 48 _ ltac:(tauto)S48)))))))))))).
Qed.
Lemma off_ne(tab:word 64)o1 o2:o1<88 ->o2<88 ->o1<>o2 ->w2n tab+88<=dimword 64 ->(tab+n2w o1)%w<>(tab+n2w o2)%w.
Proof. intros H1 H2 N Fit E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. Qed.
  Definition YeTx {F}(s:state 64 F)tab keys nodes order pos size stride cap free next heap:=code s=Yi/\Ya s(strlit "t")tab/\YdQ s tab keys nodes order pos size stride cap/\ Ydj s tab free next cap stride/\Yn s heap/\w2n tab+88<=w2n heap/\w2n heap<=w2n Yy/\ cap<dimword 64/\Yi9 cap stride/\YjM cap stride/\size+32<dimword 64/\w2n next<=cap+1/\ (cap<w2n next ->w2n next<=2*cap/\w2n pos<=2*cap) /\ (free<>n2w 0 ->exists frontier live rest,Ywb s tab nodes frontier live(free::rest) /\Ywe tab nodes cap/\ w2n frontier<=cap+1/\memaddrs s(Yb1 nodes free(n2w 0))).
Theorem node_post {F}(s t:state 64 F)tab keys nodes order pos size stride cap free next heap ret:YeTx s tab keys nodes order pos size stride cap free next heap ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists idx keys' nodes' order' cap',ret=ValWord idx/\YzT t tab idx size stride keys' nodes' order' pos cap' /\ ((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)Run.
pose proof Lay as((NL&NR&OR) &KL&KR&PB&SW&S0&S8&S32&S40&S24&S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w/\Yl s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(YaZ9 s t tab next(n2w cap)ret T Hd Bn Run)as(-> &_&Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|left;reflexivity]].
apply(YeTw s t _ _ _ _ _ _ _ _ _(YeTv s _ _ _ _ _ _ _ _ next Lay Le Sz)).
*exact(proj1(evaluate_invariants _ _ _ _ Run)).
*intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+destruct(Gr Gt)as(Ub&Pb).
destruct(YacJ s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> &_).
assert(Sl:Yacf s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(Yach s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl(conj Gt Ub)Pb SW Sz Run)as(nodes' &order' &L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|right]].
pose proof L' as((NL' &NR' &OR') &_&_&KL' &KR' &_);lia.
- destruct(Pool Fz)as(frontier&live&rest&Pl&Sep&Fr0&Acc).
destruct(YcTx s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> &_&_&_&_&Fr).
pose proof Pl as(_&_&All&_);inversion All as[|? ? [In0 _]_];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|left;reflexivity]].
apply(YeTw s t _ _ _ _ _ _ _ _ _(YeTv s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.
  Fixpoint shkp(P:exp 64->bool)(se:senv)(p:prog 64):bool:=match p with|Seq a b=>shkp P se a&&shkp P se b|If _ a b=>shkp P se a&&shkp P se b|While _ b=>shkp P se b|Dec y sh _ b=>shkp P((y,sh)::se)b|DecCall y sh _ _ b=>shkp P((y,sh)::se)b|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>shkp P(srem key se)h|_=>true end|panLang.Store de dv=>negb(P de) ||match vsz se dv with Some 1=>true|_=>false end|_=>true end.
Section SHP.
Context {F:Type}(P:exp 64->bool)(b:prog 64)(e:state 64 F).
Lemma YeTy se p(s:state 64 F)q u:shkp P se p=true ->sok se s ->lchild p s q u ->exists se',shkp P se' q=true/\sok se' u.
Proof.
intros A So L.
destruct L;cbn[shkp]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se);split;[exact A|].
lazymatch goal with Hs:sh=shape_of val|- _=>exact(YFP se s x sh val So(eq_sym Hs))end.
- exists se;split;[tauto|exact So].
- exists se;split;[tauto|exact(sok_SP se s u So(YGn(p,s)None u H(or_introl eq_refl)))].
- exists se;split;[destruct(negb _);tauto|exact So].
- exists se;split;[exact A|intros x sh G;exact(So x sh G)].
- lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u) |- _=>assert(NE:YcLs r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);exists se;split;[cbn[shkp];exact A|exact(sok_SP se(dec_clock s)u So(YGn(p,dec_clock s)r u Ev NE))]end.
- exists(srem key se);split;[exact A|].
apply(YdhR se s _ key So);intros x N;rewrite Yua by(intro Q;exact(N(eq_sym Q)));reflexivity.
- assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exists((key,sh)::se);split;[exact A|exact(YFP se _ key sh val So' ltac:(assumption))].
Qed.
Theorem YeTz se de dv(s:state 64 F)v:shkp P se b=true ->sok se e ->lreach b e(panLang.Store de dv)s ->P de=true ->eval s dv=Some v ->LENGTH(flatten v)=1.
Proof.
intros A So R Hd V.
assert(G:exists se',shkp P se'(panLang.Store de dv)=true/\sok se' s).
{ clear Hd V;induction R as[|p s0 q u R IH L];[exists se;auto|].
destruct IH as(se' &A' &S');exact(YeTy se' p s0 q u A' S' L). }
destruct G as(se' &A' &S');cbn[shkp]in A';rewrite Hd in A';cbn in A'.
destruct(vsz se' dv)as[[|[k|k|]]|]eqn:Vs;try discriminate A'.
exact(Ydi0 se' s dv v 1 S' V Vs).
Qed.
End SHP.
  Definition bc_de(de:exp 64):bool:=match de with|Op asm.Add[Var Local x;Panop Mul[Var Local k;panLang.Const c32];panLang.Const c]=>bool_decide(x=strlit "nodes") &&bool_decide(k=strlit "n") &&N.eqb(w2n c32)32&&N.leb(w2n c)24|Op asm.Add[panLang.Load One(Op asm.Add[Var Local x;panLang.Const c48]);Panop Mul[Var Local k;panLang.Const c8]]=>bool_decide(x=strlit "t") &&N.eqb(w2n c48)48&&bool_decide(k=strlit "pos") &&N.eqb(w2n c8)8|_=>false end.
Lemma YeU0 {F}(s t:state 64 F)args a:code s=Yi ->evaluate(panLang.Call(Some(None,None))(strlit "memcpy")args,s)=(None,t) ->YdMr s args a ->memory t a=memory s a/\locals t=locals s/\memaddrs t=memaddrs s.
Proof.
intros C E Av;pose proof E as E0.
destruct(YbM _ _ _ _ _ E I)as(vs&p&ls&rt&v&u&Args&L&Run&_& ->).
assert(Ck:clock s<>0).
{ intro Z;rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite Args,L in E0;rewrite(proj2(N.eqb_eq _ _)Z)in E0;discriminate E0. }
assert(En:QJ.entry_call s(strlit "memcpy")args p ls rt)by(exists vs;exact(conj Args(conj L Ck))).
split;[|split;[reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))]].
exact(YhE p(set_locals ls(dec_clock s))a C(YdMs s args p ls rt a C En Av)(p,set_locals ls(dec_clock s))(reached_root _ _)(QbA.checked_callee _ _ _ _ _ _ C En)_ u Run).
Qed.
Definition YeU1 {F}(e:state 64 F)(a:word 64):=exists tab keys nodes order pos size stride cap free next heap,YeTx e tab keys nodes order pos size stride cap free next heap/\w2n a+8<=w2n heap/\ (w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a).
Definition YeU2 {F}(e:state 64 F)(a:word 64):=exists tab keys nodes order pos size stride cap free next heap,YeTx e tab keys nodes order pos size stride cap free next heap/\ (w2n a+8<=w2n heap \/w2n Yy<=w2n a) /\ (w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a).
Lemma YeU3 {F}(e:state 64 F)tab keys nodes order pos size stride cap free next heap a:YeTx e tab keys nodes order pos size stride cap free next heap ->w2n Yy<=w2n a ->YeU2 e a.
Proof.
intros Ready High;pose proof Ready as(_&_& ((NL&NR&OR) &_) &_).
exists tab,keys,nodes,order,pos,size,stride,cap,free,next,heap.
split;[exact Ready|split;[right;exact High|split;right;lia]].
Qed.
Lemma YeU4:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeU5 {F}(e:state 64 F)tab keys nodes order pos size stride cap free next heap bd ls rt:YeTx e tab keys nodes order pos size stride cap free next heap ->QJ.entry_call e(strlit "htab_new_node")[Var Local(strlit "t")]bd ls rt ->bd=Yh guestFn_htab_new_node/\YeTx(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)(vs&Args&Lk&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T;rewrite T in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite C,YeU4 in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr&live&rest& (H72&Nd&All&Links) &Sep&Fr&Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(YcTw e(set_locals(FEMPTY|++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma YeU6(a nodes0 nodes' idx c:word 64)(cap0 cap' heap:N):w2n nodes'+(cap'+1)*32<=dimword 64 ->w2n idx<=cap' ->w2n c<=24 ->w2n a+8<=heap -> ((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/heap<=w2n nodes') ->w2n a+8<=w2n(Yb1 nodes' idx c) \/w2n(Yb1 nodes' idx c)+8<=w2n a.
Proof.
intros Fit I C Hp Cases;rewrite Ysb with(cap:=cap')by(try lia;exact Fit).
destruct Cases as[([= -> ->] & [L|R])|L];lia.
Qed.
Example int_checks:let b:=Yh guestFn_htab_new_internal in shkp bc_de(params(strlit "htab_new_internal"))b=true/\forallb(kstrict(strlit "n"))(subs(match b with DecCall _ _ _ _ q=>q|_=>panLang.Skip end))=true/\ forallb(kstrict(strlit "nodes"))(subs(match b with DecCall _ _ _ _(Dec _ _ _ q)=>q|_=>panLang.Skip end))=true/\ forallb(fun q=>match q with panLang.Store de _=>negb(bc_de de) ||match de with Op asm.Add[Var Local _;_;_]=>true|_=>false end|_=>true end)(subs b)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeU7 de:bc_de de=true ->match de with Op asm.Add[Var Local _;_;_]=>true|_=>false end=true ->exists c32 c,de=Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const c32];panLang.Const c] /\w2n c32=32/\w2n c<=24.
Proof.
intros H Shape;unfold bc_de in H;gdestr H;try discriminate Shape.
repeat rewrite andb_true_iff in H;destruct H as(((H1&H2) &H3) &H4).
apply bool_decide_spec in H1,H2;apply N.eqb_eq in H3;apply N.leb_le in H4;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma YeU8(c32:word 64):w2n c32=32 ->c32=n2w 32.
Proof. intros H;apply w2n_11;rewrite H;reflexivity. Qed.
Lemma YeU9 {F}(s:state 64 F)nodes idx c32 c dst:FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord idx) ->w2n c32=32 ->eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const c32];panLang.Const c])=Some(ValWord dst) ->dst=Yb1 nodes idx c.
Proof.
intros Hn Hi C32 E;rewrite(YeU8 c32 C32)in E;cbn[eval extra.OPT_MMAP]in E;rewrite Hn,Hi in E;cbn in E;injection E as<-.
unfold Yb1;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem YeUA {F}(e u:state 64 F)(a:word 64)de dv dst v:YeU2 e a ->sok(params(strlit "htab_new_internal"))e ->lreach(Yh guestFn_htab_new_internal)e(panLang.Store de dv)u ->bc_de de=true ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros(tab&keys&nodes&order&pos&size&stride&cap&free&next&heap&Rd&Ah&An&Ao)So L Bc D V.
destruct int_checks as(Sh&Kn&Kno&Site).
pose proof(YeTz bc_de _ e _ de dv u v Sh So L Bc V)as Len.
pose proof(proj1(forallb_forall _ _)Site _(lreach_sub _ _ _ _ L))as Sd;cbv beta iota in Sd;rewrite Bc in Sd;cbn in Sd.
destruct(YeU7 de Bc Sd)as(c32&c& -> &C32&Cb).
pose proof Rd as(C&T&_).
cbn[Yh guestFn_htab_new_internal body]in L.
apply Ygc in L;destruct L as[[E0 _]|(bd&ls&rt&val&z&En&Run&S1&S2&L)];[discriminate E0|].
destruct(YeU5 e _ _ _ _ _ _ _ _ _ _ _ bd ls rt Rd En)as(-> &Rd').
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx&keys' &nodes' &order' &cap' & -> &Lay' &Arr).
pose proof Lay' as((NL&NR&OR) &Ix&_&_&_&_&_&_&_&S40&_&_).
pose proof(YeTs _ _ _ _ _ Kn L)as Nu;rewrite YoU in Nu.
apply YmG in L;destruct L as[[E0 _]|(nv&Ev&_&L)];[discriminate E0|].
assert(T1:Ya(set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))(strlit "t")tab)by(apply hw_other;[discriminate|exact T]).
pose proof(YeTH _ _ _ _ _ T1 Ev)as Nv;rewrite add0w in Nv.
change(memory(set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))(tab+n2w 40)%w)with(Yl z tab 40)in Nv.
rewrite(proj2 S40)in Nv;subst nv.
pose proof(YeTs _ _ _ _ _ Kno L)as Nod;rewrite YoU in Nod.
pose proof(YeU9 u nodes' idx c32 c dst Nod Nu C32 D)as ->.
apply YeTl;[exact Len|].
pose proof(w2n_lt Yy)as HL.
assert(Cases:(nodes',cap')=(nodes,cap) /\(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) \/w2n heap<=w2n nodes').
{ destruct Arr as[Eq|(_&Hn&_)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact An]|right;exact Hn]. }
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;rewrite Ysb with(cap:=cap')in Eq by lia;lia].
destruct(YeU6 a nodes nodes' idx c cap cap'(w2n heap)ltac:(lia)Ix Cb Ah Cases)as[Lo|Hi];intro E;subst a;lia.
Qed.
Example leaf_checks:let b:=Yh guestFn_htab_new_leaf in shkp bc_de(params(strlit "htab_new_leaf"))b=true/\forallb(kstrict(strlit "n"))(subs(match b with DecCall _ _ _ _ q=>q|_=>panLang.Skip end))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeUB {F}(x y:state 64 F)nodes idx c dv0(cell:word 64)cap:FLOOKUP(locals x)(strlit "nodes")=Some(ValWord nodes) ->FLOOKUP(locals x)(strlit "n")=Some(ValWord idx) ->w2n nodes+(cap+1)*32<=dimword 64 ->w2n idx<=cap ->w2n c<32 ->w2n cell+8<=w2n nodes -> (forall v0,eval x dv0=Some v0 ->LENGTH(flatten v0)=1) ->evaluate(panLang.Store(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "n");panLang.Const(n2w 32)];panLang.Const c])dv0,x)=(None,y) ->memory y cell=memory x cell/\locals y=locals x/\memaddrs y=memaddrs x.
Proof.
intros Hn Hi Fit I C Below Len E.
destruct(YeTF _ _ _ _ E)as(Lc&_&_&Mx).
split;[|split;[exact Lc|]].
- apply Mx;intros dst0 v0 D0 V0.
pose proof(YeU9 x nodes idx(n2w 32)c dst0 Hn Hi eq_refl D0)as ->.
apply YeTl;[exact(Len _ V0)|].
intro Q;apply(f_equal w2n)in Q;rewrite(Ysb nodes idx c cap Fit I C)in Q;lia.
- exact(proj1(evaluate_invariants _ _ _ _ E)).
Qed.
Lemma YeUC {F}(s:state 64 F)op es v:eval s(Panop op es)=Some v ->LENGTH(flatten v)=1.
Proof.
intros E;cbn[eval]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;try discriminate E.
all:destruct(pan_op _ _);cbn in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Example leaf_more:let b:=Yh guestFn_htab_new_leaf in forallb(kstrict(strlit "nodes"))(subs(match b with DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _ q))))=>q|_=>panLang.Skip end))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeUD {F}(s:state 64 F)c v:eval s(panLang.Const c)=Some v ->LENGTH(flatten v)=1.
Proof. intros E;cbn in E;injection E as<-;reflexivity. Qed.
Lemma YeUE {F}(s:state 64 F)k w v:FLOOKUP(locals s)k=Some(ValWord w) ->eval s(Var Local k)=Some v ->LENGTH(flatten v)=1.
Proof. intros H E;cbn[eval]in E;rewrite H in E;injection E as<-;reflexivity. Qed.
Lemma YeUF de:bc_de de=true ->match de with Op asm.Add[Var Local _;_;_]=>true|_=>false end=false ->exists c48 c8,de=Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c48]);Panop Mul[Var Local(strlit "pos");panLang.Const c8]] /\ w2n c48=48/\w2n c8=8.
Proof.
intros H Shape;unfold bc_de in H;gdestr H;try discriminate Shape.
repeat rewrite andb_true_iff in H;destruct H as(((H1&H2) &H3) &H4).
apply bool_decide_spec in H1,H3;apply N.eqb_eq in H2,H4;subst.
do 2 eexists;split;[reflexivity|split;assumption].
Qed.
Lemma YeUG {F}(s:state 64 F)tab ord p c48 c8 dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->memory s(tab+n2w 48)%w=Word ord ->FLOOKUP(locals s)(strlit "pos")=Some(ValWord p) ->w2n c48=48 ->w2n c8=8 ->eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c48]);Panop Mul[Var Local(strlit "pos");panLang.Const c8]])=Some(ValWord dst) ->dst=(ord+(p*n2w 8+n2w 0))%w.
Proof.
intros Ht Mo Hp C48 C8 E;rewrite(w2n_11 c48(n2w 48))in C48 by(rewrite C48;reflexivity);rewrite(w2n_11 c8(n2w 8))in C8 by(rewrite C8;reflexivity).
subst c48 c8;cbn[eval extra.OPT_MMAP]in E;rewrite Ht,Hp in E;cbn in E.
destruct(classical_dec _);[|discriminate E].
rewrite add0w,Mo in E;cbn in E;injection E as<-;reflexivity.
Qed.
Theorem YeUH {F}(e u:state 64 F)(a:word 64)de dv dst v:YeU2 e a ->sok(params(strlit "htab_new_leaf"))e ->lreach(Yh guestFn_htab_new_leaf)e(panLang.Store de dv)u ->bc_de de=true ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words a dst(flatten v).
Proof.
intros(tab&keys&nodes&order&pos&size&stride&cap&free&next&heap&Rd&Ah&An&Ao)So L Bc D V.
destruct leaf_checks as(Sh&Kn);pose proof leaf_more as Kno.
pose proof(YeTz bc_de _ e _ de dv u v Sh So L Bc V)as Len.
pose proof Rd as(C&T&Lay0&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool).
assert(Str:stride<dimword 64)by(pose proof(Fit stride(or_introl eq_refl));nia).
pose proof(w2n_lt Yy)as HL.
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vval&Lv&Sv).
cbn[Yh guestFn_htab_new_leaf body]in L.
apply Ygc in L;destruct L as[[E0 _]|(bd&ls&rt&val&z&En&Run&_&_&L)];[discriminate E0|].
destruct(YeU5 e _ _ _ _ _ _ _ _ _ _ _ bd ls rt Rd En)as(-> &Rd').
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx&keys' &nodes' &order' &cap' & -> &Lay' &Arr).
pose proof Lay' as((NL&NR&OR) &Ix&Pc&KL&KR&SzL&S0&S8&S32&S40&S24&S48).
pose proof(YeTs _ _ _ _ _ Kn L)as Nu;rewrite YoU in Nu.
set(x1:=set_var(strlit "n")(ValWord idx)(set_locals(locals e)z))in L.
assert(T1:Ya x1(strlit "t")tab)by(apply hw_other;[discriminate|exact T]).
apply YmG in L;destruct L as[[E0 _]|(kv&Ek&_&L)];[discriminate E0|].
pose proof(YeTH _ _ _ _ _ T1 Ek)as Kv;rewrite add0w in Kv.
change(memory x1(tab+n2w 0)%w)with(Yl z tab 0)in Kv;rewrite(proj2 S0)in Kv;subst kv.
set(x2:=set_var(strlit "klen")(ValWord(n2w size))x1)in L.
assert(T2:Ya x2(strlit "t")tab)by(apply hw_other;[discriminate|exact T1]).
apply YmG in L;destruct L as[[E0 _]|(sv&Es&_&L)];[discriminate E0|].
pose proof(YeTH _ _ _ _ _ T2 Es)as Svv;rewrite add0w in Svv.
change(memory x2(tab+n2w 8)%w)with(Yl z tab 8)in Svv;rewrite(proj2 S8)in Svv;subst sv.
set(x3:=set_var(strlit "stride")(ValWord(n2w stride))x2)in L.
assert(T3:Ya x3(strlit "t")tab)by(apply hw_other;[discriminate|exact T2]).
assert(C3:code x3=Yi).
{ unfold x3,x2,x1;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C. }
apply YeE in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[discriminate E0|sfree L|].
assert(A1:eval x3(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 32)]);Panop Mul[Var Local(strlit "n");Var Local(strlit "stride")]]) =Some(ValWord(keys'+(idx*n2w stride+n2w 0)))%w).
{ cbn[eval extra.OPT_MMAP];unfold Ya in T3;rewrite T3;cbn.
destruct(classical_dec _)as[Dm|Nd].
- rewrite add0w;change(memory z(tab+n2w 32)%w)with(Yl z tab 32);rewrite(proj2 S32);cbn;reflexivity.
- exfalso;apply Nd;rewrite add0w;exact(proj1 S32). }
assert(Kw:w2n(keys'+(idx*n2w stride+n2w 0))%w=w2n keys'+w2n idx*stride).
{ rewrite(proj1 WORD_ADD_0).
replace idx with(n2w(w2n idx):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,Yo;[reflexivity|].
assert(w2n idx*stride<=w2n idx*stride)by lia;lia. }
assert(Mc:forall cell:word 64,w2n cell+8<=w2n tab+88 ->memory x4 cell=memory x3 cell/\locals x4=locals x3/\memaddrs x4=memaddrs x3).
{ intros cell Cl;apply(YeU0 x3 x4 _ cell C3 E4).
intros d src ln A;cbn[extra.OPT_MMAP]in A;rewrite A1 in A.
assert(Kl:eval x3(Var Local(strlit "klen"))=Some(ValWord(n2w size))).
{ cbn[eval];unfold x3;rewrite Yua by discriminate;unfold x2;apply YoU. }
rewrite Kl in A;destruct(eval x3(Var Local(strlit "key")))as[kv|];cbn in A;[|discriminate A].
injection A as<- _<-.
rewrite w2n_n2w,N.mod_small by lia;rewrite Kw.
assert(w2n idx*stride<=w2n idx*stride)by lia.
split;[lia|split;[lia|left;lia]]. }
destruct(Mc tab ltac:(lia))as(_&L4&_).
assert(T4:Ya x4(strlit "t")tab)by(unfold Ya;rewrite L4;exact T3).
apply YmG in L;destruct L as[[E0 _]|(nv&En4&_&L)];[discriminate E0|].
pose proof(YeTH _ _ _ _ _ T4 En4)as Nv;rewrite add0w in Nv.
rewrite(proj1(Mc(tab+n2w 40)%w ltac:(rewrite Yo by lia;lia)))in Nv.
change(memory x3(tab+n2w 40)%w)with(Yl z tab 40)in Nv;rewrite(proj2 S40)in Nv;subst nv.
pose proof(YeTs _ _ _ _ _ Kno L)as Nod;rewrite YoU in Nod.
assert(Cases:(nodes',cap')=(nodes,cap) /\(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) \/w2n heap<=w2n nodes').
{ destruct Arr as[Eq|(_&Hn&_)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact An]|right;exact Hn]. }
destruct(match de with Op asm.Add[Var Local _;_;_]=>true|_=>false end)eqn:Form.
- destruct(YeU7 de Bc Form)as(c32&c& -> &C32&Cb).
pose proof(YeU9 u nodes' idx c32 c dst Nod Nu C32 D)as ->.
apply YeTl;[exact Len|].
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;rewrite Ysb with(cap:=cap')in Eq by lia;lia].
destruct(YeU6 a nodes nodes' idx c cap cap'(w2n heap)ltac:(lia)Ix Cb Ah Cases)as[Lo'|Hi'];intro E;subst a;lia.
- destruct(YeUF de Bc Form)as(c48&c8& -> &C48&C8).
assert(Cl24:w2n(tab+n2w 24:word 64)+8<=w2n nodes')by(rewrite Yo by lia;lia).
assert(Cl48:w2n(tab+n2w 48:word 64)+8<=w2n nodes')by(rewrite Yo by lia;lia).
assert(N4:FLOOKUP(locals x4)(strlit "n")=Some(ValWord idx)).
{ rewrite L4;unfold x3;rewrite Yua by discriminate;unfold x2;rewrite Yua by discriminate;unfold x1;apply YoU. }
assert(V4:FLOOKUP(locals x4)(strlit "value")=Some vval).
{ rewrite L4;unfold x3;rewrite Yua by discriminate;unfold x2;rewrite Yua by discriminate;unfold x1;rewrite Yua by discriminate;exact Lv. }
assert(K4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size))).
{ rewrite L4;unfold x3;rewrite Yua by discriminate;unfold x2;apply YoU. }
set(x5:=set_var(strlit "nodes")(ValWord nodes')x4)in L.
assert(Nd5:FLOOKUP(locals x5)(strlit "nodes")=Some(ValWord nodes'))by apply YoU.
assert(N5:FLOOKUP(locals x5)(strlit "n")=Some(ValWord idx))by(unfold x5;rewrite Yua by discriminate;exact N4).
assert(R5:forall c,c=(tab+n2w 24)%w \/c=(tab+n2w 48)%w ->memory x5 c=memory z c).
{ intros c[-> | ->];change(memory x5)with(memory x4); [rewrite(proj1(Mc(tab+n2w 24)%w ltac:(rewrite Yo by lia;lia)))|rewrite(proj1(Mc(tab+n2w 48)%w ltac:(rewrite Yo by lia;lia)))];reflexivity. }
apply YeE in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q&_);discriminate Q|].
destruct(YeUB x5 x6 nodes' idx(n2w 0)_(tab+n2w 24)%w cap' Nd5 N5 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl24(YeUD x5 _)E6)as(M6a&L6&_).
destruct(YeUB x5 x6 nodes' idx(n2w 0)_(tab+n2w 48)%w cap' Nd5 N5 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48(YeUD x5 _)E6)as(M6b&_&_).
assert(Nd6:FLOOKUP(locals x6)(strlit "nodes")=Some(ValWord nodes'))by(rewrite L6;exact Nd5).
assert(N6:FLOOKUP(locals x6)(strlit "n")=Some(ValWord idx))by(rewrite L6;exact N5).
apply YeE in L;destruct L as[[E0 _]|[L|(x7&E7&L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q&_);discriminate Q|].
assert(Vl:forall v0,eval x6(Var Local(strlit "value"))=Some v0 ->LENGTH(flatten v0)=1).
{ intros v0 E;cbn[eval]in E;rewrite L6 in E;change(FLOOKUP(locals x4)(strlit "value")=Some v0)in E;rewrite V4 in E;injection E as<-.
destruct(YeTA _ Sv)as(y& ->);reflexivity. }
destruct(YeUB x6 x7 nodes' idx(n2w 8)_(tab+n2w 24)%w cap' Nd6 N6 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl24 Vl E7)as(M7a&L7&D7).
destruct(YeUB x6 x7 nodes' idx(n2w 8)_(tab+n2w 48)%w cap' Nd6 N6 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48 Vl E7)as(M7b&_&_).
assert(T7:Ya x7(strlit "t")tab).
{ unfold Ya;rewrite L7,L6;unfold x5;rewrite Yua by discriminate;exact T4. }
apply YmG in L;destruct L as[[E0 _]|(pv&Ep&_&L)];[discriminate E0|].
pose proof(YeTH _ _ _ _ _ T7 Ep)as Pv;rewrite add0w in Pv.
rewrite M7a,M6a,R5 in Pv by tauto.
change(memory z(tab+n2w 24)%w)with(Yl z tab 24)in Pv;rewrite(proj2 S24)in Pv;subst pv.
set(x8:=set_var(strlit "pos")(ValWord pos)x7)in L.
assert(Nd8:FLOOKUP(locals x8)(strlit "nodes")=Some(ValWord nodes'))by(unfold x8;rewrite Yua by discriminate;rewrite L7;exact Nd6).
assert(N8:FLOOKUP(locals x8)(strlit "n")=Some(ValWord idx))by(unfold x8;rewrite Yua by discriminate;rewrite L7;exact N6).
apply YeE in L;destruct L as[[E0 _]|[L|(x9&E9&L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q&_);discriminate Q|].
destruct(YeUB x8 x9 nodes' idx(n2w 16)_(tab+n2w 48)%w cap' Nd8 N8 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48(fun v0=>YeUE x8(strlit "pos")pos v0(YoU _ _ _))E9)as(M9&L9&_).
assert(Nd9:FLOOKUP(locals x9)(strlit "nodes")=Some(ValWord nodes'))by(rewrite L9;exact Nd8).
assert(N9:FLOOKUP(locals x9)(strlit "n")=Some(ValWord idx))by(rewrite L9;exact N8).
apply YeE in L;destruct L as[[E0 _]|[L|(x10&E10&L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q&_);discriminate Q|].
destruct(YeUB x9 x10 nodes' idx(n2w 24)_(tab+n2w 48)%w cap' Nd9 N9 ltac:(lia)Ix ltac:(vm_compute;reflexivity)Cl48(YeUC x9 _ _)E10)as(M10&L10&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x11&_&L)]];[discriminate E0| |].
+destruct(store_leaf _ _ _ _ _ _ L)as(Q&_& ->);injection Q as -> ->.
assert(Tu:FLOOKUP(locals x10)(strlit "t")=Some(ValWord tab)).
{ rewrite L10,L9;unfold x8;rewrite Yua by discriminate;exact T7. }
assert(Pu:FLOOKUP(locals x10)(strlit "pos")=Some(ValWord pos)).
{ rewrite L10,L9;unfold x8;apply YoU. }
assert(Mu:memory x10(tab+n2w 48)%w=Word order').
{ rewrite M10,M9;unfold x8;change(memory(set_var _ _ x7))with(memory x7);rewrite M7b,M6b,R5 by tauto;exact(proj2 S48). }
pose proof(YeUG x10 tab order' pos(n2w 48)(n2w 8)dst Tu Mu Pu C48 C8 D)as ->.
apply YeTl;[exact Len|].
assert(Wo:w2n(order'+(pos*n2w 8+n2w 0))%w=w2n order'+8*w2n pos).
{ rewrite(proj1 WORD_ADD_0);replace pos with(n2w(w2n pos):word 64)at 1 by apply n2w_w2n.
rewrite word_mul_n2w,Yo;lia. }
destruct Ah as[Ah|Above];[|intro Eq;apply(f_equal w2n)in Eq;lia].
clear Wo.
assert(Oc:(order',cap')=(order,cap) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a) \/w2n heap<=w2n order').
{ destruct Arr as[Eq|(_&_&Ho)];[left;injection Eq as -> -> -> ->;split;[reflexivity|exact Ao]|right;exact Ho]. }
intro E;subst a;rewrite(proj1 WORD_ADD_0)in*.
assert(Wo':w2n(order'+pos*n2w 8)%w=w2n order'+8*w2n pos).
{ replace pos with(n2w(w2n pos):word 64)at 1 by apply n2w_w2n;rewrite word_mul_n2w,Yo;lia. }
rewrite Wo' in*;destruct Oc as[([= -> ->] & [Lo'|Hi'])|Ho];lia.
+apply YeE in L;destruct L as[[E0 _]|[L|(x12&_&L)]];[discriminate E0|destruct(store_leaf _ _ _ _ _ _ L)as(Q&_);discriminate Q|sfree L].
Qed.
Definition halloc(f:funname):Prop:=f=strlit "htab_new_leaf" \/f=strlit "htab_new_internal".
  Lemma YeUI f:halloc f ->exists ps rf,FLOOKUP Yi f=Some(ps,(Yh(if bool_decide(f=strlit "htab_new_leaf")then guestFn_htab_new_leaf else guestFn_htab_new_internal),rf)).
Proof. intros[-> | ->];do 2 eexists;vm_compute;reflexivity. Qed.
End QOO.
Module Qayo.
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
Import QT QU QN QAZ Qil QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa QaN Qa1 Qam QN QT QsX Qa6 Qbe QaZ Qao Qbb Qgn QkN Qe2 QeM QaL QdL Qh3 QDv QaAs QaBW Qat.
Definition YeUJ(tab nodes order:word 64)cap:=w2n tab+88<=dimword 64/\w2n nodes+(cap+1)*32<=dimword 64/\w2n order+(cap+1)*8<=dimword 64/\ YU tab 88 nodes((cap+1)*32) /\YU tab 88 order((cap+1)*8) /\ YU nodes((cap+1)*32)order((cap+1)*8).
Lemma YeUK tab nodes order cap idx pos:YeUJ tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap -> (forall i off,i<88 ->w2n off<32 ->(tab+n2w i)%w<>Yb1 nodes idx off) /\ (forall i,i<88 ->(tab+n2w i)%w<>YfR order pos) /\ (forall off,w2n off<32 ->Yb1 nodes idx off<>YfR order pos).
Proof.
intros(H&Nodes&Order&NH&OH&NO)I J;unfold YU in*.
assert(Ord:w2n(YfR order pos)=w2n order+w2n pos*8).
{ rewrite YbaZ,Yo by lia;lia. }
assert(Node:forall off,w2n off<32 ->w2n(Yb1 nodes idx off)=w2n nodes+w2n idx*32+w2n off)by(intros;apply(Ysb _ _ _ cap);assumption).
split;[intros i off Low Small E;apply(f_equal w2n)in E;rewrite Yo,Node in E by lia;lia|split].
- intros i Low E;apply(f_equal w2n)in E;rewrite Yo,Ord in E by lia;lia.
- intros off Small E;apply(f_equal w2n)in E;rewrite Node,Ord in E by lia;lia.
Qed.
Lemma YeUL {F}(s t:state 64 F)tab nodes order idx cap off e value:YeUJ tab nodes order cap ->w2n idx<=cap ->w2n off<32 ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->eval s e=Some(Val value) ->evaluate(Store(YIE(strlit "n")off)e,s)=(None,t) ->header_frame s t tab.
Proof.
intros Layout Ix O B Id V E;split;[exact(proj1(Ybm _ _ _ _ E))|split;[exact(proj1(evaluate_invariants _ _ _ _ E))|]].
intros i Small;apply(Yac7 _ _ _ _ _ _(YDB _ _ _ _ off B Id)V E).
exact(proj1(YeUK _ _ _ _ idx idx Layout Ix Ix)i off Small O).
Qed.
Lemma YeUM {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:YeUJ tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yao s tab 40 nodes ->Yao s tab 24 pos ->Yao s tab 48 order ->evaluate(YaZD,s)=(Some(panSem.Return ret),t) -> (ret=ValWord idx/\Yly t nodes idx 24(bytes*n2w 8)%w/\memory t(YfR order pos)=panSem.Word idx/\Yl t tab 24=panSem.Word(pos+n2w 1)%w) /\ (forall a,~YW8 nodes idx a ->a<>YfR order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a).
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Ye3 40)=Some v)in Read;rewrite(Ydt _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaT.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcV _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(YeUL one u tab nodes order idx cap(n2w 0) (Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcV _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(YeUL u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(Ye3 24)=Some v)in Read.
assert(CountZ:Yao z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydt _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaT.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcV _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(YeUL pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yao endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yl z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
destruct(YeUK tab nodes order cap idx pos Layout Ix Bound)as(NH&OH&NO).
assert(Sep:(tab+n2w 48)%w<>Yb1 nodes idx(n2w 24))by(apply NH;reflexivity).
assert(Sep1:Yb1 nodes idx(n2w 24)<>YfR order pos)by(apply NO;reflexivity).
assert(Sep2:Yb1 nodes idx(n2w 24)<>(tab+n2w 24)%w)by(intro E;apply(NH 24(n2w 24)ltac:(reflexivity)ltac:(reflexivity));symmetry;exact E).
assert(Sep3:YfR order pos<>(tab+n2w 24)%w)by(intro E;apply(OH 24 ltac:(reflexivity));symmetry;exact E).
split.
{ apply(YaYp endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]. }
intros a Outside DOrd DCount;assert(D:forall k,List.In k[0;8;16;24] ->a<>Yb1 nodes idx(n2w k))by(intros k In Eq;apply Outside;exists k;auto).
assert(O:memory fin a=memory endst a).
{ apply(YbYG endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);try solve[apply D;cbn;auto 6];unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;rewrite(Yac7 pre endst _(Var Local(strlit "pos"))_(Word pos) (YDB pre _ _ _(n2w 16)Bp Ip)P S16 a(D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(Yac7 u z _(Var Local(strlit "value"))_ value(YDB u _ _ _(n2w 8)Bu Iu)Vu S8 a(D 8 ltac:(cbn;auto))).
exact(Yac7 one u _(panLang.Const(n2w 0))_(Word(n2w 0)) (YDB one _ _ _(n2w 0)B I1)eq_refl S0 a(D 0 ltac:(cbn;auto))).
Qed.
End Qayo.
Module QXb.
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
Import QT QU QN QAZ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa Qa1 QaA QN QT Qh4 QsX Qa6 Qbe Qao Qbb Qgn QeM QaL QdL Qh3 QDv Qayo Qat.
Lemma YeUN {F} (s t:state 64 F)tab keys idx stride size:code s=Yi ->Ya s(strlit "t")tab ->memaddrs s(tab+n2w 32)%w ->Yl s tab 32=panSem.Word keys ->Ya s(strlit "n") (n2w idx) ->Ya s(strlit "stride") (n2w stride) ->Ya s(strlit "klen") (n2w size) ->w2n keys+idx*stride+size<=dimword 64 ->w2n keys+idx*stride<dimword 64 ->size+32<dimword 64 ->evaluate(YaZB,s)=(None,t) ->locals t=locals s/\forall a,(w2n a+8<=w2n keys+idx*stride \/w2n keys+idx*stride+size<=w2n a) ->memory t a=memory s a.
Proof.
intros C T Dom Key I Str Len Above Addr Fit Run.
assert(D:eval s Y1Q=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold Y1Q;cbn[eval extra.OPT_MMAP];rewrite(Ydt _ _ _ _ T Dom Key),I,Str.
change(Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Yo keys(idx*stride)Addr)as Address.
destruct(copy_call_range s t Y1Q(Var Local(strlit "key")) (Var Local(strlit "klen"))_ size C D Len Fit ltac:(rewrite Address;lia)Run)as(Loc&O).
split;[exact Loc|];intros a Outside;apply O;rewrite Address;exact Outside.
Qed.
Definition YnE {F}(s:state 64 F)tab keys nodes order pos size stride cap:=YeUJ tab nodes order cap/\YU tab 88 keys((cap+1)*stride) /\ 0<stride/\size<=stride/\size+32<dimword 64/\w2n keys+(cap+1)*stride<=dimword 64/\ Yao s tab 0(n2w size) /\Yao s tab 8(n2w stride) /\Yao s tab 32 keys/\ Yao s tab 40 nodes/\Yao s tab 24 pos/\Yao s tab 48 order.
Theorem YeUO {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->w2n idx<=cap ->w2n pos<=cap ->YnE s tab keys nodes order pos size stride cap ->evaluate(Y1O,s)=(Some(panSem.Return ret),t) -> (ret=ValWord idx/\Yly t nodes idx 24(n2w size*n2w 8)%w/\memory t(YfR order pos)=panSem.Word idx/\Yl t tab 24=panSem.Word(pos+n2w 1)%w) /\ (forall a,(w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a) -> ~YW8 nodes idx a ->a<>YfR order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a).
Proof.
intros Code T I V Ix Bound(Ranges&Apart&Positive&Width&Small&KeyRoof&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydt _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaT]).
destruct(YdA _ _ _ _ _(Ynh YaZB eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
assert(Offset:w2n keys+w2n idx*stride<dimword 64)by nia.
assert(KeyEnd:w2n keys+w2n idx*stride+size<=dimword 64)by nia.
destruct(YeUN two u tab keys(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaT _ _ _)K2 KeyEnd Offset Small Copy)as(Lu&Frame).
assert(Hu:forall f,f+8<=88 ->Yl u tab f=Yl two tab f).
{ intros f In;apply Frame;rewrite Yo by(destruct Ranges as(H&_);lia);unfold YU in Apart;nia. }
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yao s tab f x ->Yao u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
destruct(YeUM u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores)as(Result&Keep).
split;[exact Result|intros a Outside Out Dist CountDist;transitivity(memory u a);[exact(Keep a Out Dist CountDist)|exact(Frame a Outside)]].
Qed.
Theorem YeUP {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->w2n idx<=cap ->w2n pos<=cap ->YnE s tab keys nodes order pos size stride cap ->evaluate(Y1O,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n keys+w2n idx*stride \/w2n keys+w2n idx*stride+size<=w2n a) -> ~YW8 nodes idx a ->a<>YfR order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros C T I V Ix Bound Layout Run.
exact(proj2(YeUO s t tab idx size stride keys nodes order pos cap value ret C T I V Ix Bound Layout Run)).
Qed.
End QXb.
Module Qayp.
Import Qh3.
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
Import QT QU QN Qax QAZ QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa QN QT Qa6 Qbe QaZ Qao Qec Qlp Qbb QpB Qgn Qes QeM QaL QdL QaAT Qayo QXb Qat QBN.
Lemma YeUQ {F} (s t:state 64 F)tab leaf free next size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")leaf ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab free next cap stride ->YnE s tab keys nodes order pos size stride cap ->w2n leaf<=cap ->w2n pos<cap ->evaluate(Y1O,s)=(Some(panSem.Return ret),t) ->Yly t nodes leaf 24(n2w size*n2w 8)%w/\ memory t(YfR order pos)=panSem.Word leaf/\ ret=ValWord leaf/\ globals t=globals s/\ Ydj t tab free next cap stride/\ YnE t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as(Ranges&Apart&Stride&Width&Fit&KeyRoom&Len&Str&K&N&Count&O).
destruct(YeUO s t tab leaf size stride keys nodes order pos cap value ret C T I V Ix ltac:(lia)Layout Run)as((Id&Tag&Ord&NewCount) &Outside).
assert(New:Yao t tab 24(pos+n2w 1)%w)by(split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Count)|exact NewCount]).
destruct(YeUK tab nodes order cap leaf pos Ranges Ix ltac:(lia))as(NH&OH&NO).
assert(Frame:forall off,off+8<=88 ->off<>24 ->memory t(tab+n2w off)%w=memory s(tab+n2w off)%w).
{ intros off Room Diff;apply Outside.
- rewrite Yo by(destruct Ranges as(H&_);lia);unfold YU in Apart;nia.
- intros(k&In&Eq);apply(NH off(n2w k)ltac:(lia));[destruct In as[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Eq].
- apply OH;lia.
- intro Eq;apply YdC in Eq;[lia|change(dimword 64)with 18446744073709551616;lia|reflexivity]. }
assert(Keep:forall off w,off+8<=88 ->off<>24 ->Yao s tab off w ->Yao t tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|unfold Yl;rewrite Frame by assumption];assumption. }
split;[exact Tag|split;[exact Ord|]].
split;[exact(YbWb s t leaf ret I Run)|split;[exact(globals_check_sound _ YB0 Y1O eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- unfold YnE;repeat first[assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem YeUR {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YnE s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->Yly t nodes next 24(n2w size*n2w 8)%w/\ memory t(YfR order pos)=panSem.Word next/\ ret=ValWord next/\ globals t=globals s/\ Ydj t tab(n2w 0) (next+n2w 1)%w cap stride/\ YnE t tab keys nodes order(pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Apart&Stride&Width&Fit&KeyRoom&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO).
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(split;[nia|exact Fit]).
rewrite Y1P in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YDL entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbX2 entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yao s tab off w ->Yao pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply YdC in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydj pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YnE pre tab keys nodes order pos size stride cap).
{ unfold YnE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(YeUQ pre fin tab next(n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret Cp Tp(YaT _ _ _)Vp HeadP LayoutP Ix P Tail)as(Tag&Ord&Id&Gl&Hf&Lf).
split;[exact Tag|split;[exact Ord|]].
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End Qayp.
Module QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC Qav QLI Qbv Qcs.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qa2 QbA QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP Qd2.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QG QLn QKY QLc Qhx Qeg Qur Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QaL QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW QgY.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl QdN Qes Qj7 QnD Qh7 Qe2 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu Qxv QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qey Qj0.
Import QdN Qs1 Qwo QqH Qes Qae QaL QoE Qek Qe2 QZ Qeg Qur Qa2 Qav QbA Qd2.
Import Classical.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Definition YeUS:=Eval vm_compute in call_closure 5000[] [strlit "htab_find_leaf";strlit "memeq";strlit "htab_first_diff"].
Definition YeUT(f:funname):bool:=existsb(fun g=>bool_decide(g=f))YeUS.
Example rd_checks:forallb(YaF YbfH YeUT)(functions guestAst)=true/\ forallb(fun f=>preserves_key(strlit "heap_ptr")8 f)YeUS=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeUU f:YeUT f=true ->exists ps bf rf,FLOOKUP Yi f=Some(ps,(bf,rf)) /\excludes_site YbfH YeUT bf=true.
Proof.
intros Ra;unfold YeUT in Ra;apply existsb_exists in Ra as(g&Ig&Eg);apply bool_decide_spec in Eg;subst g.
unfold YeUS in Ig;cbn in Ig;destruct Ig as[<-|[<-|[<-|[]]]];do 3 eexists;split;vm_compute;reflexivity.
Qed.
Lemma YeUV {F}(s:state 64 F)f args b ls rt r z:YeUT f=true ->code s=Yi ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s/\FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\memaddrs z=memaddrs s/\code z=code s.
Proof.
intros Ra C En Run;destruct rd_checks as(Tab&Gk).
destruct(YeUU f Ra)as(ps&bf&rf&Fl&Ex).
pose proof(QgY.lookup_body s _ _ _ _ _ _ _ _ C En Fl)as ->.
assert(Cc:code(set_locals ls(dec_clock s))=Yi)by exact C.
split;[|split;[|split]].
- apply functional_extensionality_dep;intros a.
assert(Layout:Yft bf(set_locals ls(dec_clock s))a).
{ split;intros e0 value st dst;[intros v0 Reach|intro Reach];pose proof(YaU YbfH YeUT Tab _ _ _ st Cc Ex Reach)as Imp;discriminate Imp. }
exact(YhE bf _ a Cc Layout(bf,_)(reached_root _ _)(YaxM _ _ _ _ Fl)r z Run).
- assert(Pk:preserves_key(strlit "heap_ptr")8 f=true).
{ unfold YeUT in Ra;apply existsb_exists in Ra as(g&Ig&Eg);apply bool_decide_spec in Eg;subst g.
exact(proj1(forallb_forall _ _)Gk f Ig). }
pose proof En as(vs&_&Lk&_);rewrite C in Lk.
exact(YbK(strlit "heap_ptr")8 f Pk vs bf ls rt Lk _ z r Cc Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- rewrite(evaluate_code_invariant _ _ _ _ Run);reflexivity.
Qed.
Lemma YeUW {F}(s t:state 64 F)tab keys nodes order pos size stride cap free next heap:YeTx s tab keys nodes order pos size stride cap free next heap ->code t=code s ->memory t=memory s ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->Ya t(strlit "t")tab ->YeTx t tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)Ct Mt Dt Gt Tt.
split;[rewrite Ct;exact C|].
split;[exact Tt|].
split;[unfold YdQ,Yao,Yl in*;rewrite Mt,Dt;exact Lay|].
split;[unfold Ydj,Yl in*;rewrite Mt,Dt;exact Head|].
split;[unfold Yn in*;rewrite Gt;exact Hp|].
do 8(split;[assumption|]).
intros Fz;destruct(Pool Fz)as(fr&live&rest& (H72&Nd&All&Links) &Sep&Fr&Acc).
exists fr,live,rest;split;[|split;[exact Sep|split;[exact Fr|rewrite Dt;exact Acc]]].
split;[unfold Yao,Yl in*;rewrite Mt,Dt;exact H72|split;[exact Nd|split;[exact All|]]].
exact(YcTw s t nodes _ Links(fun i _=>ltac:(rewrite Mt;reflexivity))).
Qed.
Import QaK Qau Qa8 QGg.
  Definition YGr {F}(e:state 64 F)(hp:word 64)r:=mapped e/\Ya e(strlit "t")(Yq r) /\Yn e hp/\w2n hp<=w2n Yy/\Ybi e hp r.
Lemma YGa:w2n Yy=2952790016. Proof. vm_compute;reflexivity. Qed.
Lemma YeUX:scratchStart=2952790016. Proof. vm_compute;reflexivity. Qed.
Lemma YeUY(nodes i:word 64)cap:sourceBase<=w2n nodes ->w2n nodes+(cap+1)*32<=2952790016 ->aligned 3 nodes=true ->w2n i<=cap ->ordinaryDomain(Yb1 nodes i(n2w 0)).
Proof.
intros Lo Hi Al Ix.
assert(W:w2n(Yb1 nodes i(n2w 0))=w2n nodes+w2n i*32+0)by(rewrite(Ysb nodes i(n2w 0)cap);[reflexivity|change(dimword 64)with 18446744073709551616;lia|exact Ix|vm_compute;reflexivity]).
apply Y5G;[rewrite W;lia|rewrite W,YeUX;lia|].
apply aligned_iff;rewrite W;apply aligned_iff in Al;change(w2n nodes mod 8=0)in Al;change((w2n nodes+w2n i*32+0)mod 8=0).
rewrite N.add_0_r;rewrite N.Div0.add_mod,Al,N.add_0_l,N.Div0.mod_mod;replace(w2n i*32)with((w2n i*4)*8)by lia;rewrite N.Div0.mod_mul;reflexivity.
Qed.
Theorem YeUZ {F}(e:state 64 F)hp r:YGr e hp r ->let a:=table_arrays_at r in let tab:=Yq r in let cap:=Yc5 a in exists pos next live slots,YeTx e tab(array_keys a)(array_nodes a)(array_order a)pos(Yau r)(table_stride r)cap(YsP slots)next hp/\ Ywb e tab(array_nodes a)next live slots/\Yuk pos next slots/\0<w2n next<=cap/\2<=cap/\ sourceBase<=w2n tab/\aligned 3(array_nodes a) /\8<=table_stride r.
Proof.
cbv zeta;intros(M&T&Hp&Hl&Sb&Kw&S8&Ru).
destruct Ru as(Half&Ak&An&Ao&End&pos&next&live&slots&Lay&Head&Pool&Bal&Nx&Bound&Shape).
pose proof Lay as((NL&NR&OR) &KL&KR&P&W&_).
rewrite YGa in Hl,OR.
set(cap:=Yc5(table_arrays_at r))in*.
assert(C2:2<=cap)by(unfold cap,Yc5;lia).
exists pos,next,live,slots;split;[|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact C2|split;[exact Sb|split;[exact An|exact S8]]]]]]].
split;[exact(proj1 M)|split;[exact T|split;[exact Lay|split;[exact Head|split;[exact Hp|]]]]].
split;[lia|split;[rewrite YGa;lia|split;[change(dimword 64)with 18446744073709551616;lia|]]].
split;[unfold Yi9;intros w[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia|].
split;[unfold YjM;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia|].
split;[change(dimword 64)with 18446744073709551616;nia|split;[lia|split;[lia|]]].
destruct slots as[|i rest];cbn[YsP];[intro Z;exfalso;exact(Z eq_refl)|intros _].
exists next,live,rest;split;[exact Pool|].
pose proof Pool as(_&_&All&_);inversion All as[|? ? [Ii _]_];subst.
split;[split;[change(dimword 64)with 18446744073709551616;lia|split;[change(dimword 64)with 18446744073709551616;lia|left;lia]]|].
split;[lia|].
rewrite(proj2 M);apply(YeUY _ _ cap);[lia|lia|exact An|cbn[YsP hd];lia].
Qed.
Import QrZ Qayp QXb Qayo Qat QBM QabG.
Lemma YeUa {F}(s t:state 64 F)tab keys nodes order pos size stride cap:YdQ s tab keys nodes order pos size stride cap ->memory t=memory s ->memaddrs t=memaddrs s ->YdQ t tab keys nodes order pos size stride cap.
Proof. intros L M D;unfold YdQ,Yao,Yl in*;rewrite M,D;exact L. Qed.
Lemma header_transfer {F}(s t:state 64 F)tab free next cap stride:Ydj s tab free next cap stride ->memory t=memory s ->memaddrs t=memaddrs s ->Ydj t tab free next cap stride.
Proof. intros H M D;unfold Ydj,Yl in*;rewrite M,D;exact H. Qed.
Lemma YeUb {F}(s t:state 64 F)tab nodes frontier live slots:Ywb s tab nodes frontier live slots ->memory t=memory s ->memaddrs t=memaddrs s ->Ywb t tab nodes frontier live slots.
Proof.
intros(H72&Nd&All&Links)M D;split;[unfold Yao,Yl in*;rewrite M,D;exact H72|split;[exact Nd|split;[exact All|]]].
exact(YcTw s t nodes _ Links(fun i _=>ltac:(rewrite M;reflexivity))).
Qed.
Theorem YeUc {F}(s t:state 64 F)r hp pos next live slots value ret:let a:=table_arrays_at r in let tab:=Yq r in let cap:=Yc5 a in YeTx s tab(array_keys a)(array_nodes a)(array_order a)pos(Yau r)(table_stride r)cap(YsP slots)next hp ->mapped s ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ywb s tab(array_nodes a)next live slots ->Yuk pos next slots ->0<w2n next<=cap ->2<=cap ->sourceBase<=w2n tab ->aligned 3(array_nodes a) ->8<=table_stride r ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall t':state 64 F,code t'=Yi ->memory t'=memory t ->memaddrs t'=memaddrs t ->FLOOKUP(globals t')(strlit "heap_ptr")=FLOOKUP(globals t)(strlit "heap_ptr") ->Ya t'(strlit "t")tab -> (exists idx,ret=ValWord idx/\w2n idx<=cap) /\ exists pos' free' next',YeTx t' tab(array_keys a)(array_nodes a)(array_order a)pos'(Yau r)(table_stride r)cap free' next' hp.
Proof.
cbv zeta;intros Rd M V Pool Bal Nx C2 Sb An S8 Run t' Ct Mt Dt Gt Tt.
set(cap:=Yc5(table_arrays_at r))in*.
pose proof Rd as(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx1&Gr&PoolR).
pose proof Lay as((NL&NR&OR) &KL&KR&P&W&S0&S8' &S32&S40&S24&S48).
rewrite YGa in Hi,OR.
assert(Pc:w2n pos<cap).
{ unfold Yuk in Bal;destruct(w2n pos=?0)eqn:Pz;[apply N.eqb_eq in Pz;lia|apply N.eqb_neq in Pz;lia]. }
assert(D1:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hp':forall(Gs:globals t=globals s),Yn t' hp)by(intros Gs;unfold Yn in*;rewrite Gt,Gs;exact Hp).
destruct slots as[|i rest];cbn[YsP]in Head,Rd,PoolR.
- assert(Ix:w2n next<=cap)by lia.
pose proof(YeTv s _ _ _ _ _ _ _ _ next Lay Ix Sz)as LL.
pose proof(Yaca s _ next _ _ _ _ _ pos cap value C T V Cap Head LL)as Sep.
pose proof(YacM s t _ hp next cap _ ret C T Head Hp Lo ltac:(rewrite YGa;lia)Cap Fit Large Sep Run)as Head'.
unfold YacH in Head';rewrite(proj2(N.ltb_ge _ _)Ix)in Head'.
assert(Ap0:YnE s(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))pos(Yau r)(table_stride r)cap).
{ unfold YnE,YeUJ,YU;change(dimword 64)with 18446744073709551616.
refine(conj _(conj _(conj _(conj W(conj _(conj _(conj S0(conj S8'(conj S32(conj S40(conj S24 S48)))))))))));try(split;[lia|split;[lia|split;[lia|split;[left;lia|split;[left;lia|left;lia]]]]]);try(left;lia);lia. }
destruct(YeUR s t _ next _ _ _ _ _ pos cap value ret M T V Head Ix Pc Ap0 Run)as(_&_&Rt&Gs&_&Ap1).
specialize(Hp' Gs).
pose proof Ap1 as(_&_&_&_&_&_&T0&T8&T32&T40&T24&T48).
split;[exists next;split;[exact Rt|exact Ix]|].
exists(pos+n2w 1)%w,(n2w 0),(next+n2w 1)%w.
assert(Lay1:YdQ t(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(pos+n2w 1)%w(Yau r)(table_stride r)cap).
{ refine(conj(conj NL(conj NR _))(conj KL(conj KR(conj _(conj W(conj T0(conj T8(conj T32(conj T40(conj T24 T48))))))))));[rewrite YGa;lia|rewrite D1;lia]. }
assert(Dn:w2n(next+n2w 1)%w=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[exact Ct|split;[exact Tt|split;[exact(YeUa t t' _ _ _ _ _ _ _ _ Lay1 Mt Dt)|split;[exact(header_transfer t t' _ _ _ _ _ Head' Mt Dt)|split;[exact Hp'|]]]]].
split;[exact Lo|split;[rewrite YGa;exact Hi|]];do 4(split;[assumption|]).
split;[rewrite Dn;lia|split;[rewrite Dn,D1;intros G;lia|intro Z;exfalso;exact(Z eq_refl)]].
- assert(Ix:w2n next<=cap)by lia.
destruct(Yd4v s t r pos next i rest live value ret Sb An Lay Head Pool Ix Pc M T V Run)as(Rt&Gs&Lay1&Head' &Pool').
specialize(Hp' Gs).
split;[exists i;split;[exact Rt|pose proof Pool as(_&_&All0&_);inversion All0 as[|? ? [Ij0 _]_];lia]|].
exists(pos+n2w 1)%w,(YsP rest),next.
split;[exact Ct|split;[exact Tt|split;[exact(YeUa t t' _ _ _ _ _ _ _ _ Lay1 Mt Dt)|split;[exact(header_transfer t t' _ _ _ _ _ Head' Mt Dt)|split;[exact Hp'|]]]]].
split;[exact Lo|split;[rewrite YGa;exact Hi|]];do 4(split;[assumption|]).
split;[lia|split;[intros G;lia|]].
destruct rest as[|j rest'];cbn[YsP];[intro Z;exfalso;exact(Z eq_refl)|intros _].
exists next,(fun k=>live k \/k=i),rest';split;[exact(YeUb t t' _ _ _ _ _ Pool' Mt Dt)|].
pose proof Pool' as(_&_&All&_);inversion All as[|? ? [Ij _]_];subst.
split;[split;[change(dimword 64)with 18446744073709551616;lia|split;[change(dimword 64)with 18446744073709551616;lia|left;lia]]|].
split;[lia|].
rewrite Dt,(proj1(evaluate_invariants _ _ _ _ Run)),(proj2 M);apply(YeUY _ _ cap);[lia|lia|exact An|cbn[YsP hd];lia].
Qed.
  Definition YeUd(q:prog 64):bool:=match q with|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "htab_new_leaf") ||bool_decide(g=strlit "htab_new_internal") |_=>false end.
Lemma YeUe {F} t(x:state 64 F)p y f args:forallb(fun q=>negb(YeUd q))(subs t)=true ->lreach t x p y ->YN p f args ->halloc f ->False.
Proof.
intros A L H Hf;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K.
destruct p;cbn[YN]in H;try contradiction;destruct H as[->_];cbn[YeUd]in K;destruct Hf as[-> | ->];vm_compute in K;discriminate K.
Qed.
Lemma YeUf {F}(s t:state 64 F)g A:ends_path A=true ->evaluate(If g A panLang.Skip,s)=(None,t) ->t=s.
Proof.
intros Ep E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _);[exfalso;exact(Y5w A Ep s t E)|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;reflexivity.
Qed.
Lemma YeUg {F}(s t:state 64 F)p r:excludes_site YbfH YeUT p=true ->Yqn p=true ->call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")8)p=true ->code s=Yi ->evaluate(p,s)=(r,t) ->memory t=memory s/\FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\memaddrs t=memaddrs s/\code t=code s.
Proof.
intros Ex Cw Gc C Run;destruct rd_checks as(Tab&_).
split;[|split;[|split]].
- apply functional_extensionality_dep;intros a.
assert(Layout:Yft p s a).
{ split;intros e0 value st dst;[intros v0 Reach|intro Reach];pose proof(YaU YbfH YeUT Tab _ _ _ st C Ex Reach)as Imp;discriminate Imp. }
exact(YhE p s a C Layout(p,s)(reached_root _ _)Cw r t Run).
- exact(YbN(strlit "heap_ptr")_(YbK(strlit "heap_ptr")8)p Gc s t r C Run).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- rewrite(evaluate_code_invariant _ _ _ _ Run);reflexivity.
Qed.
Lemma YeUh:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeUi {F}(y:state 64 F)b ls rt:code y=Yi ->QJ.entry_call y(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]b ls rt ->b=Yh guestFn_htab_new_leaf/\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "value")=FLOOKUP(locals y)(strlit "value") /\ FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,YeUh in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "key"))as[v1|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "value"))as[v2|];[|discriminate Args];cbn in Args;injection Args as<-.
destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Example set_checks:forallb(kstrict(strlit "t"))(subs(Yh guestFn_htab_set))=true/\ forallb(kstrict(strlit "value"))(subs(Yh guestFn_htab_set))=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YeUj(a nodes order:word 64)cap:=(w2n a+8<=w2n nodes \/w2n nodes+(cap+1)*32<=w2n a) /\(w2n a+8<=w2n order \/w2n order+(cap+1)*8<=w2n a).
Lemma YeUk {F}(e y:state 64 F)hp r(a:word 64)pos next slots f args b ls rt:let ar:=table_arrays_at r in YeTx e(Yq r)(array_keys ar)(array_nodes ar)(array_order ar)pos(Yau r)(table_stride r)(Yc5 ar)(YsP slots)next hp ->w2n a+8<=w2n hp ->YeUj a(array_nodes ar)(array_order ar)(Yc5 ar) ->code y=Yi ->memory y=memory e ->memaddrs y=memaddrs e ->FLOOKUP(globals y)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") ->FLOOKUP(locals y)(strlit "t")=Some(ValWord(Yq r)) ->In f hfams ->args=Var Local(strlit "t")::List.tl args ->QJ.entry_call y f args b ls rt ->YeU1(set_locals ls(dec_clock y))a.
Proof.
cbv zeta;intros Rd Ah(An&Ao)Cy My Dy Gy Ty If Ae En.
rewrite Ae in En;pose proof(YeTr y f _ _ b ls rt If Cy En)as Tc;rewrite Ty in Tc.
exists(Yq r),(array_keys(table_arrays_at r)),(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),pos,(Yau r),(table_stride r), (Yc5(table_arrays_at r)),(YsP slots),next,hp.
split;[|exact(conj Ah(conj An Ao))].
exact(YeUW e(set_locals ls(dec_clock y))_ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cy(eq_sym(proj1 Rd)))My Dy Gy Tc).
Qed.
Lemma YeUl p f args:YN p f args ->halloc f ->YeUd p=true.
Proof. intros H Hf;destruct p;cbn[YN]in H;try contradiction;destruct H as[->_];destruct Hf as[-> | ->];vm_compute;reflexivity. Qed.
Ltac noalloc L Hc Hf:=exfalso;refine(YeUe _ _ _ _ _ _ _ L Hc Hf);vm_compute;reflexivity.
Ltac atom_bad Ep Hc Hf:=exfalso;pose proof(YeUl _ _ _ Hc Hf)as Mk;rewrite Ep in Mk;vm_compute in Mk;discriminate Mk.
Theorem YeUm {F}(e x:state 64 F)hp r(a:word 64)p f args b ls rt:YGr e hp r ->sok(params(strlit "htab_set"))e ->w2n a+8<=w2n hp ->YeUj a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r)) ->lreach(Yh guestFn_htab_set)e p x ->YN p f args ->halloc f ->QJ.entry_call x f args b ls rt ->YeU1(set_locals ls(dec_clock x))a.
Proof.
intros Sr So Ah Ap L Hc Hf En.
pose proof Sr as(M&T&_&_&_).
destruct(YeUZ e hp r Sr)as(pos&next&live&slots&Rd&Pool&Bal&Nx&C2&Sb&Al&S8).
destruct set_checks as(Kt&Kv).
pose proof(YeTs _ _ _ _ _ Kt L)as Tx;unfold Ya in T;rewrite T in Tx.
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv&Lv&Sv);destruct(YeTA _ Sv)as(value& ->).
pose proof(YeTs _ _ _ _ _ Kv L)as Vx;rewrite Lv in Vx.
assert(If:In f hfams)by(destruct Hf as[-> | ->];cbn;tauto).
assert(Ae:args=Var Local(strlit "t")::List.tl args).
{ pose proof(proj1(forallb_forall _ _)hcalls_checks(strlit "htab_set")ltac:(cbn;tauto))as Hk;cbv beta in Hk.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some(params(strlit "htab_set"),(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
rewrite Fs in Hk;pose proof(proj1(forallb_forall _ _)Hk _(lreach_sub _ _ _ _ L))as Q.
destruct p;cbn[YN]in Hc;try contradiction;destruct Hc as[-> ->];cbn[YeTq]in Q;rewrite YeTp in Q by exact If;cbn in Q; (destruct args as[|a0 rest];[discriminate Q|];destruct a0;try discriminate Q;lazymatch goal with vk:varkind|- _=>destruct vk;try discriminate Q end;apply bool_decide_spec in Q;subst;reflexivity). }
assert(Ce:code e=Yi)by exact(proj1 M).
cbn[Yh guestFn_htab_set body]in L.
apply YmG in L;destruct L as[[E0 _]|(v1&_&_&L)];[atom_bad E0 Hc Hf|].
apply YmG in L;destruct L as[[E0 _]|(v2&_&_&L)];[atom_bad E0 Hc Hf|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply Ygc in L;destruct L as[[Ep _]|(bd1&ls1&rt1&val1&z1&En1&Run1&_&_&L)];[atom_bad Ep Hc Hf|].
destruct(YeUV e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1&G1&D1&C1).
apply YmG in L;destruct L as[[E0 _]|(v3&_&_&L)];[atom_bad E0 Hc Hf|].
set(x2:=set_var(strlit "keys")v3(set_var(strlit "leaf")val1(set_locals(locals e2)z1)))in L.
assert(Mx2:memory x2=memory e/\memaddrs x2=memaddrs e/\FLOOKUP(globals x2)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") /\code x2=Yi).
{ unfold x2;cbn[set_var set_locals memory memaddrs globals code];split;[exact M1|split;[exact D1|split;[exact G1|rewrite C1;exact Ce]]]. }
apply YeE in L;destruct L as[[Ep _]|[L|(x3&E3&L)]];[atom_bad Ep Hc Hf| |].
{ apply YE3 in L;destruct L as[[Ep _]|(g&_&L)];[atom_bad Ep Hc Hf|].
destruct(negb _);[|noalloc L Hc Hf].
apply Ygc in L;destruct L as[[Ep ->]|(bdx&lsx&rtx&vx&zx&_&_&_&_&L)];[|noalloc L Hc Hf].
destruct Mx2 as(Mm&Md&Mg&Mc).
exact(YeUk e x2 hp r a pos next slots f args b ls rt Rd Ah Ap Mc Mm Md Mg Tx If Ae En). }
assert(X3:x3=x2)by(refine(YeUf _ _ _ _ _ E3);vm_compute;reflexivity);subst x3.
apply Ygc in L;destruct L as[[Ep _]|(bd4&ls4&rt4&val4&z4&En4&Run4&_&_&L)];[atom_bad Ep Hc Hf|].
destruct Mx2 as(Mm&Md&Mg&Mc).
destruct(YeUV x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Mc En4 Run4)as(M4&G4&D4&C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
apply YeE in L;destruct L as[[Ep _]|[L|(x5&E5&L)]];[atom_bad Ep Hc Hf|noalloc L Hc Hf|].
assert(X5:x5=x4)by(refine(YeUf _ _ _ _ _ E5);vm_compute;reflexivity);subst x5.
apply Ygc in L;destruct L as[[Ep _]|(bd6&ls6&rt6&val6&z6&En6&Run6&_&_&L)];[atom_bad Ep Hc Hf|].
assert(C4':code x4=Yi)by(unfold x4;cbn[set_var set_locals code];rewrite C4;exact Mc).
destruct(YeUV x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4' En6 Run6)as(M6&G6&D6&C6).
apply YmG in L;destruct L as[[E0 _]|(v7&_&_&L)];[atom_bad E0 Hc Hf|].
apply YmG in L;destruct L as[[E0 _]|(v8&_&_&L)];[atom_bad E0 Hc Hf|].
apply YmG in L;destruct L as[[E0 _]|(v9&_&_&L)];[atom_bad E0 Hc Hf|].
apply YeE in L;destruct L as[[Ep _]|[L|(x10&E10&L)]];[atom_bad Ep Hc Hf|noalloc L Hc Hf|].
lazymatch type of E10 with evaluate(?w,?st)=_=>assert(C9:code st=Yi)by(cbn[set_var set_locals code];rewrite C6;exact C4');destruct(YeUg st x10 w None ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C9 E10)as(M10&G10&D10&C10)end.
cbn[set_var set_locals memory memaddrs globals code]in M10,G10,D10,C10.
assert(Cx:code x10=Yi)by(rewrite C10,C6;exact C4').
assert(Mx:memory x10=memory e)by(rewrite M10,M6;change(memory x4)with(memory z4);rewrite M4;exact Mm).
assert(Dx:memaddrs x10=memaddrs e)by(rewrite D10,D6;change(memaddrs x4)with(memaddrs z4);rewrite D4;exact Md).
assert(Gx:FLOOKUP(globals x10)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"))by(rewrite G10,G6;change(globals x4)with(globals z4);rewrite G4;exact Mg).
apply Ygc in L;destruct L as[[Ep ->]|(bdl&lsl&rtl&vall&zl&Enl&Runl&_&_&L)].
{ exact(YeUk e x10 hp r a pos next slots f args b ls rt Rd Ah Ap Cx Mx Dx Gx Tx If Ae En). }
apply Ygc in L;destruct L as[[Ep ->]|(bdn&lsn&rtn&valn&zn&_&_&_&_&L)];[|noalloc L Hc Hf].
rewrite Ep in Hc;cbn[YN]in Hc;destruct Hc as[<- <-].
rewrite Yua in Tx,Vx by discriminate;change(FLOOKUP(locals x10)(strlit "t")=Some(ValWord(Yq r)))in Tx;change(FLOOKUP(locals x10)(strlit "value")=Some(Val value))in Vx.
destruct(YeUi x10 bdl lsl rtl Cx Enl)as(-> &Vl&Tl).
set(cl:=set_locals lsl(dec_clock x10))in*.
assert(Tcl:Ya cl(strlit "t")(Yq r))by(unfold Ya;rewrite Tl;exact Tx).
pose proof(YeUW e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cx(eq_sym Ce))Mx Dx Gx Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cx|change(memaddrs x10=ordinaryDomain);rewrite Dx;exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vx).
pose proof(YeUb e cl _ _ _ _ _ Pool Mx Dx)as Poolcl.
set(c3:=set_locals ls(dec_clock(set_var(strlit "nl")vall(set_locals(locals x10)zl)))).
assert(Cz:code zl=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cx).
assert(Cc3:code c3=Yi)by exact Cz.
assert(Tc3:Ya c3(strlit "t")(Yq r)).
{ unfold Ya,c3;rewrite(YeTr(set_var(strlit "nl")vall(set_locals(locals x10)zl))(strlit "htab_new_internal")_ _ b ls rt ltac:(cbn;tauto)Cz En).
rewrite Yua by discriminate;exact Tx. }
destruct(YeUc cl zl r hp pos next live slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sb Al S8 Runl c3 Cc3 eq_refl eq_refl eq_refl Tc3)as(_&pos' &free' &next' &Rd3).
exists(Yq r),(array_keys(table_arrays_at r)),(array_nodes(table_arrays_at r)),(array_order(table_arrays_at r)),pos',(Yau r),(table_stride r), (Yc5(table_arrays_at r)),free',next',hp.
exact(conj Rd3(conj Ah Ap)).
Qed.
  Local Transparent Yi.
Local Opaque Yi.
Definition YeUn {F}(en:state 64 F)(a:word 64):=forall p s args b ls rt,reached Ybe en p s ->YN p(strlit "htab_set")args ->QJ.entry_call s(strlit "htab_set")args b ls rt ->exists hp r,YGr(set_locals ls(dec_clock s))hp r/\w2n a+8<=w2n hp/\ YeUj a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r)).
End QnJ.
Module QCO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qbv.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qaq.
Import Quw PlacedSites.
Import QvZ Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QaL QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 QeM Qe2 Qmw Qlj QkS Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 Qko Qj0 QnJ.
Import QU9 QaJT Qlj Qmw QaAi QVE QkS Qe2 QeM QaL QZ QU Qgm QaK Qa8 Qae QcV Qxv QeL QjN Qkm QzA QOO SiteTracker Qey Qau.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma ld1 {F}(s:state 64 F)ex v:eval s(panLang.Load One ex)=Some v ->exists ad,eval s ex=Some(ValWord ad) /\v=Val(memory s ad).
Proof.
intros E;cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate].
destruct(eval s ex)as[vv|]eqn:Ex;[|discriminate];destruct vv as[wl| |];try discriminate;destruct wl as[w].
unfold mem_load,mem_load_f in E;destruct(classical_dec _);[injection E as<-;exists w;split;reflexivity|discriminate].
Qed.
Ltac lk:=repeat first[rewrite YoU|rewrite Yua by discriminate];cbn[set_locals locals].
Ltac nostore L:=apply YJp in L;[discriminate L|intros ? ? Hc;inversion Hc].
Lemma tab_ld {F}(s:state 64 F)tab c v:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->eval s(panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const c]))=Some v ->v=Val(memory s(tab+c)%w).
Proof.
intros Lt E;destruct(ld1 s _ v E)as(ad&A& ->);cbn[eval extra.OPT_MMAP]in A;rewrite Lt in A;cbn in A;injection A as<-.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YeUo {F}(s:state 64 F)nk ik nodes i c dst:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord dst) ->dst=Yb1 nodes i c.
Proof.
intros Hn Hi E;cbn[eval extra.OPT_MMAP]in E;rewrite Hn,Hi in E;cbn in E;injection E as<-.
unfold Yb1;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YeUp {F}(s:state 64 F)nk ik nodes i c v:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->eval s(panLang.Load One(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c]))=Some v ->v=ValWord(match memory s(Yb1 nodes i c)with Word w=>w end).
Proof.
intros Hn Hi E;destruct(ld1 s _ v E)as(ad&A& ->);rewrite(YeUo s nk ik nodes i c ad Hn Hi A).
generalize(memory s(Yb1 nodes i c));intros[w'];reflexivity.
Qed.
Lemma YeUq {F}(s:state 64 F)ok pk order j dst:FLOOKUP(locals s)ok=Some(ValWord order) ->FLOOKUP(locals s)pk=Some(ValWord j) ->eval s(Op asm.Add[Var Local ok;Panop Mul[Var Local pk;panLang.Const(n2w 8)]])=Some(ValWord dst) ->dst=YfR order j.
Proof.
intros Ho Hp E;cbn[eval extra.OPT_MMAP]in E;rewrite Ho,Hp in E;cbn in E;injection E as<-.
unfold YfR;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YeUr:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeUs {F}(y:state 64 F)k b ls rt:code y=Yi ->QJ.entry_call y(strlit "htab_find_leaf")[Var Local(strlit "t");Var Local k]b ls rt ->b=Yh guestFn_htab_find_leaf/\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,YeUr in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)k)as[v1|];[|discriminate Args];cbn in Args;injection Args as<-.
destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
Lemma guard0 {F}(s t:state 64 F)k c:evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))(panLang.Return(panLang.Const c))panLang.Skip,s)=(None,t) ->t=s/\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E;split;[exact(YeUf s t _(panLang.Return(panLang.Const c))eq_refl E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma YeUt {F}(s u:state 64 F)de dv:evaluate(panLang.Store de dv,s)=(None,u) ->locals u=locals s/\code u=code s/\memaddrs u=memaddrs s.
Proof. intros E;destruct(YeTF _ _ _ _ E)as(L&_&Cq&_);split;[exact L|split;[exact Cq|exact(proj1(evaluate_invariants _ _ _ _ E))]]. Qed.
Lemma YeUu {F}(s u:state 64 F)de dv(y:word 64):evaluate(panLang.Store de dv,s)=(None,u) -> (exists dst,eval s de=Some(ValWord dst) /\y<>dst) ->(exists x,eval s dv=Some(ValWord x)) ->memory u y=memory s y.
Proof.
intros E(dst&De&Ne)(x&Dv);destruct(YeTF _ _ _ _ E)as(_&_&_&Mx).
apply Mx;intros dst0 v0 D0 V0;rewrite De in D0;injection D0 as<-;rewrite Dv in V0;injection V0 as<-;exact(conj Ne I).
Qed.
Lemma YeUv {F}(s:state 64 F)ex c v:eval s(Op asm.Sub[ex;panLang.Const c])=Some v ->exists w,eval s ex=Some(ValWord w) /\v=ValWord(w-c)%w.
Proof.
intros E;cbn[eval extra.OPT_MMAP]in E;destruct(eval s ex)as[[[w]| |]|];cbn in E;try discriminate E.
injection E as<-;exists w;split;reflexivity.
Qed.
Lemma kl {F}(s t:state 64 F)k p:evaluate(p,s)=(None,t) ->keeps_local k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof. intros E K;exact(YeN k(p,s)K None t E(or_introl eq_refl)). Qed.
Ltac hdr_bad L Hd:=destruct(store_leaf _ _ _ _ _ _ L)as(-> &_&_);vm_compute in Hd;discriminate Hd.
Definition YeUw(nodes order:word 64)cap(dst:word 64):= (exists i off,w2n i<=cap/\off<32/\dst=Yb1 nodes i(n2w off)) \/(exists j,w2n j<=cap/\dst=YfR order j).
Lemma YeUx tab nodes order cap(a dst:word 64):YmX tab nodes order cap ->YeUj a nodes order cap ->YeUw nodes order cap dst ->a<>dst.
Proof.
intros(Lo&NR&OR)(An&Ao)[(i&off&I&O& ->)|(j&J& ->)]Q.
- assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply(f_equal w2n)in Q;rewrite(Ysb nodes i(n2w off)cap Fit I ltac:(lia)),Of in Q;lia.
- apply(f_equal w2n)in Q;rewrite(YOJ order j cap OR J)in Q;lia.
Qed.
Lemma YeUy {F}(s t:state 64 F)nodes leaf cap: (forall j off,w2n j<=cap ->off<32 ->Yk5 t nodes j off=Yk5 s nodes j off) ->w2n leaf<=cap ->YbXl s nodes leaf cap ->YbXl t nodes leaf cap.
Proof.
intros Same Lc;unfold YbXl;cbv zeta;intros(Pc&Gc&Sc).
rewrite(Same leaf 0 Lc ltac:(lia));rewrite(Same _ 0 Pc ltac:(lia)),(Same _ 8 Pc ltac:(lia)),(Same _ 16 Pc ltac:(lia)).
exact(conj Pc(conj Gc Sc)).
Qed.
Lemma YeUz {F}(s t:state 64 F)nodes leaf cap:memory t=memory s ->YbXl s nodes leaf cap ->YbXl t nodes leaf cap.
Proof. intros M;unfold YbXl,Yk5;rewrite M;exact id. Qed.
Lemma YeV0 tab ns ord cap o j off:YmX tab ns ord cap ->o<88 ->w2n j<=cap ->off<32 ->(tab+n2w o)%w<>Yb1 ns j(n2w off).
Proof.
intros(Lo&NR&OR)Ho J Of Q.
assert(Fit:w2n ns+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt ord);lia).
assert(Ow:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
apply(f_equal w2n)in Q;rewrite Yo in Q by(pose proof(w2n_lt ns);lia).
rewrite(Ysb ns j(n2w off)cap Fit J ltac:(lia)),Ow in Q;lia.
Qed.
Lemma YeV1 tab ns ord cap o j:YmX tab ns ord cap ->o<88 ->w2n j<=cap ->(tab+n2w o)%w<>YfR ord j.
Proof.
intros(Lo&NR&OR)Ho J Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(pose proof(w2n_lt ns);lia).
rewrite(YOJ ord j cap OR J)in Q;lia.
Qed.
Lemma cmp0 {F}(s:state 64 F)e1 e2 a w:eval s(Cmp asm.Equal e1 e2)=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=false ->eval s e1=Some(ValWord a) ->exists b,eval s e2=Some(ValWord b) /\a<>b.
Proof.
intros E N A;cbn[eval]in E;rewrite A in E;destruct(eval s e2)as[[[b]| |]|];cbn in E;try discriminate E.
exists b;split;[reflexivity|];injection E as<-;intro Q;subst b.
rewrite(bd_true(a=a))in N by reflexivity;vm_compute in N;discriminate N.
Qed.
Lemma sib_if {F}(s t:state 64 F)ex a b:evaluate(If(Cmp asm.Equal(Var Local(strlit "s"))(Var Local(strlit "leaf")))(Assign Local(strlit "s")ex)panLang.Skip,s)=(None,t) ->FLOOKUP(locals s)(strlit "s")=Some(ValWord a) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord b) ->memory t=memory s/\(forall k,k<>strlit "s" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ (FLOOKUP(locals t)(strlit "s")=Some(ValWord a) \/(a=b/\exists v,eval s ex=Some v/\FLOOKUP(locals t)(strlit "s")=Some v)).
Proof.
intros E A B;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite A,B in E;cbn in E.
destruct(bool_decide(a=b))eqn:Q;cbn in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|]eqn:V;[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
split;[reflexivity|split;[intros k Nk;apply Yua;intro Q';apply Nk;symmetry;exact Q'|]].
right;split;[apply bool_decide_spec in Q;exact Q|exists v;split;[reflexivity|apply YoU]].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|split;[reflexivity|left;exact A]].
Qed.
Definition YeV2 {F}(e:state 64 F)r:=code e=Yi/\Ya e(strlit "t")(Yq r) /\exists hp,Ybi e hp r.
Theorem YeV3 {F}(e x:state 64 F)r de dv dst:YeV2 e r ->lreach(Yh guestFn_htab_del)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->let ar:=table_arrays_at r in YmX(Yq r)(array_nodes ar)(array_order ar)(Yc5 ar) /\ YeUw(array_nodes ar)(array_order ar)(Yc5 ar)dst.
Proof.
intros(C&T&hp&_&_&_&Ct)L Hd D;cbv zeta.
unfold Ya in T.
set(tab:=Yq r)in*;set(ar:=table_arrays_at r)in*.
unfold YYX in Ct;cbv zeta in Ct.
destruct Ct as(_&_&_&_&_&cur&next&live&slots&_&_&_&_&_&_&Cases).
set(ns:=array_nodes ar)in*;set(ord:=array_order ar)in*;set(cap:=Yc5 ar)in*.
cbn[Yh guestFn_htab_del body]in L.
apply YmG in L;destruct L as[[E0 _]|(v1&_&_&L)];[discriminate E0|].
apply YmG in L;destruct L as[[E0 _]|(v2&_&_&L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply Ygc in L;destruct L as[[E0 _]|(bd1&ls1&rt1&val1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeUV e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C En1 Run1)as(M1&_&D1&C1).
destruct(YeUs e2 _ _ _ _ C En1)as(-> &Tl).
set(c1:=set_locals ls1(dec_clock e2))in*.
assert(Tc1:Ya c1(strlit "t")tab)by(unfold Ya;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x2&E2&L)]];[discriminate E0| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb _);nostore L. }
destruct(guard0 _ _ _ _ E2)as(-> &NZ).
destruct Cases as[(_&Rk&_)|(Pos&root&tag&RI)].
{ pose proof(YcB9 c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR&_&_);destruct IR as(Ar&Cc&S0&S24&S40&S48&S56&Tree&Index).
pose proof Tree as(O&Vr&B&Lf).
destruct(YbXq c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i& -> &Li&Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Lt1:FLOOKUP(locals x1)(strlit "t")=Some(ValWord tab))by(unfold x1,e2;lk;exact T).
assert(Li1:FLOOKUP(locals x1)(strlit "leaf")=Some(ValWord i))by(unfold x1;lk;reflexivity).
apply YmG in L;destruct L as[[E0 _]|(v3&_&_&L)];[discriminate E0|].
set(x3:=set_var(strlit "keys")v3 x1)in L.
apply Ygc in L;destruct L as[[E0 _]|(bd4&ls4&rt4&val4&z4&En4&Run4&_&_&L)];[discriminate E0|].
assert(C3:code x3=Yi)by exact(eq_trans C1 C).
destruct(YeUV x3(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C3 En4 Run4)as(M4&_&D4&C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x3)z4))in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[discriminate E0| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb _);nostore L. }
destruct(guard0 _ _ _ _ E5)as(-> &_).
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Cx4:code x4=Yi)by exact(eq_trans C4 C3).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4,x3;lk;exact Lt1).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4,x3;lk;exact Li1).
apply YmG in L;destruct L as[[E0 _]|(v6&Ev6&_&L)];[discriminate E0|].
pose proof(tab_ld x4 tab _ v6 Lt4 Ev6)as V6;rewrite Mx4 in V6;unfold Yao,Yl in S40;rewrite(proj2 S40)in V6;subst v6.
set(x6:=set_var(strlit "nodes")(ValWord ns)x4)in L.
assert(Ln6:FLOOKUP(locals x6)(strlit "nodes")=Some(ValWord ns))by(unfold x6;lk;reflexivity).
assert(Li6:FLOOKUP(locals x6)(strlit "leaf")=Some(ValWord i))by(unfold x6;lk;exact Li4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply YmG in L;destruct L as[[E0 _]|(v7&Ev7&_&L)];[discriminate E0|].
pose proof(YeUp x6 _ _ ns i _ v7 Ln6 Li6 Ev7)as V7;change(memory x6)with(memory x4)in V7;rewrite Mx4 in V7;change(match memory e(Yb1 ns i(n2w 16))with Word w=>w end)with(Yk5 e ns i 16)in V7;subst v7.
set(pw0:=Yk5 e ns i 16)in*.
assert(Pb:w2n pw0<=cap)by exact(proj1(Lf i Li Tg)).
set(x7:=set_var(strlit "pos")(ValWord pw0)x6)in L.
apply YmG in L;destruct L as[[E0 _]|(v8&Ev8&_&L)];[discriminate E0|].
assert(V8:v8=ValWord(cur-n2w 1)%w).
{ destruct(YeUv _ _ _ _ Ev8)as(w24&E24& ->).
assert(Lt7:FLOOKUP(locals x7)(strlit "t")=Some(ValWord tab))by(unfold x7;lk;exact Lt6).
pose proof(tab_ld x7 tab _ _ Lt7 E24)as V24;change(memory x7)with(memory x4)in V24;rewrite Mx4 in V24.
unfold Yao,Yl in S24;rewrite(proj2 S24)in V24;injection V24 as ->;reflexivity. }
subst v8.
set(last:=(cur-n2w 1)%w)in*.
set(xc:=set_var(strlit "count")(ValWord last)x7)in L.
assert(Mxc:memory xc=memory e)by exact Mx4.
assert(Dxc:memaddrs xc=memaddrs e)by exact Dx4.
assert(Ltc:FLOOKUP(locals xc)(strlit "t")=Some(ValWord tab))by(unfold xc,x7;lk;exact Lt6).
assert(Lnc:FLOOKUP(locals xc)(strlit "nodes")=Some(ValWord ns))by(unfold xc,x7;lk;exact Ln6).
assert(Lic:FLOOKUP(locals xc)(strlit "leaf")=Some(ValWord i))by(unfold xc,x7;lk;exact Li6).
assert(Lpc:FLOOKUP(locals xc)(strlit "pos")=Some(ValWord pw0))by(unfold xc,x7;lk;reflexivity).
assert(Lcc:FLOOKUP(locals xc)(strlit "count")=Some(ValWord last))by(unfold xc;lk;reflexivity).
assert(Lw:w2n last<w2n cur).
{ unfold last;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cur);lia);change(w2n cur-1<w2n cur);lia. }
destruct(Index last Lw)as(mv&Mv&Lmv).
assert(Mb:w2n mv<=cap)by exact(B mv Lmv).
assert(Ib:w2n i<=cap)by exact(B i Li).
apply YeE in L;destruct L as[[E0 _]|[L|(x3s&E3&L)]];[discriminate E0| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb _);[|nostore L].
apply YmG in L;destruct L as[[E0 _]|(v9&Ev9&_&L)];[discriminate E0|].
pose proof(tab_ld xc tab _ v9 Ltc Ev9)as V9;rewrite Mxc in V9;unfold Yao,Yl in S48;rewrite(proj2 S48)in V9;subst v9.
set(x9:=set_var(strlit "order")(ValWord ord)xc)in L.
apply YmG in L;destruct L as[[E0 _]|(v10&Ev10&_&L)];[discriminate E0|].
destruct(ld1 x9 _ v10 Ev10)as(ad&A10& ->).
assert(Lo9:FLOOKUP(locals x9)(strlit "order")=Some(ValWord ord))by(unfold x9;lk;reflexivity).
assert(Lc9:FLOOKUP(locals x9)(strlit "count")=Some(ValWord last))by(unfold x9;lk;exact Lcc).
rewrite(YeUq x9 _ _ ord last ad Lo9 Lc9 A10)in L.
change(memory x9)with(memory xc)in L;rewrite Mxc,Mv in L.
set(x10:=set_var(strlit "moved")(Val(Word mv))x9)in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x11&E11&L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
assert(Lo10:FLOOKUP(locals x10)(strlit "order")=Some(ValWord ord))by(unfold x10;lk;exact Lo9).
assert(Lp10:FLOOKUP(locals x10)(strlit "pos")=Some(ValWord pw0))by(unfold x10,x9;lk;exact Lpc).
rewrite(YeUq x10 _ _ ord pw0 dst Lo10 Lp10 D);split;[exact Ar|right;exists pw0;split;[exact Pb|reflexivity]].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
destruct(YeUt _ _ _ _ E11)as(Lx&_&_).
assert(Ln11:FLOOKUP(locals x11)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx;unfold x10,x9;lk;exact Lnc).
assert(Lm11:FLOOKUP(locals x11)(strlit "moved")=Some(ValWord mv))by(rewrite Lx;unfold x10;lk;reflexivity).
rewrite(YeUo x11 _ _ ns mv _ dst Ln11 Lm11 D);split;[exact Ar|left;exists mv,16;split;[exact Mb|split;[lia|reflexivity]]]. }
assert(Kn3:FLOOKUP(locals x3s)(strlit "nodes")=Some(ValWord ns))by(rewrite(kl _ _(strlit "nodes")_ E3 ltac:(vm_compute;reflexivity));exact Lnc).
assert(Ki3:FLOOKUP(locals x3s)(strlit "leaf")=Some(ValWord i))by(rewrite(kl _ _(strlit "leaf")_ E3 ltac:(vm_compute;reflexivity));exact Lic).
assert(Kt3:FLOOKUP(locals x3s)(strlit "t")=Some(ValWord tab))by(rewrite(kl _ _(strlit "t")_ E3 ltac:(vm_compute;reflexivity));exact Ltc).
apply YeE in L;destruct L as[[E0 _]|[L|(x4s&E4&L)]];[discriminate E0|hdr_bad L Hd|].
destruct(YeUt _ _ _ _ E4)as(Lx4&Cx4s&Dx4s).
apply YeE in L;destruct L as[[E0 _]|[L|(x5s&E5s&L)]];[discriminate E0| |].
2:{ apply YeE in L;destruct L as[[E0 _]|[L|(x6s&E6s&L)]];[discriminate E0| |].
- destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
assert(Ln5:FLOOKUP(locals x5s)(strlit "nodes")=Some(ValWord ns))by(rewrite(kl _ _(strlit "nodes")_ E5s ltac:(vm_compute;reflexivity)),Lx4;exact Kn3).
assert(Li5:FLOOKUP(locals x5s)(strlit "leaf")=Some(ValWord i))by(rewrite(kl _ _(strlit "leaf")_ E5s ltac:(vm_compute;reflexivity)),Lx4;exact Ki3).
rewrite(YeUo x5s _ _ ns i _ dst Ln5 Li5 D);split;[exact Ar|left;exists i,0;split;[exact Ib|split;[lia|reflexivity]]].
- apply YeE in L;destruct L as[[E0 _]|[L|(x7s&E7s&L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
apply YE3 in L;destruct L as[[E0 _]|(w&G&L)];[discriminate E0|];destruct(negb _)eqn:Nb;[hdr_bad L Hd|].
assert(Li4s:FLOOKUP(locals x4s)(strlit "leaf")=Some(ValWord i))by(rewrite Lx4;exact Ki3).
assert(Ln4s:FLOOKUP(locals x4s)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx4;exact Kn3).
assert(Lt4s:FLOOKUP(locals x4s)(strlit "t")=Some(ValWord tab))by(rewrite Lx4;exact Kt3).
assert(Lk3:FLOOKUP(locals x3s)(strlit "count")=Some(ValWord last))by(rewrite(kl _ _(strlit "count")_ E3 ltac:(vm_compute;reflexivity));exact Lcc).
assert(S48c:Yao xc tab 48 ord)by(unfold Yao,Yl;rewrite Dxc,Mxc;exact S48).
assert(Lastc:memory xc(YfR ord last)=Word mv)by(rewrite Mxc;exact Mv).
assert(E3c:evaluate(Y5l,xc)=(None,x3s))by exact E3.
pose proof(YbXb xc x3s tab ns ord pw0 last mv Ltc Lnc Lpc Lcc S48c Lastc E3c)as Changed.
pose proof Ar as(ArL&ArN&ArO).
assert(Tfit:w2n tab+88<=dimword 64)by(pose proof(w2n_lt ns);lia).
assert(Store4:forall y,y<>(tab+n2w 24)%w ->memory x4s y=memory x3s y).
{ intros y Ny;apply(YeUu x3s x4s _ _ y E4).
- exists(tab+n2w 24)%w;split;[cbn[eval extra.OPT_MMAP];rewrite Kt3;cbn;rewrite(proj1 WORD_ADD_0);reflexivity|exact Ny].
- exists last;cbn[eval];exact Lk3. }
assert(R56:memory x4s(tab+n2w 56)%w=Word root).
{ rewrite Store4 by(apply off_ne;[lia|lia|lia|exact Tfit]).
rewrite(proj1(Changed _))by(first[exact(YeV1 tab ns ord cap 56 pw0 Ar ltac:(lia)Pb)|exact(YeV0 tab ns ord cap 56 mv 16 Ar ltac:(lia)Mb ltac:(lia))]).
rewrite Mxc;exact(proj2 S56). }
destruct(cmp0 x4s _ _ i w G Nb ltac:(cbn[eval];exact Li4s))as(b&Eb&Nib).
pose proof(tab_ld x4s tab _ _ Lt4s Eb)as Vb;rewrite R56 in Vb;injection Vb as ->.
pose proof(YbXv e ns root _ cap live tag i Tree Li Tg Nib)as Fe.
pose proof(YeUz e xc ns i cap Mxc Fe)as Fc.
pose proof(YbXm xc x3s tab ns ord pw0 last mv i cap Ar Pb Mb Ib Ltc Lnc Lpc Lcc S48c Lastc Fc E3c)as F3.
assert(Same4:forall j off,w2n j<=cap ->off<32 ->Yk5 x4s ns j off=Yk5 x3s ns j off).
{ intros j off J Of;unfold Yk5;rewrite Store4;[reflexivity|].
intro Q;exact(YeV0 tab ns ord cap 24 j off Ar ltac:(lia)J Of(eq_sym Q)). }
pose proof(YeUy x3s x4s ns i cap Same4 Ib F3)as F4.
unfold YbXl in F4;cbv zeta in F4.
set(pw:=Yk5 x4s ns i 0)in F4;set(gw:=Yk5 x4s ns pw 0)in F4;set(sw:=Yk5 x4s ns pw 8)in F4.
destruct F4 as(Pc&Gc&Sc).
apply YmG in L;destruct L as[[E0 _]|(vp&Evp&_&L)];[discriminate E0|].
rewrite(YeUp x4s _ _ ns i _ vp Ln4s Li4s Evp)in L.
change(match memory x4s(Yb1 ns i(n2w 0))with Word w=>w end)with pw in L.
set(xp:=set_var(strlit "p")(ValWord pw)x4s)in L.
assert(Lnp:FLOOKUP(locals xp)(strlit "nodes")=Some(ValWord ns))by(unfold xp;lk;exact Ln4s).
assert(Lpp:FLOOKUP(locals xp)(strlit "p")=Some(ValWord pw))by(unfold xp;lk;reflexivity).
apply YmG in L;destruct L as[[E0 _]|(vg&Evg&_&L)];[discriminate E0|].
rewrite(YeUp xp _ _ ns pw _ vg Lnp Lpp Evg)in L.
change(match memory xp(Yb1 ns pw(n2w 0))with Word w=>w end)with gw in L.
set(xg:=set_var(strlit "g")(ValWord gw)xp)in L.
apply YmG in L;destruct L as[[E0 _]|(vs&Evs&_&L)];[discriminate E0|].
assert(Lng:FLOOKUP(locals xg)(strlit "nodes")=Some(ValWord ns))by(unfold xg;lk;exact Lnp).
assert(Lpg:FLOOKUP(locals xg)(strlit "p")=Some(ValWord pw))by(unfold xg;lk;exact Lpp).
rewrite(YeUp xg _ _ ns pw _ vs Lng Lpg Evs)in L.
change(match memory xg(Yb1 ns pw(n2w 8))with Word w=>w end)with sw in L.
set(xs:=set_var(strlit "s")(ValWord sw)xg)in L.
assert(Lns:FLOOKUP(locals xs)(strlit "nodes")=Some(ValWord ns))by(unfold xs;lk;exact Lng).
assert(Lps:FLOOKUP(locals xs)(strlit "p")=Some(ValWord pw))by(unfold xs;lk;exact Lpg).
assert(Lgs:FLOOKUP(locals xs)(strlit "g")=Some(ValWord gw))by(unfold xs,xg;lk;reflexivity).
assert(Lss:FLOOKUP(locals xs)(strlit "s")=Some(ValWord sw))by(unfold xs;lk;reflexivity).
assert(Lis:FLOOKUP(locals xs)(strlit "leaf")=Some(ValWord i))by(unfold xs,xg,xp;lk;exact Li4s).
apply YeE in L;destruct L as[[E0 _]|[L|(xs1&Es1&L)]];[discriminate E0| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w1&_&L)];[discriminate E0|];destruct(negb(bool_decide(w1=n2w 0)));nostore L. }
destruct(sib_if xs xs1 _ sw i Es1 Lss Lis)as(Ms1&Ks1&Sv).
assert(Sb:exists s',FLOOKUP(locals xs1)(strlit "s")=Some(ValWord s') /\w2n s'<=cap).
{ destruct Sv as[Sv|(Q&v&Ev&Sv)].
- exists sw;split;[exact Sv|];destruct(classical_dec(sw=i))as[->|Ne];[exact Ib|].
destruct(bool_decide(sw=i))eqn:Q in Sc;[apply bool_decide_spec in Q;contradiction|exact Sc].
- rewrite(YeUp xs _ _ ns pw _ v Lns Lps Ev)in Sv.
change(match memory xs(Yb1 ns pw(n2w 16))with Word w=>w end)with(Yk5 x4s ns pw 16)in Sv.
exists(Yk5 x4s ns pw 16);split;[exact Sv|];rewrite(bd_true(sw=i))in Sc by exact Q;exact Sc. }
destruct Sb as(s' &Ls' &Sb').
assert(Ln1:FLOOKUP(locals xs1)(strlit "nodes")=Some(ValWord ns))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lns).
assert(Lp1:FLOOKUP(locals xs1)(strlit "p")=Some(ValWord pw))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lps).
assert(Lg1:FLOOKUP(locals xs1)(strlit "g")=Some(ValWord gw))by(rewrite Ks1 by(intro Q;vm_compute in Q;discriminate Q);exact Lgs).
apply YeE in L;destruct L as[[E0 _]|[L|(xs2&Es2&L)]];[discriminate E0| |].
{ destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
rewrite(YeUo xs1 _ _ ns s' _ dst Ln1 Ls' D);split;[exact Ar|left;exists s',0;split;[exact Sb'|split;[lia|reflexivity]]]. }
destruct(YeUt _ _ _ _ Es2)as(Lx2&_&_).
apply YeE in L;destruct L as[[E0 _]|[L|(xs3&Es3&L)]];[discriminate E0| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w1&_&L)];[discriminate E0|];destruct(negb(bool_decide(w1=n2w 0)));[hdr_bad L Hd|].
assert(Ln2:FLOOKUP(locals xs2)(strlit "nodes")=Some(ValWord ns))by(rewrite Lx2;exact Ln1).
assert(Lg2:FLOOKUP(locals xs2)(strlit "g")=Some(ValWord gw))by(rewrite Lx2;exact Lg1).
apply YE3 in L;destruct L as[[E0 _]|(w2&_&L)];[discriminate E0|];destruct(negb(bool_decide(w2=n2w 0)));destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);rewrite(YeUo xs2 _ _ ns gw _ dst Ln2 Lg2 D);split;try exact Ar;left; [exists gw,8|exists gw,16];(split;[exact Gc|split;[lia|reflexivity]]). }
assert(Ln3:FLOOKUP(locals xs3)(strlit "nodes")=Some(ValWord ns))by(rewrite(kl _ _(strlit "nodes")_ Es3 ltac:(vm_compute;reflexivity)),Lx2;exact Ln1).
assert(Lp3:FLOOKUP(locals xs3)(strlit "p")=Some(ValWord pw))by(rewrite(kl _ _(strlit "p")_ Es3 ltac:(vm_compute;reflexivity)),Lx2;exact Lp1).
apply YeE in L;destruct L as[[E0 _]|[L|(xs4&Es4&L)]];[discriminate E0| |hdr_bad L Hd].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
rewrite(YeUo xs3 _ _ ns pw _ dst Ln3 Lp3 D);split;[exact Ar|left;exists pw,0;split;[exact Pc|split;[lia|reflexivity]]].
Qed.
  Example del_shape:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_del"))(Yh guestFn_htab_del)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeV4:FLOOKUP Yi(strlit "htab_del")=Some(params(strlit "htab_del"),(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YeV5 {F}(en:state 64 F)(a:word 64):=forall p s args b ls rt,reached Ybe en p s ->YN p(strlit "htab_del")args ->QJ.entry_call s(strlit "htab_del")args b ls rt ->exists r,YeV2(set_locals ls(dec_clock s))r/\ YeUj a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r)).
End QCO.
Module Qayq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaK Qau Qat Qa8 QU QJ.
Open Scope N_scope.
Import QavU Qg7 QaC QZ QaT QnJ QQ QaH.
Theorem YeV6 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab base len a:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->YS bs pl rows n bo arr tx log builder fence first base len ->YC base len a ->mapped s ->Ya s(strlit "t")tab ->exists hp r,YGr s hp r/\ w2n a+8<=w2n hp/\ YeUj a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r)).
Proof.
intros R Member Slot Own(Lo&Hi)M T.
destruct(YeEG s bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)as(hp&r&H&Limit& <- &Ready&Apart&Bounds).
destruct(Bounds _ _ Own)as(_&_&End).
destruct(proj1(YfK _ _)Apart base len Own)as(_&_&Ns&Os).
exists hp,r;split;[unfold YGr;auto 8|split;[lia|]].
unfold YeUj,YU in*;intuition lia.
Qed.
End Qayq.
Module Qayr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qau Qat Qa8 QJ.
Open Scope N_scope.
Import Qg7 QaC QaT QnJ QaH QCO.
Import panLang.
Import Ast.
Import QT SiteTracker Qas QbG QcP QbU.
Lemma YeV7 bs pl rows n bo arr tx log builder fence first a:w2n(builder_base builder)<=w2n a ->w2n a+8<=w2n(YqX builder tx) ->exists b len,YS bs pl rows n bo arr tx log builder fence first b len/\ YC b len a.
Proof.
intros Low High;exists(builder_base builder),(w2n(YqX builder tx)-w2n(builder_base builder)).
split.
- unfold YS,Yaj,YdF,YbC.
left;left;right;right;right;right;left;auto.
- unfold YC;lia.
Qed.
End Qayr.
Module Qays.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QzA QaK Qau Qat Qa8 QU QJ.
Open Scope N_scope.
Import QavU Qg7 QaC QZ QaT.
Theorem YeV8 {F}(s e:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab base len a:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab ->YS bs pl rows n bo arr tx log builder fence first base len ->YC base len a ->Ya e(strlit "t")tab ->YeTt a e.
Proof.
intros R Member Slot Own(Lo&Hi)T.
destruct(YeEG s bs pl rows n bo arr tx log builder msg fence first o row tab R Member Slot)as(hp&r&H&Limit& <- &Ready&Apart&_).
assert(Header:YV r(Yq r)88)by(left;auto).
specialize(Apart _ _ _ _ Own Header);unfold YU in Apart.
destruct Ready as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&_).
destruct Lay as((Tab&Nodes&Ord) &_).
exists(Yq r);split;[exact T|split;[lia|pose proof(w2n_lt hp);lia]].
Qed.
End Qays.
Module QOW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QzA QaK Qau Qa8 QU QJ.
Open Scope N_scope.
Import Qg7 QZ QaT QnJ QQ QaH QCO Qayq.
Import panLang.
Import Ast.
Import QT SiteTracker Qas.
Import Qayr Qays Qab.
Definition builder_table_at {F}(s:state 64 F)(lo buf:word 64):Prop:=exists bs pl rows n bo arr tx log builder msg fence first o row tab,Yam s bs pl rows n bo arr tx log builder msg fence first/\ List.In row(owner_rows o) /\ Yl s(owner_record o bs tx msg)(record_offset row)=panSem.Word tab/\ Ya s(strlit "t")tab/\ w2n(builder_base builder)<=w2n lo/\ w2n buf<=w2n(YqX builder tx).
Theorem YeV9 {F}(s:state 64 F)lo buf a:builder_table_at s lo buf ->mapped s ->w2n lo<=w2n a ->w2n a+8<=w2n buf ->YeTt a s/\ exists hp r,YGr s hp r/\ YeV2 s r/\ w2n a+8<=w2n hp/\ YeUj a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r)).
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&o&row&tab&R&Row&Slot&T&L&H)M Low High.
destruct(YeV7 bs pl rows n bo arr tx log builder fence first a ltac:(lia)ltac:(lia))as(b&len&Region&In).
split;[exact(YeV8 s s bs pl rows n bo arr tx log builder msg fence first o row tab b len a R Row Slot Region In T)|].
destruct(YeV6 s bs pl rows n bo arr tx log builder msg fence first o row tab b len a R Row Slot Region In M T)as(hp&r&Ready&Bound&Apart).
exists hp,r;split;[exact Ready|split;[|auto]].
destruct Ready as(_&Tab&_&_&Reuse);split;[exact(proj1 M)|split;[exact Tab|exists hp;exact Reuse]].
Qed.
End QOW.
Module QHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qbv.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaq Qac Qaf.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qe6 Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QzA QnJ QCO QOW SiteTracker QJ Qaq Qac QN Qbv QQ Qgm Qa8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition YeVA(q:prog 64):bool:=match q with|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "htab_set") ||bool_decide(g=strlit "htab_del") |_=>false end.
Example hfam_no_sd:forallb(fun g=>match FLOOKUP Yi g with|Some(_,(bd,_))=>forallb(fun q=>negb(YeVA q))(subs bd) |None=>false end)hfams=true.
Proof. vm_compute;reflexivity. Qed.
Lemma sd_ext {F}(en:state 64 F)p s f args:code en=Yi ->reached Ybe en p s ->YN p f args ->f=strlit "htab_set" \/f=strlit "htab_del" ->ext_call en p s.
Proof.
intros C R Hc Hf.
destruct(YPj _ _ _ _ R)as[Lr|(p' &s' &g&args' &b' &ls' &rt' &R' &Hc' &En' &Lb)];[left;exact Lr|].
destruct(classic(In g hfams))as[Ig|Ng];[|right;exists p',s',g,args',b',ls',rt';auto].
exfalso;pose proof(YJ _ _ C _ _ R')as Cs'.
destruct(YeTm s' g args' b' ls' rt' Ig Cs' En')as((ps&rf&Fg) &_).
pose proof(proj1(forallb_forall _ _)hfam_no_sd g Ig)as K;cbv beta in K;rewrite Fg in K.
pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ Lb))as Q.
destruct p;cbn[YN]in Hc;try contradiction;destruct Hc as[->_];cbn[YeVA]in Q;destruct Hf as[-> | ->];vm_compute in Q;discriminate Q.
Qed.
    Definition YeVB {F}(c:state 64 F)(buf:word 64):=exists hp r,YGr c hp r/\w2n buf<=w2n(Yq r).
Lemma YeVC {F}(c:state 64 F)buf a:YeVB c buf ->w2n a+8<=w2n buf ->YeTt a c/\exists hp r,YGr c hp r/\YeV2 c r/\w2n a+8<=w2n hp/\ YeUj a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r)).
Proof.
intros(hp&r&Sr&Hb)A.
pose proof Sr as(M&T&_&_&Ru);pose proof Ru as(Sb&Kw&S8&Ct).
unfold YYX in Ct;cbv zeta in Ct.
destruct Ct as(_&_&_&_&Oh&pos&next&live&slots&Lay&_).
pose proof Lay as((NL&NR&OR) &_).
pose proof(w2n_lt(array_nodes(table_arrays_at r)))as Nw.
split;[exists(Yq r);split;[exact T|split;[left;lia|lia]]|].
exists hp,r;split;[exact Sr|split;[split;[exact(proj1 M)|split;[exact T|exists hp;exact Ru]]|split;[lia|split;left;lia]]].
Qed.
  Definition YeVD {F}(en:state 64 F)(lo buf:word 64):=forall p s f args b ls rt,ext_call en p s ->YN p f args ->In f hfams ->QJ.entry_call s f args b ls rt ->builder_table_at(set_locals ls(dec_clock s))lo buf \/YeVB(set_locals ls(dec_clock s))buf.
Theorem YeVE {F}(en:state 64 F)lo buf a:mapped en ->YeVD en lo buf ->w2n lo<=w2n a ->w2n a+8<=w2n buf ->YeTu en a/\YeUn en a/\YeV5 en a.
Proof.
intros M Be Lo Hi.
assert(Facts:forall p s f args b ls rt,ext_call en p s ->YN p f args ->In f hfams ->QJ.entry_call s f args b ls rt ->YeTt a(set_locals ls(dec_clock s)) /\exists hp r,YGr(set_locals ls(dec_clock s))hp r/\YeV2(set_locals ls(dec_clock s))r/\ w2n a+8<=w2n hp/\YeUj a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r))).
{ intros p s f args b ls rt X Hc If En.
assert(Ms:mapped s).
{ destruct X as[L|(p' &s' &g&args' &b' &ls' &rt' &R' &_&_&En' &L)].
- exact(path_mapped _ _ _ _ M(Yaa _ _ _ _ L)).
- pose proof(path_mapped _ _ _ _ M R')as M'.
refine(path_mapped _ _ _ _ _(Yaa _ _ _ _ L));destruct M' as(C' &D');split;[exact C'|exact D']. }
assert(Mc:mapped(set_locals ls(dec_clock s)))by(destruct Ms as(C' &D');split;[exact C'|exact D']).
destruct(Be p s f args b ls rt X Hc If En)as[Bt|Lr];[exact(YeV9 _ lo buf a Bt Mc Lo Hi)|exact(YeVC _ buf a Lr Hi)]. }
split;[|split].
- intros p s f args b ls rt X Hc If En;exact(proj1(Facts p s f args b ls rt X Hc If En)).
- intros p s args b ls rt R Hc En.
destruct(Facts p s _ args b ls rt(sd_ext en p s _ args(proj1 M)R Hc(or_introl eq_refl))Hc ltac:(cbn;tauto)En)as(_&hp&r&Sr&_&Ah&Ap).
exists hp,r;auto.
- intros p s args b ls rt R Hc En.
destruct(Facts p s _ args b ls rt(sd_ext en p s _ args(proj1 M)R Hc(or_intror eq_refl))Hc ltac:(cbn;tauto)En)as(_&hp&r&_&Dr&_&Ap).
exists r;auto.
Qed.
End QHQ.
Module QHU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT QU Qaa QaE Qit QeG QQ Qac QbG Qab QJ QkY QaK Qat Qae Qad.
Open Scope N_scope.
Theorem YeVF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Yyo s t hp log ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&Layout)Ptr Stop Al Span Before After BG TG Domain Byte Write.
pose proof(proj1 Layout)as Heap;unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
change(Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(_&_&_&BsTx&TxFence&Fence&Msg&First&_&_&_&_&_&Group&_).
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
exists stop,old,fresh,warm.
apply(YrW s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout Stop Al Span BG TG Domain Byte).
intros a Cell;apply Write;[exact(Yt4 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout a Cell)|].
destruct Cell as[B|[T|[M|(r&b&len&In&Seg&Cell)]]].
- unfold YC in B;lia.
- unfold YC in T;lia.
- unfold YC in M;lia.
- destruct(proj1 Group r In)as(_&Apart).
specialize(Apart log YP b len Own Seg).
unfold YU in Apart;unfold YC in Cell;lia.
Qed.
Theorem YeVG {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:let R:=fun z=>Yam z bs pl rows n bo arr tx log builder msg fence first in mapped start ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en last v,reached root start(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return v),last) /\ Yj t=Yj last/\ R en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")value/\ (forall off,off+8<=72 ->Yl en tx off=Yl s tx off) /\ (forall a,w2n Yy<=w2n a ->memory en a=memory s a).
Proof.
intros R Map Tables Before After Log Cap Tab Key Value Visit Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YEG root start s t hp log tab key value ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)Log Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&T&K&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yn en stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(In:R en).
{ apply(YeVF s en bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Al Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros a Low Away;exact(Frame a(or_introl Low)Away). }
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
exists en,last,v;repeat first[assumption|split].
- intros off Fit;unfold Yl.
apply Frame.
+left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros a High;apply Frame;[right|];lia.
Qed.
End QHU.
Module QCF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaq.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qax SiteTracker.
Import QuY Qj4 QeL QrD QwC QeZ Qo7 Qey Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu Qxv QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qey Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QU QaK Qw8 Qit QDB QaE Qad Qax QeZ Qbb Qlp Qec QbL Qbc QHU QkY QjN Qkm QeL Qxv Qey QCO Qaa Qo3.
Import alignment.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma call_leaf {F} f args(e:state 64 F)q y:lreach(panLang.Call(Some(None,None))f args)e q y ->q=panLang.Call(Some(None,None))f args/\y=e.
Proof. induction 1 as[|p s q u R IH C];[split;reflexivity|destruct IH as[-> ->];inversion C]. Qed.
Definition YZT(g:funname)(q:prog 64):bool:=match q with panLang.Call _ h _|DecCall _ _ h _ _=>bool_decide(h=g) |_=>false end.
Lemma YkU {F} t(x:state 64 F)p y g args:forallb(fun q=>negb(YZT g q))(subs t)=true ->lreach t x p y ->YN p g args ->False.
Proof.
intros A L H;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K.
destruct p;cbn[YN]in H;try contradiction;destruct H as[->_];cbn[YZT]in K;rewrite bd_true in K by reflexivity;discriminate K.
Qed.
Ltac ncall E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[contradiction Hc|(destruct Hc as[Q _];vm_compute in Q;discriminate Q)].
Lemma YeVH(log n:word 64):w2n log+YP<=dimword 64 ->w2n n<YbO ->w2n(YhD log n)=w2n log+w2n n*32/\w2n(YhD log n)+32<=w2n log+YP.
Proof.
intros Fit Nn;unfold YP,YbO in*.
assert(E:w2n(YhD log n)=w2n log+w2n n*32).
{ unfold YhD,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64))with 32;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;reflexivity. }
split;[exact E|rewrite E;lia].
Qed.
Lemma jstep {F}(x x':state 64 F)off dv(slot log w:word 64):evaluate(panLang.Store(Yd2j off)dv,x)=(None,x') ->Ya x(strlit "r")slot ->eval x dv=Some(ValWord w) ->off<32 ->w2n log<=w2n slot ->w2n slot+32<=w2n log+YP ->w2n log+YP<=dimword 64 ->locals x'=locals x/\globals x'=globals x/\code x'=code x/\memaddrs x'=memaddrs x/\be x'=be x/\ forall a,~(w2n log<=w2n a<w2n log+YP) ->memory x' a=memory x a.
Proof.
intros E R V O Lo Hi Fit;destruct(YeTF _ _ _ _ E)as(Lc&Gc&Cc&Mx).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
split;[exact Lc|split;[exact Gc|split;[exact Cc|split;[exact Dm|split;[exact Bm|]]]]].
intros a Out;apply Mx;intros dst v D V';rewrite(Yd2n x slot off R)in D;injection D as<-;rewrite V in V';injection V' as<-.
split;[|exact I];intro Q;apply Out;subst a;rewrite Yo by(unfold YP,YbO in*;lia);lia.
Qed.
Lemma YeVI {F}(x x':state 64 F)n:FLOOKUP(globals x)(strlit "journal_n")=Some(ValWord n) ->evaluate(journal_increment,x)=(None,x') ->x'=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)x.
Proof.
intros Nz Inc;unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval x(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc].
Qed.
Lemma YeVJ {F}(s t:state 64 F)cap c:code s=Yi ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord cap) ->evaluate(If(Cmp asm.NotLower(Var Global(strlit "journal_n"))(Var Global(strlit "journal_cap"))) (panLang.Call(Some(None,None))(strlit "trap_with")[Const c])panLang.Skip,s)=(None,t) ->t=s/\exists n,FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\w2n n<w2n cap.
Proof.
intros C Cap E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Cap in E.
destruct(FLOOKUP(globals s)(strlit "journal_n"))as[[[n]| |]|]eqn:N in E;try discriminate E.
destruct(word_lo n cap)eqn:B.
- assert(L:asm.word_cmp asm.NotLower n cap=false)by(change(negb(word_lo n cap)=false);now rewrite B).
cbn[ValWord]in E;rewrite L in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;split;[reflexivity|exists n;split;[exact N|exact(proj1(WORD_LO n cap)B)]].
- assert(L:asm.word_cmp asm.NotLower n cap=true)by(change(negb(word_lo n cap)=true);now rewrite B).
cbn[ValWord]in E;rewrite L in E;exfalso;exact(Ya8D s t _ None C E).
Qed.
Definition jinv {F}(x s:state 64 F)(tab ov hp slot log:word 64)(oy:word 64)gs:=FLOOKUP(locals x)(strlit "t")=Some(ValWord tab) /\FLOOKUP(locals x)(strlit "old")=Some(panSem.RStruct[ValWord ov;ValWord oy]) /\ FLOOKUP(locals x)(strlit "kc")=Some(ValWord hp) /\FLOOKUP(locals x)(strlit "r")=Some(ValWord slot) /\globals x=gs/\code x=Yi/\ memaddrs x=memaddrs s/\be x=be s/\forall a,w2n a+8<=w2n hp ->~(w2n log<=w2n a<w2n log+YP) ->memory x a=memory s a.
Lemma YeVK {F}(x x' s:state 64 F)tab ov oy hp slot log gs off dv w:jinv x s tab ov hp slot log oy gs ->evaluate(panLang.Store(Yd2j off)dv,x)=(None,x') ->eval x dv=Some(ValWord w) ->off<32 ->w2n log<=w2n slot ->w2n slot+32<=w2n log+YP ->w2n log+YP<=dimword 64 ->jinv x' s tab ov hp slot log oy gs.
Proof.
intros(Lt&Lo&Lk&Lr&G&C&D&B&Mo)E V O Lw Hw Fit.
destruct(jstep x x' off dv slot log w E Lr V O Lw Hw Fit)as(L' &G' &C' &D' &B' &M').
unfold jinv;rewrite L',G',C',D',B';repeat split;try assumption.
intros a Low Out;rewrite(M' a Out);exact(Mo a Low Out).
Qed.
Ltac jst I L Hc nx Ex off SL SH LogFit:=apply YeE in L;destruct L as[[E0 _]|[L|(nx&Ex&L)]];[ncall E0 Hc|apply YJp in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|];let Vq:=fresh "Vq" in let wq:=fresh "wq" in let I2:=fresh "I2" in lazymatch type of Ex with evaluate(panLang.Store _ ?dv,?x0)=_=>assert(Vq:exists w,eval x0 dv=Some(ValWord w))by(pose proof I as(Ltq&Loq&Lkq&_);cbn[eval];first[eexists;exact Ltq|eexists;exact Lkq|rewrite Loq;eexists;reflexivity|eexists;reflexivity])end;destruct Vq as(wq&Vq);pose proof(YeVK _ nx _ _ _ _ _ _ _ _ off _ wq I Ex Vq ltac:(lia)SL SH LogFit)as I2;clear I;rename I2 into I.
Theorem YeVL {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab hp p args:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->lreach(Yh guestFn_jset)s p y ->YN p(strlit "htab_set")args ->Yam y bs pl rows n bo arr tx log builder msg fence first/\Ya y(strlit "t")tab/\ Yyo s y hp log/\mapped y.
Proof.
intros M Rs Hp Before After J Cap T L Hc.
pose proof Rs as(hp0&old0&fresh0&warm0&Ptr0&Al0&Hi0&_).
unfold Yn in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1 M)as C;unfold Ya in T.
assert(LogFit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_jset body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&S1&_&L)];[ncall E0 Hc|].
destruct(YIh v1 S1)as(ox&oy& ->).
pose proof En1 as(vs1&_&Lk1&_);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x2&E2&L)]];[ncall E0 Hc|exfalso;refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(E2':evaluate(journal_guard,x1)=(None,x2))by(rewrite<-E2;f_equal;f_equal;vm_compute;reflexivity).
destruct(Yd2q x1 x2 _ C1 ltac:(rewrite Gx1;exact Cap)E2')as(-> &n0&N0&Room).
change(w2n n0<YbO)in Room.
apply YmG in L;destruct L as[[E0 _]|(v3&Ev3&_&L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad&_& ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes&V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply Ygc in L;destruct L as[[E0 _]|(b4&ls4&rt4&v4&z4&En4&Run4&_&_&L)];[ncall E0 Hc|].
pose proof En4 as(vs4&A4&Lk4&_).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite YoU in A4;cbn in A4;injection A4 as<-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,Yez in Lk4.
destruct(_&&_)%bool in Lk4;[injection Lk4 as<- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY|++list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:Ya c4(strlit "n")bytes)by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX c4 z4 bytes v4 C1 Hn Run4)as(p0&Pp&Room4&Lim4& -> &Mem4&G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as<-.
set(stop:=Yab hp bytes)in*.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s|+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s|+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1|+(strlit "heap_ptr",ValWord stop)=globals s|+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4&_&B4&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0&_);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite YGa in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qlp.globals_check_sound _ YB0(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(C5:code x5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply YmG in L;destruct L as[[E0 _]|(v6&Ev6&_&L)];[ncall E0 Hc|].
pose proof(Yd2r x5 log n0 J5 N5)as Es;change(eval x5 Yd2p=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as<-.
set(slot:=YhD log n0)in*.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(YeVH log n0 LogFit Room)as(SE&SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply YeE in L;destruct L as[[E0 _]|[L|(xi&Ei&L)]];[ncall E0 Hc|apply YJp in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt&_&_&_&G&Cx&Dx&Bx&Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(YeVI x10 xi n0 N10 Ei)as ->.
apply YeE in L;destruct L as[[E0 _]|[L|(xr&_&L)]];[ncall E0 Hc| |apply YJp in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
set(yy:=set_global(strlit "journal_n")(ValWord(n0+n2w 1)%w)x10).
assert(Gy:forall k,k<>strlit "journal_n" ->k<>strlit "heap_ptr" ->FLOOKUP(globals yy)k=FLOOKUP(globals s)k).
{ intros k N1 N2;unfold yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite G;exact(Go k N2). }
split;[|split;[exact Lt|split;[exact Mo|split;[exact Cx|change(memaddrs x10=ordinaryDomain);rewrite Dx;exact(proj2 M)]]]].
apply(YeVF s yy bs pl rows n bo arr tx log builder msg fence first hp stop Rs Hp).
- unfold Yn,yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|].
rewrite G,G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,Yab;apply aligned_align.
- rewrite YGa;lia.
- exact Before.
- exact After.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- exact Dx.
- exact Bx.
- exact Mo.
Qed.
Theorem YeVM {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab hp p args:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->lreach(Yh guestFn_jdel)s p y ->YN p(strlit "htab_del")args ->Yam y bs pl rows n bo arr tx log builder msg fence first/\Ya y(strlit "t")tab/\ Yyo s y hp log/\mapped y.
Proof.
intros M Rs Hp Before After J Cap T L Hc.
pose proof Rs as(hp0&old0&fresh0&warm0&Ptr0&Al0&Hi0&_).
unfold Yn in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(proj1 M)as C;unfold Ya in T.
assert(LogFit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_jdel body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&S1&_&L)];[ncall E0 Hc|].
destruct(YIh v1 S1)as(ox&oy& ->).
pose proof En1 as(vs1&_&Lk1&_);unfold lookup_code in Lk1;rewrite C in Lk1.
pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs1 b1 ls1 rt1 Lk1(set_locals ls1(dec_clock s))z1 _ C Run1)as Data.
injection Data as Mem1 Gl1.
set(x1:=set_var(strlit "old")(panSem.RStruct[ValWord ox;ValWord oy])(set_locals(locals s)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(Gx1:globals x1=globals s)by exact Gl1.
assert(Mx1:memory x1=memory s)by exact Mem1.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x1' &E1' &L)]];[ncall E0 Hc|exfalso;refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
assert(X1:x1'=x1)by exact(YeUf x1 x1' _(panLang.Return(Const(n2w 0)))eq_refl E1').
subst x1'.
apply YeE in L;destruct L as[[E0 _]|[L|(x2&E2&L)]];[ncall E0 Hc|exfalso;refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity|].
destruct(YeVJ x1 x2 _ _ C1 ltac:(rewrite Gx1;exact Cap)E2)as(-> &n0&N0&Room).
change(w2n n0<YbO)in Room.
apply YmG in L;destruct L as[[E0 _]|(v3&Ev3&_&L)];[ncall E0 Hc|].
destruct(ld1 x1 _ v3 Ev3)as(ad&_& ->).
assert(V3:exists bytes,Val(memory x1 ad)=ValWord bytes)by(destruct(memory x1 ad)as[w];exists w;reflexivity).
destruct V3 as(bytes&V3);rewrite V3 in L.
set(x3:=set_var(strlit "klen")(ValWord bytes)x1)in L.
apply Ygc in L;destruct L as[[E0 _]|(b4&ls4&rt4&v4&z4&En4&Run4&_&_&L)];[ncall E0 Hc|].
pose proof En4 as(vs4&A4&Lk4&_).
cbn[extra.OPT_MMAP eval]in A4;unfold x3 in A4;rewrite YoU in A4;cbn in A4;injection A4 as<-.
unfold lookup_code in Lk4;change(code x3)with(code x1)in Lk4;rewrite C1,Yez in Lk4.
destruct(_&&_)%bool in Lk4;[injection Lk4 as<- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY|++list.ZIP(List.map fst[(strlit "n",One)],[ValWord bytes]))(dec_clock x3))in Run4.
assert(Hn:Ya c4(strlit "n")bytes)by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX c4 z4 bytes v4 C1 Hn Run4)as(p0&Pp&Room4&Lim4& -> &Mem4&G4).
change(FLOOKUP(globals x1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite Gx1,Hp in Pp;injection Pp as<-.
set(stop:=Yab hp bytes)in*.
specialize(Room4 Hi0).
set(x4:=set_var(strlit "kc")(ValWord hp)(set_locals(locals x3)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C1).
assert(Gx4:globals x4=globals s|+(strlit "heap_ptr",ValWord stop))by(change(globals z4=globals s|+(strlit "heap_ptr",ValWord stop));rewrite G4;change(globals x1|+(strlit "heap_ptr",ValWord stop)=globals s|+(strlit "heap_ptr",ValWord stop));rewrite Gx1;reflexivity).
assert(Mx4:memory x4=memory s)by(change(memory z4=memory s);rewrite Mem4;exact Mx1).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4&_&B4&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[ncall E0 Hc| |].
{ destruct(call_leaf _ _ _ _ _ L)as(E0&_);ncall E0 Hc. }
assert(Lkc:eval x4(Var Local(strlit "kc"))=Some(ValWord hp))by(cbn[eval];unfold x4;lk;reflexivity).
assert(Lkl:eval x4(Var Local(strlit "klen"))=Some(ValWord(n2w(w2n bytes))))by(rewrite n2w_w2n;cbn[eval];unfold x4,x3;lk;reflexivity).
rewrite YGa in Lim4,Hi0.
pose proof(copy_call_range x4 x5 _ _ _ hp(w2n bytes)C4 Lkc Lkl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)E5)as W5.
assert(G5:globals x5=globals x4).
{ exact(Qlp.globals_check_sound _ YB0(panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "kc");Var Local(strlit "key");Var Local(strlit "klen")])eq_refl x4 x5 None C4 E5). }
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(C5:code x5=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ E5)C4).
assert(Lt5:FLOOKUP(locals x5)(strlit "t")=Some(ValWord tab))by(rewrite(kl _ _(strlit "t")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;exact T).
assert(Lo5:FLOOKUP(locals x5)(strlit "old")=Some(panSem.RStruct[ValWord ox;ValWord oy]))by(rewrite(kl _ _(strlit "old")_ E5 ltac:(vm_compute;reflexivity));unfold x4,x3,x1;lk;reflexivity).
assert(Lk5:FLOOKUP(locals x5)(strlit "kc")=Some(ValWord hp))by(rewrite(kl _ _(strlit "kc")_ E5 ltac:(vm_compute;reflexivity));unfold x4;lk;reflexivity).
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
assert(J5:FLOOKUP(globals x5)(strlit "journal")=Some(ValWord log))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J).
assert(N5:FLOOKUP(globals x5)(strlit "journal_n")=Some(ValWord n0))by(rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-Gx1;exact N0).
apply YmG in L;destruct L as[[E0 _]|(v6&Ev6&_&L)];[ncall E0 Hc|].
pose proof(Yd2r x5 log n0 J5 N5)as Es;change(eval x5 Yd2p=Some v6)in Ev6;rewrite Es in Ev6;injection Ev6 as<-.
set(slot:=YhD log n0)in*.
set(x6:=set_var(strlit "r")(ValWord slot)x5)in L.
destruct(YeVH log n0 LogFit Room)as(SE&SH);fold slot in SE,SH.
assert(SL:w2n log<=w2n slot)by lia.
assert(I6:jinv x6 s tab ox hp slot log oy(globals x5)).
{ unfold jinv,x6;lk;split;[exact Lt5|split;[exact Lo5|split;[exact Lk5|split;[reflexivity|]]]].
split;[reflexivity|split;[exact C5|split;[exact(eq_trans D5(eq_trans D4 D1))|split;[exact(eq_trans B5(eq_trans B4 B1))|]]]].
intros a Low _;change(memory x5 a=memory s a);rewrite(W5 a(or_introl Low));rewrite Mx4;reflexivity. }
jst I6 L Hc x7 E7 0 SL SH LogFit.
jst I6 L Hc x8 E8 8 SL SH LogFit.
jst I6 L Hc x9 E9 16 SL SH LogFit.
jst I6 L Hc x10 E10 24 SL SH LogFit.
apply YeE in L;destruct L as[[E0 _]|[L|(xi&Ei&L)]];[ncall E0 Hc|apply YJp in L;[ncall L Hc|intros ? ? Hq;inversion Hq]|].
pose proof I6 as(Lt&_&_&_&G&Cx&Dx&Bx&Mo).
assert(N10:FLOOKUP(globals x10)(strlit "journal_n")=Some(ValWord n0))by(rewrite G;exact N5).
pose proof(YeVI x10 xi n0 N10 Ei)as ->.
apply YeE in L;destruct L as[[E0 _]|[L|(xr&_&L)]];[ncall E0 Hc| |apply YJp in L;[ncall L Hc|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
set(yy:=set_global(strlit "journal_n")(ValWord(n0+n2w 1)%w)x10).
assert(Gy:forall k,k<>strlit "journal_n" ->k<>strlit "heap_ptr" ->FLOOKUP(globals yy)k=FLOOKUP(globals s)k).
{ intros k N1 N2;unfold yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|].
rewrite G;exact(Go k N2). }
split;[|split;[exact Lt|split;[exact Mo|split;[exact Cx|change(memaddrs x10=ordinaryDomain);rewrite Dx;exact(proj2 M)]]]].
apply(YeVF s yy bs pl rows n bo arr tx log builder msg fence first hp stop Rs Hp).
- unfold Yn,yy,set_global,set_globals;cbn[globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|].
rewrite G,G5,Gx4,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,Yab;apply aligned_align.
- rewrite YGa;lia.
- exact Before.
- exact After.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- apply Gy;intro Q;vm_compute in Q;discriminate Q.
- exact Dx.
- exact Bx.
- exact Mo.
Qed.
End QCF.
Module QL7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qa0 Qbl QaT Qau QLw QaM QaX Qhf QbY Qe6 QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import QOb Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu Qxv QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QU QaK Qit QaE Qbb QbL QHU QjN Qkm QeL Qxv QCO Qaa Qo3.
Import alignment.
Import QCF Qg7 Qbl Qa0 QaC QaT Qas.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YeVN o row:List.In row(owner_rows o) ->record_offset row+8<=match o with block_fields=>80|transaction_fields=>72|warm_fields=>176 end.
Proof.
destruct o;cbn[owner_rows block_rows tx_rows message_access_rows app List.In];intros H;repeat destruct H as[<-|H];try contradiction;vm_compute;discriminate.
Qed.
  Theorem YeVO {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp o row:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In row(owner_rows o) ->Yyo s y hp log ->Yl y(owner_record o bs tx msg)(record_offset row)=Yl s(owner_record o bs tx msg)(record_offset row).
Proof.
intros Rs Hp Before After In Frame.
pose proof Rs as(hp0&old0&fresh0&warm0&Ptr0&_&Hi0&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Hp,Ptr0;rewrite Hp in Ptr0;injection Ptr0 as<-.
pose proof(YeVN o row In)as Off.
pose proof(w2n_lt hp)as Hw.
unfold Yl;apply Frame;destruct o;cbn[owner_record]in*;rewrite Yo by lia;unfold YP,YbO in*;lia.
Qed.
Definition YeVP(g:funname)(q:prog 64):bool:=match q with|panLang.Call _ h xs|DecCall _ _ h xs _=>negb(bool_decide(h=g)) ||match xs with Var Local k::_=>bool_decide(k=strlit "t") |_=>false end|_=>true end.
Lemma targ {F} t(x:state 64 F)p y g args:forallb(YeVP g)(subs t)=true ->lreach t x p y ->YN p g args ->exists rest,args=Var Local(strlit "t")::rest.
Proof.
intros A L H;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K.
destruct p;cbn[YN]in H;try contradiction;destruct H as[-> ->];cbn[YeVP]in K;rewrite bd_true in K by reflexivity;cbn in K; (destruct args as[|a0 rest];[discriminate K|];destruct a0;try discriminate K;lazymatch goal with vk:varkind|- _=>destruct vk;try discriminate K end;apply bool_decide_spec in K;subst;exists rest;reflexivity).
Qed.
Example journal_targs:forallb(YeVP(strlit "htab_set"))(subs(Yh guestFn_jset))=true/\ forallb(YeVP(strlit "htab_del"))(subs(Yh guestFn_jdel))=true.
Proof. vm_compute;split;reflexivity. Qed.
Section JournalRow.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(o:message_table_owner)(row:record_table)(tab hp lo buf:word 64).
Hypotheses(M:mapped s)(Rs:Yam s bs pl rows n bo arr tx log builder msg fence first)(Hp:Yn s hp) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx) (J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))(Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (T:Ya s(strlit "t")tab)(Row:List.In row(owner_rows o))(Slot:Yl s(owner_record o bs tx msg)(record_offset row)=Word tab) (Lo:w2n(builder_base builder)<=w2n lo)(Hi:w2n buf<=w2n(YqX builder tx)).
Lemma YeVQ(y:state 64 F)g args b ls rt:In g hfams ->Yam y bs pl rows n bo arr tx log builder msg fence first ->Ya y(strlit "t")tab ->Yyo s y hp log ->mapped y ->(exists rest,args=Var Local(strlit "t")::rest) ->QJ.entry_call y g args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros Ig Ry Ty Fy My(rest& ->)En.
pose proof(YeTr y g _ rest b ls rt Ig(proj1 My)En)as Tc.
assert(Rc:Yam(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Ry as(h&_&_&_&Py&Ay&Hy&_).
exact(YeVF y(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first h h Ry Py Py Ay(conj(N.le_refl _)Hy)Before After eq_refl eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,o,row,tab.
split;[exact Rc|split;[exact Row|split;[|split;[unfold Ya;rewrite Tc;exact Ty|split;[exact Lo|exact Hi]]]]].
change(Yl y(owner_record o bs tx msg)(record_offset row)=Word tab).
rewrite(YeVO s y bs pl rows n bo arr tx log builder msg fence first hp o row Rs Hp Before After Row Fy);exact Slot.
Qed.
Theorem YeVR(y:state 64 F)p args b ls rt:lreach(Yh guestFn_jset)s p y ->YN p(strlit "htab_set")args ->QJ.entry_call y(strlit "htab_set")args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros L Hc En.
destruct(YeVL s y bs pl rows n bo arr tx log builder msg fence first tab hp p args M Rs Hp Before After J Cap T L Hc)as(Ry&Ty&Fy&My).
exact(YeVQ y(strlit "htab_set")args b ls rt ltac:(cbn;tauto)Ry Ty Fy My(targ _ _ _ _ _ _(proj1 journal_targs)L Hc)En).
Qed.
Theorem YeVS(y:state 64 F)p args b ls rt:lreach(Yh guestFn_jdel)s p y ->YN p(strlit "htab_del")args ->QJ.entry_call y(strlit "htab_del")args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros L Hc En.
destruct(YeVM s y bs pl rows n bo arr tx log builder msg fence first tab hp p args M Rs Hp Before After J Cap T L Hc)as(Ry&Ty&Fy&My).
exact(YeVQ y(strlit "htab_del")args b ls rt ltac:(cbn;tauto)Ry Ty Fy My(targ _ _ _ _ _ _(proj2 journal_targs)L Hc)En).
Qed.
End JournalRow.
  Lemma YeVT {F}(u:state 64 F)g tx c rest b ls rt:code u=Yi ->g=strlit "jset" \/g=strlit "jdel" ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->QJ.entry_call u g(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w c)])::rest)b ls rt ->exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yl u tx c=Word tab.
Proof.
intros C Hg Ts(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Ts in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(tx+(n2w c+n2w 0))%w=(tx+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(tx+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yl;exact Mt].
unfold lookup_code in Lk;rewrite C in Lk.
destruct Hg as[-> | ->]; (lazymatch type of Lk with context[FLOOKUP Yi ?f]=>let D:=fresh in assert(D:exists ps,FLOOKUP Yi f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps&D);pose proof D as D';vm_compute in D';injection D' as<-;rewrite D in Lk end);destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _;apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr;repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YeVU {F}(y:state 64 F)ls bs pl rows n bo arr tx log builder msg fence first:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yam y bs pl rows n bo arr tx log builder msg fence first ->Yam(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Ry;pose proof Ry as(h&_&_&_&Py&Ay&Hy&_).
exact(YeVF y(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first h h Ry Py Py Ay(conj(N.le_refl _)Hy)Before After eq_refl eq_refl eq_refl eq_refl(fun a _ _=>eq_refl)).
Qed.
Lemma YeVV:FLOOKUP Yi(strlit "jset")=Some(params(strlit "jset"),(Yh guestFn_jset,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeVW:FLOOKUP Yi(strlit "jdel")=Some(params(strlit "jdel"),(Yh guestFn_jdel,One)).
Proof. vm_compute;reflexivity. Qed.
Section OwnerCall.
Context {F:Type}(u:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64)(row:record_table)(hp lo buf:word 64).
Hypotheses(M:mapped u)(Ru:Yam u bs pl rows n bo arr tx log builder msg fence first)(Hp:Yn u hp) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx) (J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))(Cap:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO))) (Ts:FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx))(Row:List.In row tx_rows) (Lo:w2n(builder_base builder)<=w2n lo)(Hi:w2n buf<=w2n(YqX builder tx)).
  End OwnerCall.
End QL7.
Module QEr.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qec Qa9 Qab QaK Qaiq QN Qay Qby.
Open Scope N_scope.
Theorem YHD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:code s=Yi ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->Yam s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Code Key[Lo Hi]Tables Run.
destruct(YjT s t(YD bs)ret Code Key ltac:(pose proof(w2n_lt tx);lia)Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YdZw s t bs pl rows n bo arr tx log builder msg fence first Tables Lo Hi Names Domain Byte Words).
Qed.
End QEr.
Module Qv8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI Qcs.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaq Qa9.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qut Qbb Qax SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF Qby QEU QdB QDH Qa0 QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW QgY.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu Qxv QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QU QaK Qit QaE Qad Qax Qbb Qec QbL Qbc QHU QjN Qkm QeL Qxv QCO Qaa Qo3.
Import alignment.
Import QCF QL7 Qg7 Qa0 QaT Qas QEr Qby Qa9 QeG QaP Qbc.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YeVX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yam s bs pl rows n bo arr tx log builder msg fence first ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Rs Mm Gm Dm Bm;pose proof Rs as(h&_&_&_&Py&Ay&Hy&_).
refine(YeVF s t bs pl rows n bo arr tx log builder msg fence first h h Rs Py _ Ay(conj(N.le_refl _)Hy)Before After ltac:(rewrite Gm;reflexivity)ltac:(rewrite Gm;reflexivity)Dm Bm(fun a _ _=>ltac:(rewrite Mm;reflexivity))).
unfold Yn in*;rewrite Gm;exact Py.
Qed.
  Definition YeVY {F}(u:state 64 F)(args:list(exp 64))bs pl rows n bo arr tx log builder msg fence first:=mapped u/\Yam u bs pl rows n bo arr tx log builder msg fence first/\(exists hp,Yn u hp) /\ FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) /\ exists row rest,List.In row tx_rows/\args=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w(record_offset row))])::rest.
Lemma tx64:List.In(Build_record_table 64 52 56 8)tx_rows. Proof. cbn;tauto. Qed.
  Lemma YeVZ:FLOOKUP Yi(strlit "sk_make")=Some(params(strlit "sk_make"),(Yh guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma misses4(a dst:word 64)(w1 w2 w3 w4:word_lab 64):w2n a+8<=w2n dst ->w2n dst+32<=dimword 64 ->misses_words a dst[w1;w2;w3;w4].
Proof.
intros Lo Fit;change(dimword 64)with 18446744073709551616 in Fit.
assert(B:byte.bytes_in_word=(n2w 8:word 64))by reflexivity.
cbn[misses_words];rewrite !B.
assert(S:forall k,k<=24 ->w2n(dst+n2w k)%w=w2n dst+k)by(intros k K;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(E8:(dst+n2w 8+n2w 8)%w=(dst+n2w 16)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(E16:(dst+n2w 16+n2w 8)%w=(dst+n2w 24)%w)by(rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
rewrite E8,E16.
repeat split;try exact I;intro Q;subst a;try rewrite S in Lo by lia;lia.
Qed.
Lemma shape4(v:panSem.v 64):shape_of v=Comb[One;One;One;One] ->exists w1 w2 w3 w4,v=panSem.RStruct[Val w1;Val w2;Val w3;Val w4].
Proof.
destruct v as[w|vs|nm fs];cbn;intro H;[discriminate H| |discriminate H].
injection H as H;destruct vs as[|v1[|v2[|v3[|v4[|v5 r]]]]];try discriminate H;cbn in H;injection H as H1 H2 H3 H4.
destruct v1;try discriminate H1;destruct v2;try discriminate H2;destruct v3;try discriminate H3;destruct v4;try discriminate H4.
do 4 eexists;reflexivity.
Qed.
Ltac jcontra Hc Hg:=cbn[YN]in Hc;first[contradiction Hc|(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)].
Theorem YeVa {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->YeVY u args bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Re Before After J Cap Sk Order So L Hc Hg.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
cbn[Yh guestFn_set_transient_storage body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVZ)as ->.
pose proof(YeVU e ls1 _ _ _ _ _ _ _ _ _ _ _ _ Before After Re)as Rc1.
pose proof(YHD(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc1 Run1)as Rz1.
destruct(YjT(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run1)as(Gz1&_).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(C1:code x1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
assert(R1:Yam x1 bs pl rows n bo arr tx log builder msg fence first)by exact(YeVX z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Before After Rz1 eq_refl eq_refl eq_refl eq_refl).
assert(G1:globals x1=globals e)by exact Gz1.
apply Ygc in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof En2 as(vs2&_&Lk2&_);unfold lookup_code in Lk2;rewrite C1 in Lk2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 Lk2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as Mem2 Gl2.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2&_&B2&_).
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in L.
assert(C2:code x2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)C1).
assert(R2:Yam x2 bs pl rows n bo arr tx log builder msg fence first)by exact(YeVX x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Before After R1 Mem2 Gl2 D2 B2).
assert(G2:globals x2=globals e)by exact(eq_trans Gl2 G1).
assert(Dx2:memaddrs x2=memaddrs e)by exact(eq_trans D2(eq_trans D1 eq_refl)).
assert(M2:mapped x2)by(split;[exact C2|rewrite Dx2;exact(proj2 M)]).
pose proof R2 as(h2&_&_&_&Py2&Ay2&Hy2&_&_&_&_&_&_&Ts2&_).
assert(Own2:forall rest,YeVY x2(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)])::rest)bs pl rows n bo arr tx log builder msg fence first).
{ intros rest;refine(conj M2(conj R2(conj(ex_intro _ h2 Py2)(conj _(conj _(conj Ts2 _))))));[rewrite G2;exact J|rewrite G2;exact Cap|].
exists(Build_record_table 64 52 56 8),rest;split;[exact tx64|reflexivity]. }
apply YeE in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[rewrite E0 in Hc;jcontra Hc Hg| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w&_&L)];[rewrite E0 in Hc;jcontra Hc Hg|].
destruct(negb(bool_decide(w=n2w 0))).
- apply YeE in L;destruct L as[[E0 _]|[L|(x9&_&L)]];[rewrite E0 in Hc;jcontra Hc Hg| |].
+destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YN]in Hc;destruct Hc as[_<-];apply Own2.
+apply YJp in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq].
- apply YJp in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]. }
assert(X3:x3=x2)by exact(YeUf x2 x3 _(Seq(panLang.Call(Some(None,None))(strlit "jdel") [panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]);Var Local(strlit "k")])(panLang.Return(Const(n2w 0))))eq_refl E3).
subst x3.
apply Ygc in L;destruct L as[[E0 _]|(b4&ls4&rt4&v4&z4&En4&Run4&_&_&L)];[rewrite E0 in Hc;jcontra Hc Hg|].
pose proof En4 as(vs4&A4&Lk4&_).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
unfold lookup_code in Lk4;rewrite C2,Yez in Lk4.
destruct(_&&_)%bool in Lk4;[injection Lk4 as<- <- <-|discriminate Lk4].
set(c4:=set_locals(FEMPTY|++list.ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 32)]))(dec_clock x2))in Run4.
assert(Hn:Ya c4(strlit "n")(n2w 32))by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX c4 z4(n2w 32)v4 C2 Hn Run4)as(p0&Pp&Room4&Lim4& -> &Mem4&G4).
change(FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;unfold Yn in Py2;rewrite Py2 in Pp;injection Pp as<-.
set(stop:=Yab h2(n2w 32))in*.
specialize(Room4 Hy2).
set(x4:=set_var(strlit "v")(ValWord h2)(set_locals(locals x2)z4))in L.
assert(C4:code x4=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run4)C2).
destruct(evaluate_invariants _ _ _ _ Run4)as(D4&_&B4&_).
apply YeE in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[rewrite E0 in Hc;jcontra Hc Hg|apply YJp in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]|].
destruct(YeTF _ _ _ _ E5)as(L5&G5&C5&Mx5).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(Lv4:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
assert(Lw4:FLOOKUP(locals x4)(strlit "v")=Some(ValWord h2))by(unfold x4;lk;reflexivity).
rewrite w2n_n2w,N.mod_small in Room4 by(change(dimword 64)with 18446744073709551616;lia).
rewrite YGa in Lim4,Hy2.
assert(Fr5:Yyo x2 x5 h2 log).
{ intros a Low _;rewrite Mx5;[change(memory z4 a=memory x2 a);rewrite Mem4;reflexivity|].
intros dst v D V;cbn[eval]in D,V;rewrite Lw4 in D;rewrite Lv4 in V;injection D as<-;injection V as<-;cbn[flatten List.map List.concat app].
apply misses4;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Gx5:globals x5=globals x2|+(strlit "heap_ptr",ValWord stop))by(rewrite G5;change(globals z4=globals x2|+(strlit "heap_ptr",ValWord stop));rewrite G4;reflexivity).
assert(R5:Yam x5 bs pl rows n bo arr tx log builder msg fence first).
{ refine(YeVF x2 x5 bs pl rows n bo arr tx log builder msg fence first h2 stop R2 Py2 _ _ _ Before After _ _(eq_trans D5 D4)(eq_trans B5 B4)Fr5).
- unfold Yn;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- unfold stop,Yab;apply aligned_align.
- rewrite YGa;lia.
- rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|reflexivity].
- rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _)as[Q|_];[vm_compute in Q;discriminate Q|reflexivity]. }
apply YeE in L;destruct L as[[E0 _]|[L|(x6&_&L)]];[rewrite E0 in Hc;jcontra Hc Hg| |apply YJp in L;[rewrite L in Hc;jcontra Hc Hg|intros ? ? Hq;inversion Hq]].
destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YN]in Hc;destruct Hc as[_<-].
assert(Go:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals e)k).
{ intros k Nk;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite G2;reflexivity]. }
refine(conj _(conj R5(conj(ex_intro _ stop _)(conj _(conj _(conj _ _)))))).
- split;[rewrite C5;exact C4|exact(eq_trans D5(eq_trans D4(eq_trans Dx2(proj2 M))))].
- unfold Yn;rewrite Gx5,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence].
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact J.
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);exact Cap.
- rewrite Go by(intro Q;vm_compute in Q;discriminate Q);rewrite<-G2;exact Ts2.
- exists(Build_record_table 64 52 56 8),[Var Local(strlit "k");Var Local(strlit "v")];split;[exact tx64|reflexivity].
Qed.
  Definition rf {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(lo0 hi0:N):=exists hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ forall a,YiJ bs tx msg((old++fresh)++warm)a ->lo0<=w2n a/\w2n a+8<=hi0.
Lemma YeVb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first lo0 hi0 stop:rf s bs pl rows n bo arr tx log builder msg fence first lo0 hi0 ->Yn t stop ->aligned 3 stop -> (forall hp,Yn s hp ->w2n hp<=w2n stop) ->w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,lo0<=w2n a ->w2n a+8<=hi0 ->memory t a=memory s a) ->rf t bs pl rows n bo arr tx log builder msg fence first lo0 hi0.
Proof.
intros(hp&old&fresh&warm&Lay&Cells)Stop Al Mono Lim BG TG D B Keep.
exists stop,old,fresh,warm;split;[|exact Cells].
apply(YrW s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Stop Al);try assumption.
- split;[exact(Mono hp(proj1 Lay))|exact Lim].
- intros a C;destruct(Cells a C)as(L&H);exact(Keep a L H).
Qed.
Lemma Ydf {F}(s:state 64 F)hp hp':Yn s hp ->Yn s hp' ->hp'=hp.
Proof. unfold Yn;intros A B;rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma alloc_step {F}(x:state 64 F)k c bs pl rows n bo arr tx log builder msg fence first lo0 hi0 hp b ls rt v z:code x=Yi ->rf x bs pl rows n bo arr tx log builder msg fence first lo0 hi0 ->Yn x hp ->QJ.entry_call x(strlit "alloc")[Const(n2w c)]b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->c<=32 ->let stop:=Yab hp(n2w c)in v=ValWord hp/\w2n hp+c<=w2n stop/\w2n stop<=w2n Yy/\ rf(set_var k v(set_locals(locals x)z))bs pl rows n bo arr tx log builder msg fence first lo0 hi0/\ Yn(set_var k v(set_locals(locals x)z))stop/\ (forall j,j<>strlit "heap_ptr" ->FLOOKUP(globals(set_var k v(set_locals(locals x)z)))j=FLOOKUP(globals x)j) /\ code(set_var k v(set_locals(locals x)z))=Yi/\memaddrs(set_var k v(set_locals(locals x)z))=memaddrs x.
Proof.
intros C Rx Hp(vs&A&Lk&_)Run Cs;cbv zeta.
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in Lk;rewrite C,Yez in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(c4:=set_locals(FEMPTY|++list.ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w c)]))(dec_clock x))in Run.
assert(Hn:Ya c4(strlit "n")(n2w c))by(unfold Ya,c4;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX c4 z(n2w c)v C Hn Run)as(p0&Pp&Room&Lim& -> &Mem&G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p0))in Pp;pose proof(Ydf x hp p0 Hp Pp)as ->.
pose proof Rx as(h0&o0&f0&w0&Lay&_);pose proof(Ydf x hp h0 Hp(proj1 Lay))as Eh.
assert(Hh:w2n hp<=w2n Yy)by(rewrite<-Eh;exact(proj1(proj2(proj2 Lay)))).
specialize(Room Hh);rewrite w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gz:globals z=globals x|+(strlit "heap_ptr",ValWord(Yab hp(n2w c))))by exact G.
assert(Hz:Yn(set_var k(ValWord hp)(set_locals(locals x)z))(Yab hp(n2w c))).
{ unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w c))));rewrite Gz,FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]. }
assert(Go:forall j,j<>strlit "heap_ptr" ->FLOOKUP(globals(set_var k(ValWord hp)(set_locals(locals x)z)))j=FLOOKUP(globals x)j).
{ intros j Nj;change(FLOOKUP(globals z)j=FLOOKUP(globals x)j);rewrite Gz,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]. }
split;[reflexivity|split;[exact Room|split;[exact Lim|split;[|split;[exact Hz|split;[exact Go|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|exact D]]]]]]].
apply(YeVb x _ bs pl rows n bo arr tx log builder msg fence first lo0 hi0 _ Rx Hz);[unfold Yab;apply aligned_align| |exact Lim| | |exact D|exact B|].
- intros hp' H';pose proof(Ydf x hp hp' Hp H')as ->;lia.
- apply Go;intro Q;vm_compute in Q;discriminate Q.
- apply Go;intro Q;vm_compute in Q;discriminate Q.
- intros a _ _;change(memory z a=memory x a);rewrite Mem;reflexivity.
Qed.
End Qv8.
Module QDD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qam Qe7 Qaq Qa9.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QjF QuY Qj4 QeL Qq1 QrD QwC Qo7 Qa1 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QaA QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF Qby QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW QgY.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV Qyg QM4 QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc Qyg QIJ QOu QyK QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QU QaK Qit QaE Qbb QbL Qbc QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QCF QL7 Qg7 QaT Qas Qby Qa9 QeG QaP Qv8 Qe7 QjF Qq1 Qo7 QaA Qam Qow Qao Qbb Qbc.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition rfq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(Q:word 64->Prop):=exists hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ forall a,YiJ bs tx msg((old++fresh)++warm)a ->Q a.
Lemma rfq_R {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first Q:rfq s bs pl rows n bo arr tx log builder msg fence first Q ->Yam s bs pl rows n bo arr tx log builder msg fence first.
Proof. intros(hp&old&fresh&warm&Lay&_);exists hp,old,fresh,warm;exact Lay. Qed.
Lemma YeVc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first Q:rfq s bs pl rows n bo arr tx log builder msg fence first Q ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Q a ->memory t a=memory s a) ->rfq t bs pl rows n bo arr tx log builder msg fence first Q.
Proof.
intros(hp&old&fresh&warm&Lay&Cells)G D B Keep.
exists hp,old,fresh,warm;split;[|exact Cells].
pose proof Lay as(Hp&Al&Hi&_).
apply(YrW s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay);try assumption.
- unfold Yn in*;rewrite G;exact Hp.
- split;[lia|exact Hi].
- rewrite G;reflexivity.
- rewrite G;reflexivity.
- intros a C;exact(Keep a(Cells a C)).
Qed.
  Lemma reader_call {F}(s t:state 64 F)f args:code s=Yi ->arithmetic_reader 8 f=true ->evaluate(panLang.Call(Some(None,None))f args,s)=(None,t) ->memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\code t=code s/\locals t=locals s.
Proof.
intros C Hf E;destruct(YbM f args s t None E Logic.I)as(vs&p&ls&rt&v&u&A&Lk&Run&_& ->).
rewrite C in Lk;pose proof(Yb3 8 f Hf vs p ls rt Lk(set_locals ls(dec_clock s))u _ C Run)as Data.
injection Data as Mu Gu;destruct(evaluate_invariants _ _ _ _ Run)as(Du&_&Bu&_).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption.
exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma charge_lookup:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeVd {F}(s t:state 64 F)c ev:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[Const c],s)=(None,t) ->globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\code t=code s/\locals t=locals s/\ forall a,a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory t a=memory s a.
Proof.
intros C Ev E;destruct(YbM _ _ s t None E Logic.I)as(vs&p&ls&rt&v&u&A&Lk&Run&_& ->).
unfold lookup_code in Lk;rewrite C,charge_lookup in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YI6 st u ev v Ev Run)as(Gu&Mu)end;destruct(evaluate_invariants _ _ _ _ Run)as(Du&_&Bu&_).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption.
exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma YeVe:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Lemma YeVf {F}(s:state 64 F)b ls rt v z ev:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call s(strlit "stack_pop")[]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\code z=code s/\forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a.
Proof.
intros C Ev En Run.
pose proof(QgY.lookup_body s _ _ _ _ _ _ _ _ C En YeVe)as ->.
pose proof Run as Run';cbn[Yh guestFn_stack_pop body]in Run'.
destruct(returned_decl _ _ _ _ _ _ _ Run')as(sv&_&Read&_&_).
destruct(ld1 _ _ sv Read)as(ad&_& ->).
destruct(YFQ(set_locals ls(dec_clock s))z ev(match memory s ad with Word w=>w end)v Ev ltac:(change(eval(set_locals ls(dec_clock s))(Ybb(strlit "ev")16)=Some(Val(memory s ad)))in Read;rewrite Read;destruct(memory s ad);reflexivity)Run)as(Gz&_&Mz).
destruct(evaluate_invariants _ _ _ _ Run)as(Dz&_&Bz&_).
repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Lemma YeVg:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeVh {F}(s t:state 64 F)ka kk kb:code s=Yi ->FLOOKUP(locals s)kk=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->evaluate(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local ka;Var Local kk],s)=(None,t) ->globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\code t=code s/\locals t=locals s/\ forall a,w2n a+8<=w2n kb \/w2n kb+32<=w2n a ->memory t a=memory s a.
Proof.
intros C Kk Fit E;destruct(YbM _ _ s t None E Logic.I)as(vs&p&ls&rt&v&u&A&Lk&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Kk in A.
destruct(FLOOKUP(locals s)ka)as[va|];cbn in A;[|discriminate A];injection A as<-.
unfold lookup_code in Lk;rewrite C,YeVg in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
lazymatch type of Run with evaluate(_,?st)=_=>assert(P:Ya st YQP kb)by(unfold Ya,YQP;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);destruct(YdNg st u kb v C P Fit Run)as(Gu&Mu)end.
destruct(evaluate_invariants _ _ _ _ Run)as(Du&_&Bu&_).
cbn[set_locals memory globals memaddrs be code locals];repeat split;try assumption;try exact(evaluate_code_invariant _ _ _ _ Run).
Qed.
Definition YCL(ev kb:word 64)(a:word 64):Prop:=w2n a+8<=scratchStart/\(w2n a+8<=w2n kb \/w2n kb+32<=w2n a).
  Theorem YeVi {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCL ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->rfq(set_locals ls(dec_clock y))bs pl rows n bo arr tx log builder msg fence first(YCL ev kb) /\ mapped(set_locals ls(dec_clock y)) /\globals(set_locals ls(dec_clock y))=globals h.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En.
pose proof(proj1 M)as C;pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YCL ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yo in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply YeE in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(R1:rfq x1 bs pl rows n bo arr tx log builder msg fence first(YCL ev kb))by(apply(YeVc h x1 _ _ _ _ _ _ _ _ _ _ _ _ _ Rh G1 D1 B1);intros a _;rewrite M1;reflexivity).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Ygc in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeVf x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(R2:rfq x2 bs pl rows n bo arr tx log builder msg fence first(YCL ev kb))by(apply(YeVc x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ _ R1 G2 D2 B2);intros a Sa;exact(M2 a(Off 16 a ltac:(lia)Sa))).
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Ygc in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeVf x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(R3:rfq x3 bs pl rows n bo arr tx log builder msg fence first(YCL ev kb))by(apply(YeVc x2 x3 _ _ _ _ _ _ _ _ _ _ _ _ _ R2 G3 D3 B3);intros a Sa;exact(M3 a(Off 16 a ltac:(lia)Sa))).
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply YeE in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeVd x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(R4:rfq x4 bs pl rows n bo arr tx log builder msg fence first(YCL ev kb))by(apply(YeVc x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ _ R3 G4 D4 B4);intros a Sa;exact(M4 a(Off 64 a ltac:(lia)Sa)(Off 184 a ltac:(lia)Sa))).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply YmG in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeVh x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(R6:rfq x6 bs pl rows n bo arr tx log builder msg fence first(YCL ev kb))by(apply(YeVc x5 x6 _ _ _ _ _ _ _ _ _ _ _ _ _(YeVc x4 x5 _ _ _ _ _ _ _ _ _ _ _ _ _ R4 eq_refl eq_refl eq_refl(fun a _=>eq_refl))G6 D6 B6);intros a(_&Sa);exact(M6 a Sa)).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply YmG in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply YeE in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
split;[|split].
- exact(YeVc x7(set_locals ls(dec_clock x7))_ _ _ _ _ _ _ _ _ _ _ _ _(YeVc x6 x7 _ _ _ _ _ _ _ _ _ _ _ _ _ R6 eq_refl eq_refl eq_refl(fun a _=>eq_refl))eq_refl eq_refl eq_refl(fun a _=>eq_refl)).
- split;[exact Cx6|exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2(eq_trans D1(proj2 M))))))].
- exact Gx6.
Qed.
Lemma YeVj:FLOOKUP Yi(strlit "set_transient_storage")=Some(params(strlit "set_transient_storage"),(Yh guestFn_set_transient_storage,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem YeVk {F}(h y u:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt q g a:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCL ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->lreach b(set_locals ls(dec_clock y))q u ->YN q g a ->g=strlit "jset" \/g=strlit "jdel" ->YeVY u a bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Hc En L' Hc' Hg.
destruct(YeVi h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Hc En)as(Rq&Mc&Gc).
assert(Cy:code y=Yi)by exact(proj1 Mc).
pose proof(QgY.lookup_body y _ _ _ _ _ _ _ _ Cy En YeVj)as ->.
pose proof(Qyg.entry_sok y _ args _ ls rt Cy En)as So.
exact(YeVa _ u q g a bs pl rows n bo arr tx log builder msg fence first Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So L' Hc' Hg).
Qed.
  Definition YeVl {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(kb:word 64):=exists hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n kb \/w2n kb+32<=w2n a.
Lemma YRO {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb:YeVl s bs pl rows n bo arr tx log builder msg fence first kb ->rfq s bs pl rows n bo arr tx log builder msg fence first(YCL ev kb).
Proof.
intros(hp&old&fresh&warm&Lay&Apart);exists hp,old,fresh,warm;split;[exact Lay|].
intros a Cell;split;[|exact(Apart a Cell)].
pose proof(Yt4 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a Cell)as Below.
pose proof Lay as(_&_&Hi&_);change scratchStart with 2952790016;rewrite YGa in Hi;lia.
Qed.
End QDD.
Module FirstDirectRows.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QIA Qpa QkC Qav Qfj Qcv QaS QLI Qbv Qcs.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP QrB Qao.
Import Qaa QZ QaG QlI Qex QaH QaF FrameIterationWork QJ Qab QmZ QaC.
Import Qdl Qbs QQ Qag ProtectedGlobal Qae Qad QY Qds Qn4 Qf6 QbK.
Import Qhy Qap Qaz Qam Qe7 QlM QaU QmL QmY QdM Qjh Qff QfX Qak QbD Qaq Qbj Qa9 Qac Qh0 Qft Qaf.
Import QeU Qmr Qbn Qaj Qmn Qnb Qej Qk1 Qbc Qmi Quw PlacedSites.
Import Qxh Qvg QvZ QgP Qty QcQ Qa6 Qc2 Qbm Qxd RunInvCont QvX.
Import QfO QqB SiteEm Qv7 Qwa Qwd Qxl QiH Qi7.
Import QvK Qws QpC Qvq Qwl Qv0 QiP Ql7 QmR Qo6 Qd2 Qwm.
Import Qr0 HandlerFam3 Qwb CoreSites2 QvR Qwh Qp8 Qus QrI Qow CoreSites3.
Import Qut Qhm Qbb QgS Qwp Qar Qax Qbw Qv3 QcV QbH SiteTracker.
Import Qwj QrP Qq6 QvJ QjF QuY Qj4 Qvp QeL Qq1 QrD Qku QwC Qv1 Qgc QeZ QaY Qwu Qo7 Qa1 QaD Qey QvG QnA QCg QCm Qrw QId QEI QbV QIa Qea Qc7 QbI QG Qdr Qch Qfe QLn QGE QKY QLc QAw QdV QLh QLH QC4 QBI QDl Qhx Qdp QEy QfI QgF Qcb Qkn QG1 QF8 QGn QGD QCp Qye Qbe Qw7 Qyn QfV Qan QaW Qah QaJ QcC Qa7 QyI Qbp QvV Qxq QbJ Qcr QdT QjA Qeg Qur Qd8 QvN Qgg QDk QnS QcY QGq Qe8 QHy Qai QuP Qlo Qgv QdR QgN QHe Qoz QbF QGH Qf9 QfL QbP QhQ QaK Qht QBg QAu QGw Qdo Qnm QK1 QIy QK9 Qvn QaA QwS QCX QGl Qjb QHb QHp QKL QbL Qet QdF QfD QcG Qwv QsC QaO Qc5 Qs0 QlV Qhh Qca Qm8 Qd5 Qck QDT Qzs QCl Qw4 QCr QGW Qp4 Qvw Qv2 QDy QHX QGX QIj QgM QHa Qcl QyH.
Import QD8 QCC QHY QJJ Qj0 QKa LowCells QKl QKm QJK QJQ Qjv.
Import Qbu QJe QKE QIZ QjV QDW QKU Qaw Qdy Qfd QLy QLp QKC QKy QqK Qpk QBC QLG QLF Qc4 Qfw QbG Qcq QcP Qas Qay Qf7 Qbk Qfn QkX QaV QhJ QKF QIk QcX Qxu QeN Qiy Qcg Qbg Qby Qu6 Qun QDZ QEU QwH QtL QGR QIp Qe3 Qwt Qwq Qeu Qel QdB QjQ Qf5 QDH QeF QGh Qj9 QxO QFq Qqu QbC Qat Qkv Qa0 Qbl QaT Qbh QFK Qy9 QFw Qau QaL Qcw QLw QhL Qgh Qir Qii QaM Qcz Qhg Qbx Qdm Qgy Qg4 QaX Qa5 QcT Qfc Qce QeK Qee Qfq Qc8 QeS Qdn Qdh QcH QgD Qfi Qgs Qg5 Qef Qhe Qde QeV Qiw QhB Qip Qib Qhq QiE Qhf QiG Qie QiJ QiB Qij QiK QiA QhO QhW Qfm QgX QiO QiQ QiC QiL QiY QiT QiU Qho Qgr QiZ QiR QcS Qim Qeq Qi1 QiM Qiq Qh9 Qia Qbo Qcx QeE Qi4 QbY QiI QhF Qjk Qb8 Qjd QeB Qid Qjg Qix Qjj Qjn Qi9 Qfz Qgd QcJ Qi3 QdW QdG QeW Qgt QfU Qe6 Qhi QaE QbO QdQ Qd4 Qa8 Qg9 Qjt Qhk QhD Qdi Ql1 Qg0 Qcj Qeb Qhp QhG QlU QhX Qno Qd1 Qxm QbB QLx QqP QKW Qy0 QgY.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QL0 QMe QLV QMV QNw QMk QM3 QFN QM5 QNx QM6 QNK QnX QNV Qyg QM4 QNv QNE Qm4 QMP QMO QNu Qju QjN Qhz Qbr Qk6 Qci QLU Qew Qqk Qkb Qda Qfx QaB QnL QgB QlK Qph Qkd QpI QiN Qp3 QnQ QmP QmT Qdd Qbt Qi6 QeA QhS Qpm Qmc QqV Qpw QaN QgE QcW QpF QaI Qs7 Qs3 QaZ Qdx Qdb Qqg Qnn Qjf Qgb Qr6 QrV Qqj Qtn Qtq Quo Qts QtA Qtx Qlv Qt4 Qsh QnU Qf8 Qtt QrW Qlg Qo4 Qq9 Qtd QrC Qn8 Qrv Qve Qr9 Qvb QvA QvB QvI Qup QqZ QlY QlJ Qps Qm1 Qm6 Qtw QBV Qtb QkU QzD QA2 QfT Qa4 QBy QAE QBW QCD QCY QL4 QMa QBF QMi Qk9 QMd QMF QNF Qkm Qj2 QNb QNT Qkt Qcd QdI Qc9 QhC Qf0 Qdc QcU Qn0 Qa3 Qgq QhT QpZ Qrx QrM QkB Qdz Qn5 QlZ Qge QtY QsD QCU QsR QsJ QtR QjY Qyf QwG QyL QeX QfA QxA Qul QOh QOa QNo QCB QCq QNL QNU QrX QMG QMf Qt1 QNM Qvk QlG Qd9 QBU QsG Qr5 QOi QtE.
Import Parameters SourceSemantics.
Import option.
Import QNc QxX QMC Qcf QLP QLC QK5 QKg QDF QLl QwZ QrL Qba QI9 QE1 QEx QLB QcZ QBL QNa Qe9 Qqb QBf QkR QFt QJ8 QMN QNk Qxt QAa QAL QHW QMb Qfc Qeq Qvk Qa7 QlG QtE QOj Qks Qh5 QmM Qhl Qnk Qof Qog QkM QgQ Qdj QdN Qes Qj7 Qhu Qj8 QiV QgJ Qoc Qjq QnD Qoh Qfu Qh7 Ql0 Qnx Qoi Qoj QnE Qgl Qhr Qd6 QeM Qpc Qe2 Qmw Qh3 Qlj QnP Qo2 Qna Qli Qm0 QkS QjC Qqz QsK Qp0 Qor Qzl QnT Qyr QmQ QuS Qfl QEb QxW QGC QGP QGQ QGV QGp QGt QOr Qwc QAM QcS QA8 QAv QzP QxR QJx QOw.
Import QOb QtC Qq4 Que Qo3 QNW LinRel QHc QD6 QGS QIf LinDom.
Import QHE QJ1 QNN QOK QEw QAT QLR QrX.
Import ZArith.
Import QAy Qf2 Qym QIB QIC QEW QJy QKG QLd QqD Qys QFT.
Import QdK QuE QyT QDK QMW QL6 RmdEffect ShaEffect.
Import QOL.
Import QOx QM1 QtE Qwc QAM QcS Qyg QFo QIM QIu Qsq QMS QN1 QtW QE3 Qx8 QI0 Qvj QvC QID QI1 QNy QLD QNm QIJ QN2 QNl QN3 QJs QOu QMh QyK QK3 QOt QCy QN9 QNC QOM Qxv QCJ QOD QON QNf QOV QHP QO0 QzA QOO.
Import QxX Qko Qrw Qku QcV SiteTracker Qey Qj0.
Import QdN Qs1 Qwo QpB QqH Qes Qae QaL QoE Qek Qe2 QeM QZ Qeg Qur Qa2 Qav QbA Qd2.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QU QaK Qw8 Qit QDB QaE Qad Qax QeZ Qbb QaY Qlp Qec QbL Qbc Qaj QHU QkY QjN Qkm QeL Qxv Qey QcV QCO Qaa Qo3.
Import alignment.
Import QaC QeG Qcr Qr5 Qgc QaP QeZ Qan QDD Qv8 Qe7 QjF Qq1 Qo7 QaA Qam Qow Qao Qhm Qbb Qbc QL7 QCF QHQ QOW Qg7 Qbl Qa0 QaT Qas QEr Qby Qa9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma rt_rfq {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->rfq s bs pl rows n bo arr tx log builder msg fence first(fun _=>True).
Proof. intros(hp&old&fresh&warm&Lay);exists hp,old,fresh,warm;split;[exact Lay|intros;exact I]. Qed.
Lemma Yha {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros R M G D B;exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeVc s t _ _ _ _ _ _ _ _ _ _ _ _ _(rt_rfq _ _ _ _ _ _ _ _ _ _ _ _ _ R)G D B(fun a _=>ltac:(rewrite M;reflexivity)))). Qed.
  Lemma YeVm {F}(u:state 64 F)g key base c rest b ls rt:code u=Yi ->g=strlit "htab_set" \/g=strlit "htab_del" ->FLOOKUP(globals u)key=Some(ValWord base) ->QJ.entry_call u g(panLang.Load One(Op asm.Add[Var Global key;Const(n2w c)])::rest)b ls rt ->exists tab,Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Yl u base c=Word tab.
Proof.
intros C Hg Kb(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global key;Const(n2w c)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Kb in A;cbn in A;injection A as<-.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in Args;[|discriminate Args];injection Args as<-.
assert(Ad:(base+(n2w c+n2w 0))%w=(base+n2w c)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(base+n2w c)%w)as[tw]eqn:Mt.
exists tw;split;[|unfold Yl;exact Mt].
unfold lookup_code in Lk;rewrite C in Lk.
destruct Hg as[-> | ->]; (lazymatch type of Lk with context[FLOOKUP Yi ?f]=>let D:=fresh in assert(D:exists ps,FLOOKUP Yi f=Some ps)by(eexists;vm_compute;reflexivity);destruct D as(ps&D);pose proof D as D';vm_compute in D';injection D' as<-;rewrite D in Lk end);destruct(_&&_)%bool eqn:Lc in Lk;try discriminate Lk;injection Lk as _<- _;apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr;repeat match goal with Hr:LIST_REL _(_::_)_|- _=>inversion Hr;subst;clear Hr end;try match goal with Hr:LIST_REL _[]_|- _=>inversion Hr;subst;clear Hr end;unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
  Theorem YeVn {F}(u:state 64 F)g o row rest b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):mapped u ->Yam u bs pl rows n bo arr tx log builder msg fence first ->w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(YqX builder tx) ->g=strlit "htab_set" \/g=strlit "htab_del" ->List.In row(owner_rows o) ->o<>warm_fields ->QJ.entry_call u g(panLang.Load One(Op asm.Add[Var Global(match o with block_fields=>strlit "bs" |_=>strlit "ts" end);Const(n2w(record_offset row))])::rest)b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock u))lo buf.
Proof.
intros M Ru Lo Hi Hg Row Nw En.
pose proof Ru as(h&_&_&_&Py&_&_&_&_&_&_&_&Bsg&Tsg&_).
assert(Kb:FLOOKUP(globals u)(match o with block_fields=>strlit "bs" |_=>strlit "ts" end)=Some(ValWord(owner_record o bs tx msg)))by(destruct o;[exact Bsg|exact Tsg|contradiction]).
destruct(YeVm u g _ _ _ rest b ls rt(proj1 M)Hg Kb En)as(tab&T&Slot).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,o,row,tab.
split;[exact(Yha u(set_locals ls(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)|split;[exact Row|split;[exact Slot|split;[exact T|split;[exact Lo|exact Hi]]]]].
Qed.
Lemma YeVo {F} rest0(e y:state 64 F)g0 args0 p g args:lreach(Seq(panLang.Call(Some(None,None))g0 args0)rest0)e p y ->YN p g args ->forallb(fun q=>negb(YZT g q))(subs rest0)=true ->y=e/\g0=g/\args0=args.
Proof.
intros L Hc Nc;apply YeE in L;destruct L as[[E0 _]|[L|(m&_&L)]].
- rewrite E0 in Hc;cbn[YN]in Hc;contradiction.
- destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YN]in Hc;destruct Hc as[-> ->];auto.
- exfalso;exact(YkU _ _ _ _ _ _ Nc L Hc).
Qed.
Definition YeVp:=[guestFn_get_account_optional;guestFn_get_pre_state_account_optional;guestFn_mark_account_created;guestFn_record_pre_state_read].
Lemma tx8:List.In(Build_record_table 8 20 24 32)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma tx56:List.In(Build_record_table 56 20 24 8)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma tx24:List.In(Build_record_table 24 52 56 32)(owner_rows transaction_fields). Proof. cbn;tauto. Qed.
Lemma bs72:List.In YaJ(owner_rows block_fields). Proof. cbn;tauto. Qed.
  Theorem YeVq {F}(e y:state 64 F)d p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):List.In d YeVp ->mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(YqX builder tx) ->lreach(Yh d)e p y ->YN p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->QJ.entry_call y g args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros Id M Re Lo Hi L Hc Hg En.
pose proof Hg as Hg0.
unfold YeVp in Id;cbn[List.In]in Id.
destruct Id as[<-|[<-|[<-|[<-|[]]]]];cbn[Yh guestFn_get_account_optional guestFn_get_pre_state_account_optional guestFn_mark_account_created guestFn_record_pre_state_read body]in L; (destruct Hg as[->| ->];destruct(YeVo _ e y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> &Eg&Ea); [|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En);first[exact(YeVn e _ transaction_fields(Build_record_table 8 20 24 32)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 tx8 ltac:(discriminate)En) |exact(YeVn e _ transaction_fields(Build_record_table 56 20 24 8)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 tx56 ltac:(discriminate)En) |exact(YeVn e _ block_fields YaJ _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Hg0 bs72 ltac:(discriminate)En) |discriminate].
Qed.
  Theorem YeVr {F}(e y:state 64 F)p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(YqX builder tx) ->lreach(Yh guestFn_get_storage)e p y ->YN p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->QJ.entry_call y g args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Sk Order Lo Hi L Hc Hg En.
pose proof(proj1 M)as C;pose proof Hg as Hg0.
cbn[Yh guestFn_get_storage body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Hc;cbn[YN]in Hc;destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q. }
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVZ)as ->.
pose proof(Yha e(set_locals ls1(dec_clock e))_ _ _ _ _ _ _ _ _ _ _ _ Re eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHD(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc Run1)as Rz.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&_&_).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(R1:Yam x1 bs pl rows n bo arr tx log builder msg fence first)by exact(Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M1:mapped x1)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C)|exact(eq_trans D1(proj2 M))]).
destruct Hg as[->| ->];destruct(YeVo _ x1 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> &Eg&Ea); [|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(YeVn x1 _ transaction_fields(Build_record_table 24 52 56 32)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M1 R1 Lo Hi Hg0 tx24 ltac:(discriminate)En).
Qed.
Import QnA.
  Lemma reader_entry {F}(s z:state 64 F)f args b ls rt r:code s=Yi ->arithmetic_reader 8 f=true ->QJ.entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\code z=Yi.
Proof.
intros C Hf(vs&_&Lk&_)Run;unfold lookup_code in Lk;rewrite C in Lk.
pose proof(Yb3 8 f Hf vs b ls rt Lk(set_locals ls(dec_clock s))z r C Run)as Data;injection Data as Mz Gz.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz&_&Bz&_).
repeat split;try assumption;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
Qed.
Ltac gcontra Hc Hg:=cbn[YN]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|contradiction Hc].
  Theorem get_code_rows {F}(e y:state 64 F)p g args b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(YqX builder tx) ->lreach(Yh guestFn_get_code)e p y ->YN p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->QJ.entry_call y g args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Sk Order Lo Hi L Hc Hg En.
pose proof(proj1 M)as C;pose proof Hg as Hg0.
cbn[Yh guestFn_get_code body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[rewrite E0 in Hc;gcontra Hc Hg|].
destruct(reader_entry e z1(strlit "memeq")_ _ _ _ _ C ltac:(vm_compute;reflexivity)En1 Run1)as(M1&G1&D1&B1&C1).
set(x1:=set_var(strlit "eq")v1(set_locals(locals e)z1))in L.
assert(R1:Yam x1 bs pl rows n bo arr tx log builder msg fence first)by exact(Yha e x1 _ _ _ _ _ _ _ _ _ _ _ _ Re M1 G1 D1 B1).
apply YeE in L;destruct L as[[E0 _]|[L|(x2&E2&L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w&_&L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);apply YJp in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E2 with evaluate(If _ ?A _,_)=_=>assert(X2:x2=x1)by exact(YeUf x1 x2 _ A eq_refl E2)end.
subst x2.
apply Ygc in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[rewrite E0 in Hc;gcontra Hc Hg|].
destruct(reader_entry x1 z3(strlit "htab_get")_ _ _ _ _ C1 ltac:(vm_compute;reflexivity)En3 Run3)as(M3&G3&D3&B3&C3).
set(x3:=set_var(strlit "w")v3(set_locals(locals x1)z3))in L.
assert(R3:Yam x3 bs pl rows n bo arr tx log builder msg fence first)by exact(Yha x1 x3 _ _ _ _ _ _ _ _ _ _ _ _ R1 M3 G3 D3 B3).
apply YeE in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w&_&L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);apply YJp in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E4 with evaluate(If _ ?A _,_)=_=>assert(X4:x4=x3)by exact(YeUf x3 x4 _ A eq_refl E4)end.
subst x4.
apply YeE in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply YJp in L;[rewrite L in Hc;gcontra Hc Hg|intros ? ? Hq;inversion Hq]. }
destruct(Ydgz _ _ _ x3 x5 E5)as(b5&ls5&rt5&v5&z5&En5&Run5& ->).
assert(C3':code x3=Yi)by exact C3.
destruct(reader_entry x3 z5(strlit "htab_get")_ _ _ _ _ C3' ltac:(vm_compute;reflexivity)En5 Run5)as(M5&G5&D5&B5&C5).
set(x5:=set_var(strlit "w")v5(set_locals(locals x3)z5))in L.
assert(R5:Yam x5 bs pl rows n bo arr tx log builder msg fence first)by exact(Yha x3 x5 _ _ _ _ _ _ _ _ _ _ _ _ R3 M5 G5 D5 B5).
apply YeE in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[rewrite E0 in Hc;gcontra Hc Hg| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w&_&L)];[rewrite E0 in Hc;gcontra Hc Hg|];destruct(negb _);apply YJp in L;(try(intros ? ? Hq;inversion Hq));rewrite L in Hc;gcontra Hc Hg. }
lazymatch type of E6 with evaluate(If _ ?A _,_)=_=>assert(X6:x6=x5)by exact(YeUf x5 x6 _ A eq_refl E6)end.
subst x6.
apply Ygc in L;destruct L as[[E0 _]|(b7&ls7&rt7&v7&z7&En7&Run7&_&_&L)];[rewrite E0 in Hc;gcontra Hc Hg|].
assert(C5':code x5=Yi)by exact C5.
pose proof(QgY.lookup_body x5 _ _ _ _ _ _ _ _ C5' En7 YeVZ)as ->.
assert(Sk5:FLOOKUP(globals x5)sk_key=Some(ValWord(YD bs)))by(change(FLOOKUP(globals z5)sk_key=Some(ValWord(YD bs)));rewrite G5;change(FLOOKUP(globals z3)sk_key=Some(ValWord(YD bs)));rewrite G3;change(FLOOKUP(globals z1)sk_key=Some(ValWord(YD bs)));rewrite G1;exact Sk).
pose proof(Yha x5(set_locals ls7(dec_clock x5))_ _ _ _ _ _ _ _ _ _ _ _ R5 eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHD(set_locals ls7(dec_clock x5))z7 bs pl rows n bo arr tx log builder msg fence first v7 C5' Sk5 Order Rc Run7)as Rz.
destruct(evaluate_invariants _ _ _ _ Run7)as(D7&_&_&_).
set(x7:=set_var(strlit "k")v7(set_locals(locals x5)z7))in L.
assert(R7:Yam x7 bs pl rows n bo arr tx log builder msg fence first)by exact(Yha z7 x7 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M7:mapped x7).
{ split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run7)C5')|].
change(memaddrs z7=ordinaryDomain);rewrite D7;change(memaddrs z5=ordinaryDomain);rewrite D5;change(memaddrs z3=ordinaryDomain);rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M). }
destruct Hg as[->| ->];destruct(YeVo _ x7 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> &Eg&Ea); [|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(YeVn x7 _ transaction_fields(Build_record_table 40 52 56 8)_ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M7 R7 Lo Hi Hg0 ltac:(cbn;tauto)ltac:(discriminate)En).
Qed.
End FirstDirectRows.
Module Qmx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC Qav QLI Qbv.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qaq Qa9 Qaf.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP Qd2.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF Qby QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qe6 QaE Qa8 QLx QqP QKW QgY.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg Qav Qd2.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QU QaK Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP QDD Qv8 Qo7 Qow Qao Qbb QHQ QOW.
Import Qav Qbv QL7 QCF QN FirstDirectRows Qg7 QaT Qas Qa9 Qby QaE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition hcall(q:prog 64):bool:=match q with panLang.Call _ f _|DecCall _ _ f _ _=>hmem f|_=>false end.
Definition in_list(xs:list funname)(f:funname):bool:=existsb(fun g=>bool_decide(g=f))xs.
  Definition wdirect:=List.map strlit["htab_truncate";"jset";"jdel";"state_restore";"record_pre_state_read";"ws_storage_trie";
"get_pre_state_account_optional";"get_account_optional";"get_code";"get_storage";"destroy_storage";"mark_account_created";
"htab_union_into";"warm_address";"warm_storage_key";"op_selfdestruct";"set_delegation"].
Definition YeVs(q:prog 64):option funname:=match q with panLang.Call _ f _|DecCall _ _ f _ _=>Some f|_=>None end.
Definition wrapper_callees:=List.flat_map(fun q=>match YeVs q with Some g=>[g] |None=>[]end)(subs Ybe).
Definition wclosure:=Eval vm_compute in call_closure 5000[]wrapper_callees.
  Definition YeVt(q:prog 64):bool:=match YeVs q with|Some f=>negb(hmem f) &&negb(in_list wdirect f) &&match FLOOKUP Yi f with Some(_,(bd,_))=>existsb hcall(subs bd) |None=>false end|None=>false end.
Example obligation_checks:forallb(fun q=>negb(hcall q))(subs Ybe)=true/\ forallb(YaF YeVt(in_list wclosure))(functions guestAst)=true/\excludes_site YeVt(in_list wclosure)Ybe=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Definition YeVu {F}(b:prog 64)(e:state 64 F)(lo buf:word 64):=forall q u f args bd ls rt,lreach b e q u ->YN q f args ->In f hfams ->QJ.entry_call u f args bd ls rt ->QOW.builder_table_at(set_locals ls(dec_clock u))lo buf \/YeVB(set_locals ls(dec_clock u))buf.
Definition YeVv {F}(en:state 64 F)(lo buf:word 64):=forall p s g args b ls rt,reached Ybe en p s ->YN p g args ->In g wdirect ->QJ.entry_call s g args b ls rt ->YeVu b(set_locals ls(dec_clock s))lo buf.
Theorem YeVw {F}(en:state 64 F)lo buf:code en=Yi ->YeVv en lo buf ->YeVD en lo buf.
Proof.
intros C W p s f args b ls rt X Hc If En.
destruct obligation_checks as(Nw&Tab&Root).
destruct X as[Lx|(p' &s' &g&args' &b' &ls' &rt' &R' &Hc' &Ng&En' &L)].
- exfalso;pose proof(proj1(forallb_forall _ _)Nw _(lreach_sub _ _ _ _ Lx))as K.
destruct p;cbn[YN]in Hc;try contradiction;destruct Hc as[->_];cbn[hcall]in K;rewrite YeTp in K by exact If;discriminate K.
- destruct(classic(In g wdirect))as[Ig|Nig];[exact(W p' s' g args' b' ls' rt' R' Hc' Ig En' _ _ _ _ _ _ _ L Hc If En)|exfalso].
pose proof(YJ _ _ C _ _ R')as Cs'.
pose proof(YaU YeVt(in_list wclosure)Tab _ _ _ _ C Root R')as Fm.
pose proof En' as(vs&_&Lk&_);unfold lookup_code in Lk;rewrite Cs' in Lk.
destruct(FLOOKUP Yi g)as[[ps[bd sh]]|]eqn:Fg;[|discriminate Lk].
destruct(_&&_)%bool in Lk;[injection Lk as<- _ _|discriminate Lk].
assert(Hb:existsb hcall(subs bd)=true).
{ apply existsb_exists;exists p;split;[exact(lreach_sub _ _ _ _ L)|].
destruct p;cbn[YN]in Hc;try contradiction;destruct Hc as[->_];cbn[hcall];exact(YeTp _ If). }
destruct p';cbn[YN]in Hc';try contradiction;destruct Hc' as[->_];cbn[YeVt YeVs]in Fm;rewrite Fg,Hb in Fm; (assert(Hn:hmem g=false)by(destruct(hmem g)eqn:Hm;[exfalso;exact(Ng(YeTo g Hm))|reflexivity]);assert(Wn:in_list wdirect g=false)by(destruct(in_list wdirect g)eqn:Wm;[exfalso;apply Nig;unfold in_list in Wm;apply existsb_exists in Wm as(z&Iz&Ez);apply bool_decide_spec in Ez;subst z;exact Iz|reflexivity]);rewrite Hn,Wn in Fm;discriminate Fm).
Qed.
  Definition row_ready {F}(c:state 64 F)(lo buf:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,mapped c/\Yam c bs pl rows n bo arr tx log builder msg fence first/\ w2n(builder_base builder)<=w2n lo/\w2n buf<=w2n(YqX builder tx) /\ FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) /\Yal bs tx.
Definition YeVx {F}(c:state 64 F)(lo buf:word 64):=exists bs pl rows n bo arr tx log builder msg fence first o row tab hp,mapped c/\Yam c bs pl rows n bo arr tx log builder msg fence first/\Yn c hp/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals c)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals c)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ Ya c(strlit "t")tab/\List.In row(owner_rows o) /\Yl c(owner_record o bs tx msg)(record_offset row)=Word tab/\ w2n(builder_base builder)<=w2n lo/\w2n buf<=w2n(YqX builder tx).
Definition YeVy:=[guestFn_get_account_optional;guestFn_get_pre_state_account_optional;guestFn_mark_account_created;guestFn_record_pre_state_read;guestFn_get_storage;guestFn_get_code].
Example caller_body_checks:forallb(fun d=>forallb(fun q=>match YeVs q with|Some f=>negb(hmem f) ||bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "htab_del") |None=>true end)(subs(Yh d))) (YeVy++[guestFn_jset;guestFn_jdel])=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeVz {F} d(e u:state 64 F)q f args:List.In d(YeVy++[guestFn_jset;guestFn_jdel]) ->lreach(Yh d)e q u ->YN q f args ->In f hfams ->f=strlit "htab_set" \/f=strlit "htab_del".
Proof.
intros Id L Hc If;pose proof(proj1(forallb_forall _ _)caller_body_checks d Id)as K;cbv beta in K.
pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Q.
destruct q;cbn[YN]in Hc;try contradiction;destruct Hc as[->_];cbn[YeVs]in Q;rewrite YeTp in Q by exact If;cbn in Q; (apply orb_true_iff in Q as[Q|Q];apply bool_decide_spec in Q;[left|right];exact Q).
Qed.
Theorem YeW0 {F} d(c:state 64 F)lo buf:List.In d YeVy ->row_ready c lo buf ->YeVu(Yh d)c lo buf.
Proof.
intros Id(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&M&Rc&Lo&Hi&Sk&Order)q u f args bd ls rt L Hc If En;left.
pose proof(YeVz d c u q f args ltac:(apply in_or_app;left;exact Id)L Hc If)as Hg.
unfold YeVy in Id;cbn[List.In]in Id.
destruct Id as[Id|[Id|[Id|[Id|[Id|[Id|[]]]]]]];subst d.
1-4:refine(YeVq c u _ q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf _ M Rc Lo Hi L Hc Hg En);cbn;tauto.
- exact(YeVr c u q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Rc Sk Order Lo Hi L Hc Hg En).
- exact(get_code_rows c u q f args bd ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Rc Sk Order Lo Hi L Hc Hg En).
Qed.
Theorem YeW1 {F} d(c:state 64 F)lo buf:d=guestFn_jset \/d=guestFn_jdel ->YeVx c lo buf ->YeVu(Yh d)c lo buf.
Proof.
intros Id(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&o&row&tab&hp&M&Rc&Hp&Before&After&J&Cap&T&Row&Slot&Lo&Hi)q u f args bd ls rt L Hc If En;left.
pose proof(YeVz d c u q f args ltac:(apply in_or_app;right;destruct Id as[-> | ->];cbn;tauto)L Hc If)as Hg.
destruct Id as[-> | ->].
- destruct Hg as[->| ->].
+exact(YeVR c bs pl rows n bo arr tx log builder msg fence first o row tab hp lo buf M Rc Hp Before After J Cap T Row Slot Lo Hi u q args bd ls rt L Hc En).
+exfalso;refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
- destruct Hg as[->| ->].
+exfalso;refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
+exact(YeVS c bs pl rows n bo arr tx log builder msg fence first o row tab hp lo buf M Rc Hp Before After J Cap T Row Slot Lo Hi u q args bd ls rt L Hc En).
Qed.
Definition YeW2:=List.map strlit["get_account_optional";"get_pre_state_account_optional";"mark_account_created";"record_pre_state_read";"get_storage";"get_code"].
Definition YeW3:=List.map strlit["jset";"jdel"].
Definition YeW4:=List.map strlit["htab_truncate";"state_restore";"ws_storage_trie";"destroy_storage";"htab_union_into";
"warm_address";"warm_storage_key";"op_selfdestruct";"set_delegation"].
  Theorem YeW5 {F}(en:state 64 F)lo buf a:mapped en ->w2n lo<=w2n a ->w2n a+8<=w2n buf -> (forall p s g args b ls rt,reached Ybe en p s ->YN p g args ->In g YeW2 ->QJ.entry_call s g args b ls rt ->row_ready(set_locals ls(dec_clock s))lo buf) -> (forall p s g args b ls rt,reached Ybe en p s ->YN p g args ->In g YeW3 ->QJ.entry_call s g args b ls rt ->YeVx(set_locals ls(dec_clock s))lo buf \/YeVu b(set_locals ls(dec_clock s))lo buf) -> (forall p s g args b ls rt,reached Ybe en p s ->YN p g args ->In g YeW4 ->QJ.entry_call s g args b ls rt ->YeVu b(set_locals ls(dec_clock s))lo buf) ->YeTu en a/\YeUn en a/\YeV5 en a.
Proof.
intros M Lo Hi Rows Jrows Rest.
apply(YeVE en lo buf a M);[|exact Lo|exact Hi].
apply(YeVw en lo buf(proj1 M)).
intros p s g args b ls rt R Hc Ig En.
pose proof(YJ _ _(proj1 M)_ _ R)as Cs.
Ltac lk_body Cs En d:=lazymatch type of En with QJ.entry_call _ ?g _ _ _ _=>let D:=fresh in assert(D:exists ps rf,FLOOKUP Yi g=Some(ps,(Yh d,rf)))by(do 2 eexists;vm_compute;reflexivity);let ps:=fresh in let rf:=fresh in destruct D as(ps&rf&D);pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ Cs En D)as ->end.
unfold wdirect in Ig;cbn[List.map List.In]in Ig.
repeat destruct Ig as[<-|Ig];try contradiction Ig.
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- destruct(Jrows p s _ args b ls rt R Hc ltac:(cbn;tauto)En)as[Jr|Ob];[|exact Ob];lk_body Cs En guestFn_jset;exact(YeW1 guestFn_jset _ lo buf(or_introl eq_refl)Jr).
- destruct(Jrows p s _ args b ls rt R Hc ltac:(cbn;tauto)En)as[Jr|Ob];[|exact Ob];lk_body Cs En guestFn_jdel;exact(YeW1 guestFn_jdel _ lo buf(or_intror eq_refl)Jr).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_record_pre_state_read;exact(YeW0 guestFn_record_pre_state_read _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_get_pre_state_account_optional;exact(YeW0 guestFn_get_pre_state_account_optional _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_account_optional;exact(YeW0 guestFn_get_account_optional _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_code;exact(YeW0 guestFn_get_code _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- lk_body Cs En guestFn_get_storage;exact(YeW0 guestFn_get_storage _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- lk_body Cs En guestFn_mark_account_created;exact(YeW0 guestFn_mark_account_created _ lo buf ltac:(cbn;tauto)(Rows p s _ args _ ls rt R Hc ltac:(cbn;tauto)En)).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
- exact(Rest p s _ args b ls rt R Hc ltac:(cbn;tauto)En).
Qed.
  End Qmx.
Module QE9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qaq Qa9.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas Qay QKF Qby QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qe6 Qa8 QLx QqP QKW QgY.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QaK Qit Qbb Qec QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP QDD Qv8 Qo7 Qbb QHQ QOW QEr.
Import Qmx Qb0 Qbu Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas Qa9 Qby.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma Y9c {F}(s:state 64 F)a b tab:memory s a=Word tab ->theWord(memory s a)=theWord(memory s b) ->memory s b=Word tab.
Proof. intros A E;rewrite A in E;cbn in E;destruct(memory s b)as[w];cbn in E;rewrite E;reflexivity. Qed.
Lemma warm152:List.In(Build_record_table 152 20 24 4)(owner_rows warm_fields). Proof. cbn;tauto. Qed.
Lemma warm160:List.In(Build_record_table 160 52 56 4)(owner_rows warm_fields). Proof. cbn;tauto. Qed.
  Theorem YeW6 {F}(u:state 64 F)g c row ev rest b ls rt bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):mapped u ->Yam u bs pl rows n bo arr tx log builder msg fence first ->w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(YqX builder tx) ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->Ybh u ev msg -> (c,row)=(168,Build_record_table 152 20 24 4) \/(c,row)=(176,Build_record_table 160 52 56 4) ->g=strlit "htab_set" \/g=strlit "htab_del" ->QJ.entry_call u g(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w c)])::rest)b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock u))lo buf.
Proof.
intros M Ru Lo Hi Ev Links Cr Hg En.
destruct(YeVm u g _ ev c rest b ls rt(proj1 M)Hg Ev En)as(tab&T&Slot).
destruct Links as(L1&L2).
assert(Row:List.In row(owner_rows warm_fields) /\Yl u(owner_record warm_fields bs tx msg)(record_offset row)=Word tab).
{ unfold Yl in*;destruct Cr as[Cr|Cr];injection Cr as -> ->;split;[exact warm152| |exact warm160|];cbn[owner_record record_offset].
- exact(Y9c u _ _ tab Slot L1).
- exact(Y9c u _ _ tab Slot L2). }
destruct Row as(Row&Cell).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,warm_fields,row,tab.
split;[exact(Yha u(set_locals ls(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)|].
split;[exact Row|split;[exact Cell|split;[exact T|split;[exact Lo|exact Hi]]]].
Qed.
  Theorem warm_address_rows {F}(e y:state 64 F)p g args b ls rt ev bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ybh e ev msg ->w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(YqX builder tx) ->lreach(Yh guestFn_warm_address)e p y ->YN p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->QJ.entry_call y g args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Ev Links Lo Hi L Hc Hg En;pose proof Hg as Hg0.
cbn[Yh guestFn_warm_address body]in L.
destruct Hg as[->| ->];destruct(YeVo _ e y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> &Eg&Ea); [|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(YeW6 e _ 168(Build_record_table 152 20 24 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M Re Lo Hi Ev Links(or_introl eq_refl)Hg0 En).
Qed.
Lemma YeW7:FLOOKUP Yi(strlit "sk_make")=Some(params(strlit "sk_make"),(Yh guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.
  Theorem YeW8 {F}(e y:state 64 F)p g args b ls rt ev bs pl rows n bo arr tx log builder msg fence first(lo buf:word 64):mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->YH ev ->Ybh e ev msg ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n(builder_base builder)<=w2n lo ->w2n buf<=w2n(YqX builder tx) ->lreach(Yh guestFn_warm_storage_key)e p y ->YN p g args ->g=strlit "htab_set" \/g=strlit "htab_del" ->QJ.entry_call y g args b ls rt ->QOW.builder_table_at(set_locals ls(dec_clock y))lo buf.
Proof.
intros M Re Ev Fr Links Sk Order Lo Hi L Hc Hg En;pose proof Hg as Hg0;pose proof(proj1 M)as C.
cbn[Yh guestFn_warm_storage_key body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)].
{ rewrite E0 in Hc;cbn[YN]in Hc;destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q. }
pose proof(QgY.lookup_body e _ _ _ _ _ _ _ _ C En1 YeW7)as ->.
pose proof(Yha e(set_locals ls1(dec_clock e))_ _ _ _ _ _ _ _ _ _ _ _ Re eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(YHD(set_locals ls1(dec_clock e))z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc Run1)as Rz.
destruct(YjT(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run1)as(Gz&Uz).
destruct(evaluate_invariants _ _ _ _ Run1)as(Dz&_&_&_).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in L.
assert(R1:Yam x1 bs pl rows n bo arr tx log builder msg fence first)by exact(Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl).
assert(M1:mapped x1)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C)|exact(eq_trans Dz(proj2 M))]).
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite Gz;exact Ev).
pose proof Re as(h&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
destruct Order as(KL&KH).
assert(Lw:forall k,k<=184 ->w2n(YD bs)+52<=w2n(ev+n2w k)%w)by(intros k K;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);unfold Yn in Py;rewrite YGa in Hy;change scratchStart with 2952790016 in EvLo;lia).
assert(Lm:forall k,k<=176 ->w2n(YD bs)+52<=w2n(msg+n2w k)%w)by(intros k K;rewrite Yo by(pose proof(w2n_lt first);lia);lia).
assert(Links1:Ybh x1 ev msg).
{ destruct Links as(L1&L2);unfold Ybh,Y8 in*;change(memory x1)with(memory z1).
rewrite !Uz by(right;first[apply Lw;lia|apply Lm;lia]);split;assumption. }
destruct Hg as[->| ->];destruct(YeVo _ x1 y _ _ p _ args L Hc ltac:(vm_compute;reflexivity))as(-> &Eg&Ea); [|vm_compute in Eg;discriminate Eg];rewrite<-Ea in En.
exact(YeW6 x1 _ 176(Build_record_table 160 52 56 4)ev _ b ls rt bs pl rows n bo arr tx log builder msg fence first lo buf M1 R1 Lo Hi Ev1 Links1(or_intror eq_refl)Hg0 En).
Qed.
Definition warm_ready {F}(c:state 64 F)(lo buf:word 64):=exists ev bs pl rows n bo arr tx log builder msg fence first,mapped c/\Yam c bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) /\YH ev/\Ybh c ev msg/\ FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) /\Yal bs tx/\ w2n(builder_base builder)<=w2n lo/\w2n buf<=w2n(YqX builder tx).
  End QE9.
Module QSn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal.
Import Qa9 Qaf.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx QaW Qa7 Qeg Qai Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF Qcg Qbg Qby QEU QdB QDH QaT Qau QLw QaM Qgy QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QsJ QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qa7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QCF QL7 Qg7 QaT Qas Qby Qa9 QaP Qv8 Qag Qa7 QaZP Qez.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Example sys_keeps_journal:keeps_key(strlit "journal")Ydx sys_body=true/\keeps_key(strlit "journal_cap")Ydx sys_body=true/\ keeps_key sk_key Ydx sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YeW9 input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists key log bo,w2n key+64<=w2n log/\w2n log+YP<=w2n bo/\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\ forall p u,reached sys_body sys p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros D start Sys Time U P.
destruct(Ycxe input ctxt s0 k sys lower D Sys Time U P)as(key&log&bo&Sk&J&Cap&Bo&Gap&Hi).
exists key,log,bo;split;[exact Gap|split;[exact Hi|split;[exact Bo|]]].
intros p u R.
assert(C:code sys=Yi)by exact(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys).
destruct journal_globals_fixed as[(_&Jall)(_&Call)].
destruct initialized_tail_checked as(_&_&_&_&_&Tall&_).
destruct sys_keeps_journal as(Js&Cs&Ks).
rewrite(proj2(Yai _ _ Jall _ _ _ _ C Js R)),(proj2(Yai _ _ Call _ _ _ _ C Cs R)),(proj2(Yai _ _ Tall _ _ _ _ C Ks R)).
auto.
Qed.
Import Qbg Qcg Qay.
Example sys_cut_checks:Yfu Yea YcQI YOV sys_body=false/\ keeps_key(strlit "bs")Ydx YeH=true/\forallb(Qag.entry_ok(strlit "bs")Ydx)(functions guestAst)=true/\ keeps_key(strlit "bs")Ydx sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YIi input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body sys ->exists bs,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\ forall p u,reached sys_body sys p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)).
Proof.
intros D start Sys.
assert(C:code(set_clock k s0)=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_tail_dominance_checked as(Closed&Init&_).
destruct sys_cut_checks as(Bad&Kt&Ball&Ks).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Sys)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Reach)as(bs&Bs&Sk).
pose proof(YJ _ _ C _ _ Reach)as Cst.
destruct initialized_tail_checked as(_&_&_&_&Kst&Tall&_).
assert(Bsys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs))by(rewrite(proj2(Yai _ _ Ball _ _ _ _ Cst Kt Sub));exact Bs).
assert(Ssys:FLOOKUP(globals sys)sk_key=Some(ValWord(YD bs)))by(rewrite(proj2(Yai _ _ Tall _ _ _ _ Cst Kst Sub));exact Sk).
exists bs;split;[exact Bsys|intros p u R].
pose proof(YJ _ _ C _ _ Sys)as Cs.
destruct sys_keeps_journal as(_&_&Kk).
rewrite(proj2(Yai _ _ Ball _ _ _ _ Cs Ks R)),(proj2(Yai _ _ Tall _ _ _ _ Cs Kk R));auto.
Qed.
  Lemma YeWA(bs tx key log:word 64):Yal bs tx ->key=YD bs ->w2n key+64<=w2n log ->w2n bs+80<=w2n log.
Proof. intros(Lo&_) ->Gap;lia. Qed.
Theorem YeWB input ctxt s0 k sys lower bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start sys_body sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yal bs tx ->exists log bo,w2n bs+80<=w2n log/\w2n log+YP<=w2n bo/\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\ forall p u,reached sys_body sys p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs).
Proof.
intros D start Sys Time U P Bs Order.
destruct(YeW9 input ctxt s0 k sys lower D Sys Time U P)as(key&log&bo&Gap&Hi&Bo&G).
destruct(YIi input ctxt s0 k sys D Sys)as(bs' &Bs' &K).
rewrite Bs in Bs';injection Bs' as<-.
assert(Key:key=YD bs).
{ destruct(G _ _(reached_root _ _))as(_&_&S1);destruct(K _ _(reached_root _ _))as(_&S2);rewrite S1 in S2;injection S2 as ->;reflexivity. }
exists log,bo;split;[exact(YeWA bs tx key log Order Key Gap)|split;[exact Hi|split;[exact Bo|]]].
intros p u R;destruct(G p u R)as(J&C&_);destruct(K p u R)as(B&S);auto.
Qed.
End QSn.
Module Qayt.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qac Qae QaT Qa0 QaKQ Qc4 QaA QaL QpK Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qee QaxN QYJ QaxK QaxP Qbh QbO QcN QN0 Qat Qau QaK QaE QaP.
Lemma YeWC {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->exists base,Yn s base/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord base).
Proof.
intros M B Site Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(fresh_tx_site_heap start s Qc4.fresh_tx_call M B eq_refl Site)as(base&Ptr&Low&Fit&Al).
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&v&u&Args&Look&Exec&_& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_fresh_tx")=Some([],(Yh guestFn_state_fresh_tx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>destruct(YcF2 st u base v Ms Ptr(conj Low Fit)Exec)as(Ts&stop&H&A&R&Rows)end.
exists base;exact(conj Ptr Ts).
Qed.
Theorem YeWD {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->exists key tx hp outer,FLOOKUP(globals(Y74 start))Yeu=Some(ValWord key) /\ sourceBase<=w2n key/\aligned 3 key/\w2n key+128<=w2n tx/\w2n tx+72<=w2n(Yq outer) /\ FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\Yao t tx 32(Yq outer) /\ Yau outer=20/\Yn t hp/\YaR t hp outer/\ forall log addr,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->w2n log+YP<=w2n tx ->YeIq t tx hp log outer[]addr key(fun b n=>b=log/\n=YP)[].
Proof.
intros M B Site Run;destruct(YHX start s Qc4.fresh_tx_call M B eq_refl Site)as(key&Base&Align&Install&_&before&Hb&Klo&Klim).
destruct(YeWC start s t M B Site Run)as(tx&Ht&Ts);unfold Yn in Ht;rewrite Hb in Ht;injection Ht as<-.
destruct(YPI start s t M B Site Run)as(tx&hp&_&Next&Ts' &Heap&A&Size&Tables).
rewrite Ts in Ts';injection Ts' as<-.
set(spec:=Build_record_table 32 20 24 8).
destruct(YcRP t before _ hp tx_rows spec ltac:(unfold spec;vm_compute;tauto)Tables)as(tab&endp&Low& (Slot&Header&Empty) &Top).
destruct(Yclj t tab endp spec ltac:(lia)ltac:(unfold YP2,spec;vm_compute;intuition congruence)Empty)as(outer&Id&Width&Stride&Ready).
pose proof Empty as(ks&ns&ord&half&Layout&_);pose proof Layout as(_&_&_&_&_&_&_&_&_&Count&_).
assert(Zero:Yao t(Yq outer)24(n2w 0))by(rewrite Id;exact Count).
destruct(YeJ4 t endp outer Ready Zero)as(Row&Z&O).
pose proof(YrQ t endp hp outer Row Top)as R.
exists key,before,hp,outer;refine(conj Install(conj Base(conj Align(conj Klo(conj _(conj Ts(conj _(conj Width(conj Heap(conj R _))))))))));[rewrite Id;lia|rewrite Id;exact Slot|].
intros log addr J C Fit.
assert(Away:Yav(fun b n=>b=log/\n=YP)outer).
{ intros b n c k[-> ->]D;pose proof(Ydo t endp outer c k Ready D);unfold YU;rewrite Id in*;left;lia. }
assert(G:Ydd t hp(fun b n=>b=log/\n=YP)[outer]).
{ split;[intros r[<-|[]];exact(conj(proj1 R)Away)|intros r q[<-|[]][<-|[]];congruence]. }
refine(conj Ts(conj _(conj _(conj A(conj G(conj _(conj(conj eq_refl eq_refl)(conj(or_introl Z)(conj R(conj Heap(conj(proj2 Size)(conj _(conj J(conj C(conj _ O))))))))))))))).
- rewrite Id;exact Slot.
- lia.
- intros b n[-> ->];lia.
- pose proof(w2n_lt before);lia.
- intros src[].
Qed.
End Qayt.
Module QYF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QaT Qc4 QpK Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qau QaP Qbg Qc7.
Local Abbreviation fresh:=Qc4.fresh_tx_call.
Lemma YeWE:forallb(cut_entry Yea fresh_tx_site YOV)(functions guestAst)=true/\ Yfu Yea fresh_tx_site YOV QG.entry_call=true/\ Yfu Yea fresh_tx_site YOV fresh=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QYF.
Module Qayu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qae QaT Qc4 QpK Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaxN QYJ QaxK Qau QaE QaP Qayt Qbg Qa7 Qez QaW Qag Qaf Qc7 Qdo.
Local Abbreviation fresh:=Qc4.fresh_tx_call.
Import QYF QAQ.
Theorem YeWF {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start fresh s ->evaluate(fresh,s)=(None,t) ->exists key tx hp log outer,FLOOKUP(globals(Y74 start))Yeu=Some(ValWord key) /\ sourceBase<=w2n key/\aligned 3 key/\w2n key+128<=w2n tx/\w2n log+YP<=w2n tx/\w2n tx+72<=w2n(Yq outer) /\Yau outer=20/\ YnB t tx hp log key outer[] /\forall addr,YN3 t hp outer addr.
Proof.
intros M B Site Run;destruct YeWE as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Safe Bad Site)as(q&st&Cut&Init&Next).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Cut)as Mem;rewrite unique_initialized_tail in Mem;destruct Mem as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
destruct(Yzz start st M B Init)as(buf&log&stop& (_&J&Cap&Pt) &_&Size).
pose proof(YpP fresh_tx_site YeH st s fresh(w2n log+YP)fresh_tx_writers_exclusion C(proj1(proj2 initialized_tail_checked))ltac:(exists stop;exact(conj Pt Size))Next eq_refl)as(front&H&Bound).
destruct(YeWC start s t M B Site Run)as(tx0&P&Tx);unfold Yn in P;rewrite H in P;injection P as<-.
destruct(YeWD start s t M B Site Run)as(key&tx&hp&outer&Install&Low&A&KL&OL&Ts&Slot&Width&Ptr&Row&Seed).
rewrite Tx in Ts;injection Ts as<-.
assert(Globals:forall k,Y7O k ->keeps_key k Ydx fresh=true ->FLOOKUP(globals t)k=FLOOKUP(globals st)k).
{ intros k(Stable&All)Here;rewrite(Yap _ _ All(_,s)(YJ _ _ C _ _ Next)Here _ _ Run).
exact(proj2(Yai _ _ All _ _ _ _ C Stable Next)). }
destruct journal_globals_fixed as(Jf&Cf).
assert(Each:forall addr,YeIq t front hp log outer[]addr key(fun b n=>b=log/\n=YP)[])by(intro addr;exact(Seed log addr(eq_trans(Globals _ Jf eq_refl)J)(eq_trans(Globals _ Cf eq_refl)Cap)(proj1 Bound))).
destruct(Each(n2w 0))as(Txg&St&Base&Align&_&_&_&_&R&Ht&Fit&_&Jg&Cg&_&Owned).
exists key,front,hp,log,outer;refine(conj Install(conj Low(conj A(conj KL(conj(proj1 Bound)(conj OL(conj Width(conj _ _)))))))).
- refine(conj Txg(conj St(conj Base(conj Align(conj Ht(conj Fit(conj Jg(conj Cg(conj _ Owned))))))))).
refine(conj R(conj _(conj _ _)));[lia|intros r[]|intros r q[]].
- intro addr;destruct(Each addr)as(_&_&_&_&_&_&_&Q&_);exact Q.
Qed.
End Qayu.
Module Q0r.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qas QZ QQ QeK Qc4 QJ Qau QG QaT Qee QdJ Qa0 Qad.
Open Scope N_scope.
Local Lemma YeWG {F}(s:state 64 F)base lo hi specs:records_in_order s base lo hi specs ->forall row tab,List.In row specs ->Yl s base(record_offset row)=Word tab ->w2n lo<=w2n tab.
Proof.
revert lo;induction specs as[|spec specs IH];intros lo Ordered row tab Member Field;[contradiction|].
destruct Ordered as(address&stop&Lower& (Slot&Span&_) &Limit&More).
destruct Member as[<-|Member].
- destruct Slot as(_&Current);rewrite Field in Current;injection Current as<-;exact Lower.
- pose proof(IH stop More row tab Member Field);lia.
Qed.
Theorem YeWH {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->exists tx,FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) /\Yb7 t tx.
Proof.
intros Map Base Visit Run.
destruct(YPI start s t Map Base Visit Run)as(tx&stop&_&Floor&Tx&Ptr&Align&Span&Records).
exists tx;split;[exact Tx|].
intros row tab Member Field;rewrite<-Floor.
exact(YeWG t tx(Yab tx(n2w 72))stop tx_rows Records row tab Member Field).
Qed.
End Q0r.
Module Qayv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qc4 Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QCF QL7 Qg7 QaT Qas QaP QSn Qc4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition YeWI:=match sys_body with Seq _ r=>r|_=>panLang.Skip end.
Lemma YGv:sys_body=Seq Qc4.fresh_tx_call YeWI.
Proof. reflexivity. Qed.
  End Qayv.
Module QJl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import Qcf QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QCF QL7 Qg7 QaT Qas QeG QaP QDD Qv8 Qo7 Qow Qao Qbb QrZ Qcf.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Fixpoint dsafe(p:prog 64):bool:=match p with|panLang.Skip=>true|If _ a b=>dsafe a&&dsafe b|Seq a b=>(dsafe a&&dsafe b) ||ends_path b|panLang.Return _|Raise _ _=>true|_=>false end.
Definition any_call(q:prog 64):bool:=match q with panLang.Call _ _ _|DecCall _ _ _ _ _=>true|_=>false end.
Definition nocall(p:prog 64):bool:=forallb(fun q=>negb(any_call q))(subs p).
Lemma nocall_child {F} p(s:state 64 F)q u:lchild p s q u ->nocall p=true ->nocall q=true.
Proof.
intros L N;unfold nocall in*;apply forallb_forall;intros r Ir.
apply(proj1(forallb_forall _ _)N);exact(Qcf.YdiA _ _ _(Qcf.lchild_sub _ _ _ _ L)Ir).
Qed.
    Definition YeWJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(kb:word 64):=forall hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n kb \/w2n kb+32<=w2n a.
Lemma YRN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:Yam s bs pl rows n bo arr tx log builder msg fence first ->YeWJ s bs pl rows n bo arr tx log builder msg fence first kb ->YeVl s bs pl rows n bo arr tx log builder msg fence first kb.
Proof. intros(hp&old&fresh&warm&Lay)K;exists hp,old,fresh,warm;split;[exact Lay|exact(K hp old fresh warm Lay)]. Qed.
  End QJl.
Module Qayw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC Qav QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP Qd2.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qc4 Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg Qav Qd2.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QCF QL7 Qg7 QaT Qas QaP QSn Qc4 Qayv QJl QDD Qav Qag QaxM Qi7 Qv8 QYJ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition dmark(q:prog 64):bool:=match q with panLang.Call _ f _=>bool_decide(f=strlit "op_dispatch") |_=>false end.
Definition fresh_names:=Eval vm_compute in call_closure 5000[] [strlit "state_fresh_tx"].
Definition YeWK(f:funname):bool:=existsb(fun g=>bool_decide(g=f))fresh_names.
Example fresh_checks:forallb(YaF dmark YeWK)(functions guestAst)=true/\ excludes_site dmark YeWK Qc4.fresh_tx_call=true/\ keeps_key Yeu YeIw sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
    End Qayw.
Module Qayx.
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
Import QT QN QQ.
Import list.
Import QJ Qag Qav Qpa Qc7 QaS Qaq ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbr Qar Qx6 Qbp QG QYJ Qab QaxM QaxN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YeWL(p:prog 64):=match p with|panLang.Call(Some(Some(Global,k),None))f _=>bool_decide(k=strlit "bs" /\f=strlit "alloc") |_=>false end.
Example block_key_marks:forallb(YaF YeWL Y3P)(functions guestAst)=true/\ forallb(YaF YeWL writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeWM {F}(s t u:state 64 F)p:mapped s ->YZ s ->evaluate(YSG,s)=(None,t) ->reached YFh t p u ->YeWL p=true ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M A Run At Mark;destruct(YeIy s t M A Run)as(key&hp&B&Al&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;refine(conj B(conj Al(conj _ _))).
- rewrite(proj2(Yai _ _ Closed _ _ _ _ Ct Safe At));exact K.
- refine(YnQ YFh t(w2n key+128)Ct _ YeWL(proj2 block_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaU _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma YeWN {F} p q(e u:state 64 F)target:code e=Yi ->excludes_site YeWL Y3P p=true ->YeWL target=true ->reached(Seq p q)e target u ->exists mid,evaluate(p,e)=(None,mid) /\reached q mid target u.
Proof.
intros C Check Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(body&x&Edge&Tail)];[discriminate|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 block_key_marks)_ _ _ _ C Check Tail);congruence|eauto].
Qed.
Lemma YeWO {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YeWL Y3P a&&arena_check YAd a)xs=true ->mapped e ->YZ e ->YeWL p=true ->reached(YRP xs)e p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\ FLOOKUP(globals(YUj e(List.app xs[YSG])))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YeWN YSG YFh e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
destruct(YeWM e t u p M A Run R Mark)as(key&B&Al&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold YUj;cbn[List.app List.fold_left];rewrite Run;cbn[snd].
destruct evm_startup_checks as(_&_&Closed&Safe&_).
rewrite<-(proj2(Yai _ _ Closed _ _ _ _(proj1(YI _ _ _ _ Run M))Safe R));exact K.
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YeWN a(YRP rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
destruct(IH mid Rest(YI _ _ _ _ Run M)(Yv0 YAd YJO _ Good e mid None M A Run Logic.I)Mark R)as(key&B&Al&Init&End&Floor).
exists key;refine(conj B(conj Al(conj _(conj End Floor)))).
unfold YUj;cbn[List.app List.fold_left];rewrite Run;exact Init.
Qed.
Theorem YeWP {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YeWL p=true ->reached QG.entry_call start p u ->exists key,sourceBase<=w2n key/\aligned 3 key/\FLOOKUP(globals(Y74 start))Yeu=Some(ValWord key) /\ FLOOKUP(globals u)Yeu=Some(ValWord key) /\YaK(w2n key+128)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq YgB(YRP YeJ0))en p u)in Tail.
destruct(YeWN YgB _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
destruct(YeWO YeJ0 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(Yy4 en mid M Base Mem)Mark Rest)as(key&B&Al&Init&K&Floor).
exists key;refine(conj B(conj Al(conj _(conj K Floor)))).
unfold Y74,YUj;fold en;cbn[List.fold_left];rewrite Mem;exact Init.
Qed.
End Qayx.
Module QlC.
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
Import Qa7 Qbg QaW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdh Qeq Qbg QaW QcS QaF.
Definition YeWQ:=outside_names(map strlit["execute_block";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_frames"]).
Definition YeWR(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "op_dispatch")|_=>false end.
Example dispatch_after_init_checked:forallb(cut_entry Yea YeWR YeWQ)(functions guestAst)=true/\ Yfu Yea YeWR YeWQ QG.entry_call=true/\ Yfu Yea YeWR YeWQ Yz=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Y73 input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ycr8 s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ycr9 input ctxt s0 k st D Reach)as(bs&ws&B&W&Room).
pose proof(YJ _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yai _ _ workspace_table_checked YeH st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End QlC.
Module Qayy.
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
Import QN QT QQ QaP Qh5 Qeg QJ Qaf QmM QbF QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7 QaT QaD Qfl QfA Qcr Qdh Qfc Qac Qdn.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Import Qa7 Qbg QbP QbF QgN QaA Qak QQ QY QaW Qdm QaX QG.
Import SourceSemantics.
Import Qac Qah Qfc QaT QG Qaw Qdh Qdn Qbg QaW QbP QaD.
Import alignment.
Import Qayx QaxM QYJ QlC QaF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition YeWS {F}(s:state 64 F):=exists bs key,aligned 3 key/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)Yeu=Some(ValWord key) /\w2n key+128<=w2n bs.
Theorem YeWT {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->YeWS t.
Proof.
intros M Base Site Run;set(root:=Yh guestFn_state_init)in*.
destruct(Yhc _ _ _ _ block_factory_position root s s t ret(reached_root _ _)Run)as(u&last&Path&At&_&Whole).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(A:reached QG.entry_call start(Ymg(strlit "bs")80)u)by(eapply reached_child;[exact Visit|apply seq_left_run]).
destruct(YeWP start u(Ymg(strlit "bs")80)M Base eq_refl A)as(ws&BaseW&AlW&_&W&bs&H&Low&Hi).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
destruct(YaE(Ymg(strlit "bs")80)YCo u last ret eq_refl Whole)as(mid&Alloc&Init).
destruct(Ytr u mid _ 80 bs(proj1 Mu)H Hi eq_refl Alloc)as(_&_&_&G).
assert(Bs:FLOOKUP(globals mid)(strlit "bs")=Some(ValWord bs))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Ysl _ _ _ _ _ Path _ _ Whole)as(z&All&Keep);change(evaluate(root,s)=(Some(panSem.Return ret),z))in All;rewrite Run in All;injection All as<-.
pose proof(f_equal snd Keep)as Gl;change(globals t=globals last)in Gl.
exists bs,ws;split;[exact AlW|];split;[rewrite Gl,(Yap _ _(proj1 block_pointer_after_init) (YCo,mid) (proj1(YI _ _ _ _ Alloc Mu))initialized_block_key_frame _ _ Init);exact Bs|split;[|exact Low]].
rewrite Gl,(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YCo,mid)(proj1(YI _ _ _ _ Alloc Mu))eq_refl _ _ Init);cbn[snd];rewrite G,FLOOKUP_UPDATE;exact W.
Qed.
Theorem YeWU input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->YeWS st.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkS _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFR)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(Ykz _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(YeWT start _ _ _ M(Yac _ _ _ D)E Run).
Qed.
Theorem YLM input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YeWS s.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc3 Yea _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YeWU input ctxt s0 k st D Reach)as(bs&ws&Al&B&W&Room).
pose proof(YJ _ _ C _ _ Reach)as Cs.
exists bs,ws;split;[exact Al|];split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|].
split;[rewrite(proj2(Yai _ _(proj1(proj2(proj2 evm_startup_checks)))YeH st _ s Cs eq_refl From));exact W|exact Room].
Qed.
End Qayy.
Module QKo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw QbG Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QCF QL7 Qg7 QaC QaT Qas QaP QSn Qayu QbG Qayw Qayv QJl QDD Qi7 Qv8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Lemma YRM {F}(a:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:88<=w2n kb ->w2n kb+128<=w2n bs ->YeWJ a bs pl rows n bo arr tx log builder msg fence first kb.
Proof.
intros Lo Ord hp old fresh warm Lay c Cell.
pose proof Lay as(_&_&_&BsTx&TxFence&Fence&Msg&_&_&_&_&_&_& (Items&_) &_).
destruct Cell as[B|[T|[Mm|(r&b&len&In&Seg&W)]]];unfold YC in*;try(right;lia).
destruct(Items r In)as(_&Apart).
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;split;reflexivity. }
pose proof(Apart _ _ _ _ Own Seg)as Sa;unfold YU in Sa.
change(w2n(n2w 88:word 64))with 88 in Sa;destruct Sa as[Sa|Sa];[right|left];lia.
Qed.
  End QKo.
Module QOk.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaC QZ QT QU QQ Qg7 Qaix Qaj4 QaK QZt Qat Qau QaT Qx7 Qae Qa8 QcN Qad.
Open Scope N_scope.
Definition YOU {F}(s:state 64 F)hp row key:=YLp(Yq row)(array_order(table_arrays_at row)) (Yc5(table_arrays_at row))key hp(Yau row) \/YdaF s hp row key.
Theorem YeWV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec row hp key value ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->List.In spec(owner_rows owner) ->Yl s(owner_record owner bs tx msg)(record_offset spec)=Word(Yq row) ->YaR s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YOU s hp row key ->mapped s ->Ya s(strlit "t")(Yq row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq target=Yq row/\Yau target=Yau row/\YaR t stop target/\ R t/\forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros R owns Layout Member Field Linked Ptr Align Limit[Separated|Resident]Map T K V Run.
- exact(YdEo s t bs pl rows n bo arr tx log builder msg fence first owner spec row hp key value ret Layout Member Field Linked Ptr Align Limit Separated Map T K V Run).
- destruct(YdaU false s t bs pl rows n bo arr tx log builder msg fence first owner spec row hp key value ret Layout Member Field Linked Ptr Align Limit Resident Map T K V Run)as(stop&target&Next&Span&_&Address&Size&New&Tables&Keep).
exists stop,target;exact(conj Next(conj Span(conj Address(conj Size(conj New(conj Tables Keep)))))).
Qed.
End QOk.
Module Q67.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QJ Qil Qbu QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbZ Qek Qao Qap Qaz Qqm Qab6 QcN Qfk QmE Qau Qbi Qab Qabs QHl Qat Qa8 Qaa.
Definition YeWW(m:Yxn)child:=52+8268*Yd4c m child 168 264+19788*Yd4c m child 176 272.
Theorem YeWX {F}(s t:state 64 F)child hp account storage ret k:mapped s ->Ya s(strlit "child")child ->w2n hp<=w2n child ->w2n child+280<=dimword 64 ->Yq account=Y8(memory s)child 168 ->Yq storage=Y8(memory s)child 176 ->Yau account=20 ->Yau storage=52 ->YaR s hp account ->YaR s hp storage ->Yav(YV storage)account ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_rollback_child_access)s=Some k ->k<=YeWW(memory s)child/\YaR t hp account/\YaR t hp storage/\YvZ(fun addr=>YE2 account addr \/YE2 storage addr)(memory s)(memory t).
Proof.
intros M Ch Floor Room Ac St A20 S52 AR SR Away Run W.
destruct(YaaY(YWp 168 264)_ s t ret k(Ynh(YWp 168 264)eq_refl)Run W)as(mid&j&h&A&J&Rest&H& ->).
destruct(YaaY(YWp 176 272)_ mid t ret h(Ynh(YWp 176 272)eq_refl)Rest H)as(last&l&i&B&L&End&I& ->).
destruct(Yd63 s mid child 168 264 hp account 8234 j M Ch Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc&AM&Write&AC).
pose proof(proj1(evaluate_invariants _ _ _ _ A))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))as Byte.
pose proof(Yd5l s mid hp account storage SR Away Dom Byte Write)as SM.
assert(Child:Ya mid(strlit "child")child)by(unfold Ya;rewrite Loc;exact Ch).
assert(High:forall a,w2n hp<=w2n a ->memory mid a=memory s a).
{ intros a Above;apply Write;intros(b&len&Seg&Lo&Hi);destruct AR as((Base&Width&Wide&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);lia. }
assert(Slots:forall f,f=176 \/f=272 ->Y8(memory mid)child f=Y8(memory s)child f).
{ intros f Fld;unfold Y8;rewrite High;[reflexivity|rewrite Yo by(destruct Fld as[->| ->];lia);lia]. }
assert(StM:Yq storage=Y8(memory mid)child 176)by(rewrite Slots by auto;exact St).
destruct(Yd63 mid last child 176 272 hp storage 19754 l(YI _ _ _ _ A M)Child StM SM ltac:(rewrite S52;reflexivity)ltac:(rewrite S52;vm_compute;reflexivity)B L)as(_&SL&Write2&SC).
assert(Count:Y8(memory mid)(Yq storage)24=Y8(memory s)(Yq storage)24).
{ unfold Y8;f_equal;apply Write;apply(Yd3U account(Yq storage)88).
- intros c n d len[-> ->]Seg;apply(Away _ _ _ _(or_introl(conj eq_refl eq_refl))Seg).
- destruct SR as((_&_&_&_&_&_&_&_&pos&next&live&free&Layout&_) &_).
destruct Layout as((Lo&NR&OR) &_);unfold YC;rewrite Yo by(pose proof(w2n_lt(array_nodes(table_arrays_at storage)));lia);lia. }
assert(Delta:Yd4c(memory mid)child 176 272=Yd4c(memory s)child 176 272).
{ unfold Yd4c;rewrite<-StM,<-St,Count,Slots by auto;reflexivity. }
pose proof(Yd5l mid last hp storage account AM(YCN _ _ Away)(proj1(evaluate_invariants _ _ _ _ B))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B))))Write2)as AL.
rewrite YaS in I;injection I as<-.
split.
- change(1+(j+(1+(l+2)))<=YeWW(memory s)child);unfold YeWW;rewrite Delta in SC;lia.
- rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate].
split;[apply(Yij last _ hp account);[reflexivity|reflexivity|reflexivity|exact AL]|split;[apply(Yij last _ hp storage);[reflexivity|reflexivity|reflexivity|exact SL]|intros addr Outside;change(memory last addr=memory s addr);rewrite Write2 by tauto;apply Write;tauto]].
Qed.
End Q67.
Module Qayz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QQ QaR Qap Qaz QfR Qqm QJ.
Import QQT QaaT QaaU QaJt Qta QZ Qbu QbZ.
Definition YeWY(m:YED)child YvI saved_slot passes depth owned:=let tab:=Y8 m child YvI in let saved:=Y8 m child saved_slot in framed_rollback_run passes depth m tab saved owned.
Theorem YeWZ {F}(s t:state 64 F)child ti ni passes depth owned:mapped s ->Ya s(strlit "child")child ->YeWY(memory s)child ti ni passes depth owned=true ->evaluate(YWp ti ni,s)=(None,t) ->locals t=locals s/\(forall cell,owned cell=false ->memory t cell=memory s cell) /\ exists k,source_work YE(YWp ti ni)s=Some k/\ k<=9+YcCE passes.
Proof.
intros Map Child Checked E;pose proof(proj1 Map)as C.
set(tab:=Y8(memory s)child ti);set(saved:=Y8(memory s)child ni).
assert(T:Yl s child ti=Word tab)by apply loaded_word.
assert(N:Yl s child ni=Word saved)by apply loaded_word.
unfold YWp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;try discriminate E.
cbn[extra.OPT_MMAP]in A.
destruct(eval s(YlC ti))as[table_value|]eqn:Tv in A;try discriminate A.
destruct(eval s(YlC ni))as[saved_value|]eqn:Nv in A;try discriminate A;injection A as<-.
assert(get:forall i w v,Yl s child i=panSem.Word w ->eval s(YlC i)=Some v ->v=ValWord w).
{ intros i w v Cell Read;change(eval s(panLang.Load One(QU.increment(strlit "child") (n2w i)))=Some v)in Read;cbn[eval]in Read;rewrite(Ybg s _ _(n2w i)Child)in Read.
cbn[ValWord is_wf_shape mem_load mem_load_f]in Read;destruct(classical_dec _)in Read;try discriminate Read.
unfold Yl in Cell;rewrite Cell in Read;injection Read as<-;reflexivity. }
pose proof(get _ _ _ T Tv)as ->;pose proof(get _ _ _ N Nv)as ->.
assert(Fn:FLOOKUP Yi(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(Yh guestFn_htab_truncate,One)))by(vm_compute;reflexivity).
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;try discriminate E.
pose proof L as Lookup;unfold lookup_code in Lookup;rewrite C,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(clock s=?0)eqn:Clock in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st)in E end.
lazymatch type of E with context[evaluate(?p,entry)]=>destruct(evaluate(p,entry))as[[r|]u]eqn:B in E end;try discriminate E.
destruct r;try discriminate E;destruct(negb _)in E;try discriminate E;injection E as<-.
destruct(YaC YE(Yh guestFn_htab_truncate)entry)as(k&Work).
destruct(Yd1b entry u tab saved passes depth owned v k Map eq_refl eq_refl Checked B Work)as(Paid&Frame).
split;[reflexivity|split;[exact Frame|exists(9+k);split;[|lia]]].
rewrite YaS;unfold YWp;cbn[work_layer];unfold YgT;cbn[extra.OPT_MMAP];rewrite Tv,Nv;cbn[option.OPTION_BIND Basics.compose];rewrite L,Clock;fold entry;rewrite B.
change(YiK 9(YnW(source_work YE(Yh guestFn_htab_truncate)entry)(Some 0))=Some(9+k)).
rewrite Work;change(Some(9+(k+0))=Some(9+k));rewrite N.add_0_r;reflexivity.
Qed.
End Qayz.
Module Qaz0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QQ QaR Qap Qaz QfR Qqm QJ.
Import QQT QaaT QaA QaJt Qbu QbZ Qayz.
Definition YeWa a b:=22+YcCE a+YcCE b.
Lemma YeWb {F}(s u:state 64 F)p q a b:evaluate(p,s)=(None,u) ->source_work YE p s=Some a ->source_work YE q u=Some b ->source_work YE(Seq p q)s=Some(1+(a+b)).
Proof. intros Run A B;rewrite YaS;cbn[work_layer];rewrite Run,<-!YaS,A,B;reflexivity. Qed.
Theorem YeWc {F}(s t:state 64 F)child a da b db account storage ret:mapped s ->Ya s(strlit "child")child ->YeWY(memory s)child 168 264 a da account=true -> (forall m:YED,(forall cell,account cell=false ->m cell=memory s cell) ->YeWY m child 176 272 b db storage=true) ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) -> (exists k,source_work YE(Yh guestFn_rollback_child_access)s=Some k/\ k<=YeWa a b) /\ forall cell,account cell=false ->storage cell=false ->memory t cell=memory s cell.
Proof.
intros Map Ch A B E;set(tail:=Seq(YWp 176 272)(panLang.Return(panLang.Const(n2w 0)))).
destruct(YdA(YWp 168 264)tail s t ret(Ynh(YWp 168 264)eq_refl)E)as(u&Acc&Next).
destruct(YeWZ s u child 168 264 a da account Map Ch A Acc)as(Loc&Frame&k1&W1&P1).
assert(Ch':Ya u(strlit "child")child)by(unfold Ya;rewrite Loc;exact Ch).
destruct(YdA(YWp 176 272)(panLang.Return(panLang.Const(n2w 0)))u t ret(Ynh(YWp 176 272)eq_refl)Next)as(v&Stor&End).
destruct(YeWZ u v child 176 272 b db storage(YI _ _ _ _ Acc Map)Ch' (B _ Frame)Stor)as(_&Frame' &k2&W2&P2).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
split.
- exists(1+(k1+(1+(k2+2))));split.
+change(source_work YE(Seq(YWp 168 264)tail)s=Some(1+(k1+(1+(k2+2)))));apply(YeWb s u _ _ _ _ Acc W1).
apply(YeWb u v _ _ _ _ Stor W2);rewrite YaS;reflexivity.
+unfold YeWa;lia.
- intros cell Ac St;change(memory v cell=memory s cell);rewrite Frame' by exact St;exact(Frame cell Ac).
Qed.
Lemma YeWd m child account:let tab:=Y8 m child 176 in let saved:=Y8 m child 272 in account(child+n2w 176)%w=false ->account(child+n2w 272)%w=false ->account(tab+n2w 24)%w=false ->w2n(Y8 m tab 24)<=w2n saved ->forall m':YED,(forall cell,account cell=false ->m' cell=m cell) ->YeWY m' child 176 272 O O(fun _=>false)=true.
Proof.
intros tab saved AT AS AC Range other Frame;unfold YeWY;cbn[framed_rollback_run].
assert(T:Y8 other child 176=tab)by(unfold tab,Y8;rewrite Frame by exact AT;reflexivity).
assert(Sv:Y8 other child 272=saved)by(unfold saved,Y8;rewrite Frame by exact AS;reflexivity).
assert(C:Y8 other tab 24=Y8 m tab 24)by(unfold Y8;rewrite Frame by exact AC;reflexivity).
rewrite T,Sv,C;apply N.leb_le in Range;rewrite Range;reflexivity.
Qed.
End Qaz0.
Module QCc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QQ QaR Qap Qaz QfR Qqm QJ.
Import QQT QaaT QZ Qbu QbZ Qayz Qaz0 Qa2 QuO.
Definition YJx(m:YED)child ti ni:=w2n(Y8 m(Y8 m child ti)24)<=w2n(Y8 m child ni).
Lemma YeWe m child ti ni:YJx m child ti ni ->YeWY m child ti ni O O(fun _=>false)=true.
Proof.
unfold YJx,YeWY;cbn[framed_rollback_run].
intro H;apply N.leb_le in H;now rewrite H.
Qed.
Lemma YeWf {F}(s t:state 64 F)r key:code s=Yi ->evaluate(Yiw,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
apply(YbN key _(YbK key 12)Yiw).
vm_compute;reflexivity.
Qed.
Theorem YeWg {F}(s t:state 64 F)child ret:mapped s ->Ya s(strlit "child")child ->YJx(memory s)child 168 264 ->YJx(memory s)child 176 272 ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) -> (exists k,source_work YE(Yh guestFn_rollback_child_access)s=Some k/\ k<=52) /\ (forall cell,memory t cell=memory s cell).
Proof.
intros M Ch Ac St E.
destruct(YeWc s t child O O O O(fun _=>false)(fun _=>false)ret M Ch(YeWe _ _ _ _ Ac) (YeWd _ _(fun _=>false)eq_refl eq_refl eq_refl St)E)as(Work&Frame).
split;[exact Work|intro cell;exact(Frame cell eq_refl eq_refl)].
Qed.
Import Qlk.
Theorem YeWh {F}(s t:state 64 F)child k:mapped s ->Ya s(strlit "child")child ->YJx(memory s)child 168 264 ->YJx(memory s)child 176 272 ->evaluate(Yiw,s)=(None,t) ->source_work YE Yiw s=Some k ->k<=54/\ (forall cell,memory t cell=memory s cell) /\ (forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ch Ac St E W.
destruct(YBE _ _ _ _ _ E W)as(vs&body&ls&sh&rv&z&j&A&L&Run&J& -> & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YeWg entry z child rv M eq_refl Ac St Run)as((g&G&Bound) &Frame)end.
lazymatch type of G with ?expr=Some g=>change(expr=Some j)in J end;rewrite J in G;injection G as<-.
split;[change(2+j<=54);lia|split;[exact Frame|intro key;exact(YeWf _ _ _ key(proj1 M)E)]].
Qed.
Import QqO QjZ QaG Qmk.
Theorem YeWi {F}(s t:state 64 F)child ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YJx(memory s)child 168 264 ->YJx(memory s)child 176 272 ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yiw,s)=(None,t) ->Yew t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch Ac St((Ev&Cur& (empty&Empty) &base&sp&cap&fp&top&A&B&C&Height&Cap&Floor&Roof&Top&Fp&Low&Ord&High) &Ix)E.
destruct(YaC YE Yiw s)as(k&W).
destruct(YeWh s t child k M Ch Ac St E W)as(_&Cells&Keys).
split.
- split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;unfold Yl in*;rewrite !Cells,!Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
apply(YUn s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);auto.
Qed.
End QCc.
Module Qaz1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QJ Qbu QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbZ Qlk Qao Qap Qaz Qqm QcN QmE Qau Qbi Qab Qa8 Q67 QuO.
Import finite_map.
Lemma YeWj {F}(s t:state 64 F)child hp account storage k:mapped s ->Ya s(strlit "child")child ->w2n hp<=w2n child ->w2n child+280<=dimword 64 ->Yq account=Y8(memory s)child 168 ->Yq storage=Y8(memory s)child 176 ->Yau account=20 ->Yau storage=52 ->YaR s hp account ->YaR s hp storage ->Yav(YV storage)account ->evaluate(Yiw,s)=(None,t) ->source_work YE Yiw s=Some k ->k<=2+YeWW(memory s)child/\YaR t hp account/\YaR t hp storage/\ YvZ(fun a=>YE2 account a \/YE2 storage a)(memory s)(memory t).
Proof.
intros M Ch Floor Room Ac St A20 S52 AR SR Away E W.
destruct(YBE _ _ _ _ _ E W)as(vs&body&ls&sh&rv&z&j&A&L&Run&J& -> & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YeWX en z child hp account storage rv j M eq_refl Floor Room Ac St A20 S52(Yij s en hp account eq_refl eq_refl eq_refl AR) (Yij s en hp storage eq_refl eq_refl eq_refl SR)Away Run J)as(Price&AT&ST&Write)end.
change(j<=YeWW(memory s)child)in Price.
split;[change(2+j<=2+YeWW(memory s)child);lia|].
split;[apply(Yij z _ hp _);[reflexivity|reflexivity|reflexivity|exact AT]|split;[apply(Yij z _ hp _);[reflexivity|reflexivity|reflexivity|exact ST]|exact Write]].
Qed.
Lemma YeWk {F}(s:state 64 F)hp row:YaR s hp row ->forall a,YE2 row a ->w2n a+8<=w2n hp.
Proof.
intros((Base&Width&Wide&Rep) &_)a(b&len&Seg&Lo&Hi).
destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Bound);lia.
Qed.
End Qaz1.
Module Qaz2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import QmE QaK QoL QaP QHl QcN.
Lemma YeWl rows r q:List.NoDup(map Yq rows) ->List.In r rows ->List.In q rows ->r<>q ->Yq r<>Yq q.
Proof.
induction rows as[|x xs IH];intros Unique R Q Ne Eq;[contradiction|].
inversion Unique as[|? ? Fresh Tail];subst.
destruct R as[<-|R],Q as[Q|Q].
- congruence.
- apply Fresh;rewrite Eq;now apply in_map.
- subst q;apply Fresh;rewrite<-Eq;now apply in_map.
- exact(IH Tail R Q Ne Eq).
Qed.
Theorem YeWm {F}(s t:state 64 F)hp owns rows account storage:Ydd s hp owns rows ->List.NoDup(map Yq rows) ->List.In account rows ->List.In storage rows ->memaddrs t=memaddrs s ->be t=be s ->YvZ(fun a=>YE2 account a \/YE2 storage a)(memory s)(memory t) ->YaR t hp account ->YaR t hp storage ->Ydd t hp owns rows/\forall b n a,owns b n ->YC b n a ->memory t a=memory s a.
Proof.
intros(Ready&Pairs)Unique A S Dom Byte Write AT ST.
assert(Outside:forall r q,List.In r rows ->List.In q rows ->r<>q ->forall b n addr,YV q b n ->YC b n addr ->~YE2 r addr).
{ intros r q R Q Diff b n addr Seg Cell;apply(Yd3U r b n addr);[|exact Cell].
intros c k d l[-> ->]D;exact(Pairs r q R Q(YeWl rows r q Unique R Q Diff)b n d l Seg D). }
split.
- split;[|exact Pairs];intros q Q;destruct(Ready q Q)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
destruct(classical_dec(q=account))as[->|NA];[exact(proj1 AT)|].
destruct(classical_dec(q=storage))as[->|NS];[exact(proj1 ST)|].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yma s t hp hp _ _ _(table_lanes q)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros b n a Seg Cell;apply Write;intros[W|W];[exact(Outside account q A Q ltac:(congruence)b n a Seg Cell W)|exact(Outside storage q S Q ltac:(congruence)b n a Seg Cell W)].
- intros b n a Owned Cell;apply Write;intros[W|W].
+revert W;apply(Yd3U account b n a);[intros c k d l[-> ->]D;exact(proj2(Ready account A)b n d l Owned D)|exact Cell].
+revert W;apply(Yd3U storage b n a);[intros c k d l[-> ->]D;exact(proj2(Ready storage S)b n d l Owned D)|exact Cell].
Qed.
End Qaz2.
Module Qaz3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau QbC Qa8 QcN QaC Q8z QtD Qg2 QTC Qbh Q7s QaK QakE Qakf Qbs QeG QaP Qdi Qbl QmE Qaki Qaz2 QHl.
Lemma YeWn(cold warm:list table_instance)r q:List.NoDup(map Yq(cold++warm)) ->List.In r cold ->List.In q warm ->Yq r<>Yq q.
Proof.
induction cold as[|x xs IH];intros ND R Q Eq;[contradiction|].
inversion ND as[|? ? Fresh Tail];subst.
destruct R as[<-|R];[apply Fresh;rewrite Eq;apply in_map;apply in_or_app;auto|exact(IH Tail R Q Eq)].
Qed.
Definition YHs {F}(s:state 64 F)(bs tx msg fence first hp:word 64)old fresh warm(owns:word 64->N->Prop):=Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ List.Forall2(YaV s msg)message_access_rows warm/\ Ydd s hp owns((old++fresh)++warm) /\List.NoDup(map Yq((old++fresh)++warm)) /\ forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Theorem YeWo {F}(s t:state 64 F)bs tx msg fence first hp old fresh account storage owns:YHs s bs tx msg fence first hp old fresh[account;storage]owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) -> (forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->YvZ(fun a=>YE2 account a \/YE2 storage a)(memory s)(memory t) ->YaR t hp account ->YaR t hp storage ->YHs t bs tx msg fence first hp old fresh[account;storage]owns/\ (forall a,YiJ bs tx msg(old++fresh)a ->memory t a=memory s a).
Proof.
intros(H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)BsR TxR MsgR Keys Dom Byte Writes AT ST.
assert(A:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;now left).
assert(S:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;right;now left).
destruct(YeWm s t hp owns _ account storage Group Unique A S Dom Byte Writes AT ST)as(Kept&W).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Keys;exact H).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:YoL s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
split.
- split;[exact Ptr|split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]]].
split;[rewrite(Keys(strlit "bs"));exact Bs|split;[rewrite(Keys(strlit "ts"));exact Ts|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros row0 InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros row0 InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
*split.
-- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros row0[<-|[<-|[]]];vm_compute;discriminate.
-- exact(conj Kept(conj Unique Bounds)).
- intros a[B|[T|[Msg|(q&b&len&Q&Seg&Cell)]]].
+exact(proj2 Bframe a B).
+exact(proj2 Tframe a T).
+exact(proj2 Mframe a Msg).
+assert(I:List.In q((old++fresh)++[account;storage]))by(apply in_or_app;auto).
assert(Sep:forall r,List.In r[account;storage] ->~YE2 r a).
{ intros r R;apply(Yd3U r b len a);[|exact Cell].
intros c k d l[-> ->]D;apply(proj2 Group r q);try assumption.
- apply in_or_app;auto.
- intros Eq;exact(YeWn _ _ q r Unique Q R(eq_sym Eq)).
}
apply Writes;intros[In|In];[exact(Sep account(or_introl eq_refl)In)|exact(Sep storage(or_intror(or_introl eq_refl))In)].
Qed.
Theorem YeWp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh[account;storage] -> (forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->YvZ(fun a=>YE2 account a \/YE2 storage a)(memory s)(memory t) ->YaR t hp account ->YaR t hp storage ->Yg0 t bs pl rows n bo arr tx log builder msg fence first hp old fresh[account;storage] /\ (forall a,YiJ bs tx msg(old++fresh)a ->memory t a=memory s a).
Proof.
intros Layout;refine(YeWo s t bs tx msg fence first hp old fresh account storage(YS bs pl rows n bo arr tx log builder fence first)Layout _ _ _).
- left;left;left;auto.
- left;right;auto.
- right;auto.
Qed.
End Qaz3.
Module QDX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau Qa8 QcN QaC Q8z QtD Qg2 QTC Qbh Q7s QaK Qaje Qbu QakE Qakf Qbs QqO QaG QaP Qat Qaki Qaz1 Qjm Qb0 QCc QuO Q67 Qaz Qap Qcn Qao Qaz3 QUD Qcy.
Lemma YV8 {F}(s:state 64 F)hp floor child msg old fresh warm account storage owns:List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns((old++fresh)++warm) ->Yfs s floor child account storage ->Ybh s child msg ->warm=[account;storage] /\YaR s hp account/\YaR s hp storage.
Proof.
intros Warm Group(Ac&St&_&_&AR&SR&_) (A&S).
unfold message_access_rows in Warm;inversion Warm as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &_);change(Yl s msg 152=Word(Yq a))in WordA.
destruct BindB as((_&WordB) &_);change(Yl s msg 160=Word(Yq b))in WordB.
assert(AddrA:Yq account=Yq a)by(rewrite Ac,A;change(theWord(Yl s msg 152)=Yq a);now rewrite WordA).
assert(AddrB:Yq storage=Yq b)by(rewrite St,S;change(theWord(Yl s msg 160)=Yq b);now rewrite WordB).
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Ya9 s floor hp account a(proj1 AR)RA AddrA).
destruct(Ya9 s floor hp storage b(proj1 SR)RB AddrB).
exact(conj eq_refl(conj(conj RA(proj2 AR))(conj RB(proj2 SR)))).
Qed.
Theorem YeWq {F}(s t:state 64 F)child floor account storage k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:mapped s ->Ya s(strlit "child")child ->YH child ->Yfs s floor child account storage ->Ybh s child msg ->YYq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->evaluate(Yiw,s)=(None,t) ->source_work YE Yiw s=Some k ->k<=2+YeWW(memory s)child/\YYq t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ (forall addr,w2n hp<=w2n addr ->memory t addr=memory s addr).
Proof.
intros M Ch(Low&Roof&_)Access Links(Layout& ((_&Cache&Idx) &Order))E W.
pose proof Layout as(H&Al&Hi&_&_&_&Msg&Top&_&_&_&_&Warm&Gr&_).
destruct(YV8 s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> &AR&SR).
destruct Access as(A&B&A20&S52&_&_&Away&_).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(YeWj s t child hp account storage k M Ch ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)A B A20 S52 AR SR Away E W)as(Price&AT&ST&Write).
pose proof(fun key=>YeWf s t None key(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
destruct(YeWp s t bs pl rows n bo arr tx log builder msg fence first hp old fresh account storage Layout Keys Dom Byte Write AT ST)as(New&Keep).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Keys;exact H).
destruct(YdeV s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh[account;storage]Layout H Ptr(N.le_refl _)Cache Idx Dom Byte Keep)as(Ct&It).
assert(Slots:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Fit;unfold Y8;rewrite Keep;[reflexivity|right;right;left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
split;[exact Price|split].
- split;[exact New|split;[split;[exists hp,old,fresh,[account;storage];exact New|exact(conj Ct It)]|unfold ordered_message_handles in*;now rewrite !Slots by lia]].
- intros addr High;apply Write;intros[In|In];[apply(YeWk s hp account AR)in In|apply(YeWk s hp storage SR)in In];lia.
Qed.
Import QR7.
Theorem YeWr {F}(s t:state 64 F)child floor account storage parent previous bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH child ->YH parent ->Yfs s floor child account storage ->Ybh s child msg ->Yew s parent previous bs pl rows n bo arr tx log builder msg fence first ->Yzn s parent bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yiw,s)=(None,t) ->Yew t parent previous bs pl rows n bo arr tx log builder msg fence first/\Yzn t parent bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Ch Fc Fp Access Links(Stack&Handles)Valid E.
destruct(YaC YE Yiw s)as(k&W).
assert(Carry:forall hp old fresh warm,YYq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YYq t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\ Ya7 t parent previous/\forall i,i<=232 ->Yl t parent i=Yl s parent i).
{ intros hp old fresh warm L;destruct(YeWq s t child floor account storage k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Ch Fc Access Links L E W)as(_&New&Keep).
pose proof(proj1 L)as(_&_&Limit&_);change(w2n hp<=scratchStart)in Limit.
destruct Fp as(Low&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:forall i,i<=232 ->Yl t parent i=Yl s parent i).
{ intros i Small;unfold Yl;apply Keep;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact New|split;[|exact Fields]].
destruct Stack as(Ev&Cur& (e&Empty) &base&h&cap&fp&top&Facts).
pose proof(fun key=>YeWf s t None key(proj1 M)E)as Keys.
split;[unfold YF;now rewrite Keys|split;[now rewrite Keys|split;[exists e;now rewrite Keys|]]].
exists base,h,cap,fp,top;rewrite(Fields 8 ltac:(lia)),(Fields 16 ltac:(lia)),(Fields 232 ltac:(lia)),!Keys;exact Facts. }
destruct Valid as[Zero|(hp&old&fresh&warm&dst&cap&L&Dst&Cap&Fit&Away)].
- destruct(YB4 _ _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Carry _ _ _ _ L)as(New&St&Cells);split;[exact(conj St(proj2 New))|left;now rewrite(Cells 216 ltac:(lia))].
- destruct(Carry _ _ _ _ L)as(New&St&Cells);split;[exact(conj St(proj2 New))|right].
exists hp,old,fresh,warm,dst,cap;rewrite(Cells 144 ltac:(lia)),(Cells 216 ltac:(lia));exact(conj New(conj Dst(conj Cap(conj Fit Away)))).
Qed.
End QDX.
Module QOl.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QN QT Qa6 Qao Qbb Qgn Qab QCM.
Import Parameters.
Import Qwo Qa8.
Import alignment.
Import Qau QXJ Qg7 Qwo QcN QXS Qat Q25 Q80 Qbi Qabg.
Theorem YeWs {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yau r in let cap:=Yc5 a in YaR s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell.
Proof.
intros a tab size cap(Ready&Shape)Heap Limit M T K V Run cell High.
assert(Apart:YoM cell 8 tab(array_keys a)(array_nodes a)(array_order a)cap(Qau.table_stride r)).
{ apply(proj1(YfK(fun b n=>b=cell/\n=8)r));[|exact(conj eq_refl eq_refl)].
intros b n c w[-> ->]Seg;right;destruct Ready as(Base&Width&Wide&Contents);pose proof(YcI s hp _ _ _ _ Contents Base Wide c w Seg)as(_&_&End);lia. }
assert(Own:YC cell 8 cell)by(unfold YC;lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
- exact(Yd5X s t hp r _ ret Ready Empty M T V Run cell 8 cell Apart Own).
- destruct Ready as(Low&Width&Wide&Min&Ak&An&Ao&End&Rep).
destruct slots as[|i rest].
+destruct(Yd4i s r pos frontier live tag root Row)as(Fresh&rt&l&g& (Routed&Journal) &Bound).
destruct Row as(Lay&Head&Pool&Bal&Nx&_);change(0<w2n frontier<=cap)in Nx.
assert(Room:w2n pos<cap)by(unfold Yuk in Bal;assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite E in Bal;cbn[length]in Bal;lia).
pose proof Lay as((HR&NR&OR) &KL&KN&_);change(w2n(array_order a)+(cap+1)*8<=w2n hp)in End.
refine(YcPs s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qau.table_stride r)cap frontier(Word value)key ret _(proj1 Nx)ltac:(lia)ltac:(lia)_ Heap _ Limit M T V K Width Run cell High).
*split;[exact Fresh|exists rt,l,g;auto].
*change(1<=array_half a)in Min;unfold cap,Yc5;lia.
*change(w2n tab+88<=w2n hp);change(w2n tab+88<=w2n(array_nodes a))in HR;change(w2n(array_nodes a)+(cap+1)*32<=w2n(array_order a))in NR;lia.
+exact(Yd5b s t r pos frontier live tag i rest root(Word value)key ret Low An Pos Row M T V K Width Run cell 8 cell Apart Own).
Qed.
End QOl.
Module QH0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qec Qao QN QaA.
Open Scope N_scope.
Theorem YFJ {F}(s t:state 64 F)buf ret:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->ret=ValWord buf.
Proof.
intros Code Buf Fit Run.
pose proof(proj1(YjT s t buf ret Code Buf Fit Run))as Names.
change(evaluate(Seq Yabu(Seq Yabv Yabw),s)= (Some(panSem.Return ret),t))in Run.
destruct(YdA _ _ _ _ _(Ynh Yabu eq_refl)Run)as(u&First&Tail).
destruct(YdA _ _ _ _ _(Ynh Yabv eq_refl)Tail)as(v&Second&End).
unfold Yabw in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End.
destruct(FLOOKUP(globals v)(strlit "sk_buf"))as[value|]eqn:Read in End;[|discriminate End].
destruct(_<=?_)in End;[|discriminate End].
injection End as<- <-;change(globals v=globals s)in Names.
rewrite Names,Buf in Read;now injection Read.
Qed.
End QH0.
Module Qw5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qa2 QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qad.
Import Qaq Qa9.
Import Qbc Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb Qax SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QaA QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas Qay QKF Qby QEU QdB QDH Qat QaT Qau QLw QaM Qg4 QaX Qhf QbY Qa8 QLx QqP QKW QgY.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaB Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QsR QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qey Qj0.
Import QZ Qeg Qa2.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ Qaq QU QaK Qit Qad Qax Qbb Qec QbL Qbc QjN Qkm QeL Qey QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 QaA Qbb Qbc QHQ QEr.
Import QE9 QKo QJl QDD Qmx Qb0 Qbu Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas Qa9 Qby.
Open Scope N_scope.
Import QrE QOk QDX QIR QOl Qfk QH0 QEr QaA Qjm Qau Qbi Qbb QCO QcN Qat QxH Qab.
Local Opaque Yi guestAst evaluate.
Lemma YJ2:FLOOKUP Yi(strlit "is_warm_storage_key")=Some(params(strlit "is_warm_storage_key"),(Yh guestFn_is_warm_storage_key,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YCg:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YeWt {F}(s t:state 64 F)k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\code t=code s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as _<-;repeat split;reflexivity.
Qed.
  Theorem YLO {F}(c z:state 64 F)v kaddr:code c=Yi ->FLOOKUP(globals c)sk_key=Some(ValWord kaddr) ->w2n kaddr+52<=dimword 64 ->evaluate(Yh guestFn_is_warm_storage_key,c)=(Some(panSem.Return v),z) ->globals z=globals c/\memaddrs z=memaddrs c/\be z=be c/\code z=Yi/\ (forall a,w2n a+8<=w2n kaddr \/w2n kaddr+52<=w2n a ->memory z a=memory c a) /\ (forall bs pl rows n bo arr tx log builder msg fence first,kaddr=YD bs ->Yal bs tx ->Yam c bs pl rows n bo arr tx log builder msg fence first ->Yam z bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros C Sk Fit E;cbn[Yh guestFn_is_warm_storage_key body]in E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
unfold lookup_code in L1;rewrite C,YCg in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
destruct(YjT c1 z1 kaddr v1 C Sk Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs2&b2&ls2&rt2&v2&z2&u2&_&L2&Run2&Tail2& ->).
assert(C1':code(set_var(strlit "k")v1(set_locals(locals c)z1))=Yi)by exact C1.
rewrite C1' in L2.
pose proof(Yb3 8(strlit "htab_has")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 L2(set_locals ls2(dec_clock(set_var(strlit "k")v1(set_locals(locals c)z1))))z2 _ C1 Run2)as Data;injection Data as M2 G2.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2&_&B2&_).
destruct(YeWt _ _ _ _ Tail2)as(Mu&Gu&Du&Bu&Cu).
cbn[set_var set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
unfold YcU;cbn[set_locals globals memaddrs be code memory].
assert(Mz:forall a,w2n a+8<=w2n kaddr \/w2n kaddr+52<=w2n a ->memory u2 a=memory c a).
{ intros a Out;rewrite Mu,M2;exact(U1 a Out). }
split;[rewrite Gu,G2;exact G1|split;[rewrite Du,D2;exact D1|split;[rewrite Bu,B2;exact B1|split;[rewrite Cu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)C1)|split;[exact Mz|]]]]].
intros bs pl rows n bo arr tx log builder msg fence first ->Order Rc.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first v1 C Sk Order Rc1 Run1)as Rz1.
refine(Yha z1 _ _ _ _ _ _ _ _ _ _ _ _ _ Rz1 _ _ _ _).
- cbn[set_locals memory];rewrite Mu;exact M2.
- cbn[set_locals globals];rewrite Gu;exact G2.
- cbn[set_locals memaddrs];rewrite Du;exact D2.
- cbn[set_locals be];rewrite Bu;exact B2.
Qed.
Lemma seq_none {F}(s t:state 64 F)a b:evaluate(Seq a b,s)=(None,t) ->exists m,evaluate(a,s)=(None,m) /\evaluate(b,m)=(None,t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(a,s))as[[r|]m]eqn:Ea;[discriminate E|exists m;auto].
Qed.
Lemma if_none {F}(s t:state 64 F)g a b:evaluate(If g a b,s)=(None,t) ->evaluate(a,s)=(None,t) \/evaluate(b,s)=(None,t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _);auto.
Qed.
Lemma YeWu:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yw2:FLOOKUP Yi(strlit "warm_storage_key")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_warm_storage_key,One)).
Proof. vm_compute;reflexivity. Qed.
Example sk_setter_check:call_global_check sk_key(preserves_key sk_key 8)(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma seq_call_ret {F}(s t:state 64 F)f args q v:evaluate(Seq(panLang.Call(Some(None,None))f args)q,s)=(Some(panSem.Return v),t) ->exists m,evaluate(panLang.Call(Some(None,None))f args,s)=(None,m) /\evaluate(q,m)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(None,None))f args,s))as[[r|]m]eqn:Ea.
- injection E as ->_;destruct(YbM _ _ s m _ Ea Logic.I)as(_&_&_&_&_&_&_&_&_&Q&_);discriminate Q.
- exists m;auto.
Qed.
Lemma YeWv {F}(s t:state 64 F)w v:evaluate(panLang.Return(Const w),s)=(Some(panSem.Return v),t) ->memory t=memory s/\globals t=globals s/\memaddrs t=memaddrs s/\be t=be s/\code t=code s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E.
injection E as _<-;repeat split;reflexivity.
Qed.
Lemma YeWw {F}(u:state 64 F)ev kv vs p ls rt:code u=Yi ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals u)(strlit "k")=Some(ValWord kv) ->extra.OPT_MMAP(eval u)[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 176)]);Var Local(strlit "k");Const(n2w 1)]=Some vs ->lookup_code(code u)(strlit "htab_set")vs=Some(p,(ls,rt)) ->exists tab,p=Yh guestFn_htab_set/\Yl u ev 176=Word tab/\ Ya(set_locals ls(dec_clock u))(strlit "t")tab/\Ya(set_locals ls(dec_clock u))(strlit "key")kv/\ Ya(set_locals ls(dec_clock u))(strlit "value")(n2w 1).
Proof.
intros C Ev Kl Args Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval u(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 176)])))as[v0|]eqn:E0;[|discriminate Args].
destruct(ld1 u _ v0 E0)as(ad&A& ->).
cbn[eval extra.OPT_MMAP]in A;rewrite Ev in A;cbn in A;injection A as<-.
cbn[eval extra.OPT_MMAP]in Args;rewrite Kl in Args;cbn in Args;injection Args as<-.
assert(Ad:(ev+(n2w 176+n2w 0))%w=(ev+n2w 176)%w)by(rewrite(proj1 WORD_ADD_0);reflexivity).
rewrite Ad in Lk.
destruct(memory u(ev+n2w 176)%w)as[tw]eqn:Mt.
unfold lookup_code in Lk;rewrite C,YeWu in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
exists tw;split;[reflexivity|split;[unfold Yl;exact Mt|]].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];split;[|split];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x/\Yam x bs pl rows n bo arr tx log builder msg fence first/\ (FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) /\Ybh x ev msg.
Hypotheses(M:mapped h)(Rh:Yam h bs pl rows n bo arr tx log builder msg fence first) (Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:YH ev)(Links:Ybh h ev msg) (Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs) (Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)))(Order:Yal bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):Ybh x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->Ybh y ev msg.
Proof.
intros(L1&L2)K;unfold Ybh,Y8 in*.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)), (K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
  Lemma link_bounds a:link_cell a ->w2n tx<=w2n a/\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite YGa in Hy.
intros[->|[->|[->| ->]]];rewrite Yo by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):Yam x bs pl rows n bo arr tx log builder msg fence first ->rfq x bs pl rows n bo arr tx log builder msg fence first(YCL ev kb).
Proof. intros Rx;exact(YRO x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(YRN x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(YRM x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
  Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=Yi ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x -> (forall a,~W a ->memory t a=memory x a) ->(forall a,YCL ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx&Rx&Gx&Lx)C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(YeVc x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.
Lemma ev_off a k:k<=184 ->(YCL ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc]N1 N2 Q;subst a.
- destruct S as(S&_);pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite Yo in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_&B);rewrite Yo in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
  Definition cold(x:state 64 F):=exists fl a b,Yfs x fl ev a b/\w2n fl<=w2n Yy/\ Yav(fun c l=>c=kb/\l=32)a/\Yav(fun c l=>c=kb/\l=32)b/\ w2n(YD bs)+59<=w2n(Y8(memory x)ev 176).
Lemma ev_high k:k<=184 ->w2n Yy<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(YtQ ev Fr)as(EvHi&EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite YGa,Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) -> (forall a,link_cell a ->~W a) ->(forall a,W a ->w2n Yy<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl&a&b& (Pa&Pb&Wa&Wb&Ra&Rb&Ap&Ca&Cb) &Fl&Ka&Kb2&Kk)D B Keep Lw Ww.
assert(L168:Y8(memory t)ev 168=Y8(memory x)ev 168)by(unfold Y8;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:Y8(memory t)ev 176=Y8(memory x)ev 176)by(unfold Y8;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,YaR x fl r ->Yav(fun c l=>c=kb/\l=32)r ->YaR t fl r).
{ intros r Row Sep;pose proof Row as((Base&Width&Wide&Contents) &_).
apply(YeU x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(YcI x fl _ _ _ _ Contents Base Wide base len Seg)as(_&_&End).
unfold YC,YU in*;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|split;[exact Kb2|rewrite L176;exact Kk]]].
Qed.
  Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z.
Proof.
intros(Mx&Rx&Gx&Lx)(fl&a&b&Car&_&_&_&Older)E.
pose proof(proj1 Mx)as C.
pose proof Car as(_&Pb0&_&Wb0&_);rewrite<-Pb0 in Older.
destruct(YbM _ _ x z None E Logic.I)as(vs&p&ls&rt&v&u&_&Lk&Run&_& ->).
unfold lookup_code in Lk;rewrite C,Yw2 in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in*.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCg in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact(proj2 Gx).
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yha x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBf c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi2 x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWw x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y9c x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yha z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_).
destruct(YV8 e hp fl ev msg old fresh warm a b _ Wm Gr(Yi2 z1 e fl ev a b eq_refl Car1)Lz1)as(_&_&Tb2).
assert(Key:YOU e hp b(YD bs)).
{ left;left;left;rewrite Wb0;lia. }
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
destruct(YeWV e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(YD bs)(n2w 1)v2 Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as(stop&target&_&_&_&_&_&Ru2&Keep).
pose proof(YeWs e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(YpX e u2 hp v2 Me Hp Al Lim Run2)as(Keys&_).
pose proof(YbN sk_key _(YbK sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2&_&B2&_).
assert(C2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(YeWv _ _ _ _ Er)as(Mu&Gu&Du&Bu&Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq&oq&fq&wq&Hq&_&LimH&_&_&FM&MF&FH&_).
pose proof(YtQ ev Fr)as(EvHi&EvLo).
unfold YcU;cbn[set_locals].
match goal with|- sinv ?zz=>assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;set(zv:=zz)in*end.
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(Yha u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(YD bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+apply High;exact(ev_high 168 ltac:(lia)).
+apply High;exact(ev_high 176 ltac:(lia)).
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YC;rewrite YGa in LimH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YC;rewrite YGa in LimH;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
  Theorem sload_calls(y:state 64 F)(q:prog 64)g args:lreach(Yh guestFn_op_sload)h q y ->YN q g args ->g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0&_&_&_&Py&_&Hy&BsTx&TxF&FM&MF&FH&_).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[Yh guestFn_op_sload body]in L.
apply Ygc in L;destruct L as[[E0 _]|(b1&ls1&rt1&v1&z1&En1&Run1&_&_&L)];[snc E0 Hc Hg|].
destruct(YeVf h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1&D1&B1&C1&M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply YmG in L;destruct L as[[E0 _]|(v2&Ev2&_&L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as<-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl&a&b&Car&Rest);exists fl,a,b;exact(conj(Yi2 x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma&Ra&Ga&La);split;[exact Ma|split;[exact(Yha x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply YeE in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg|].
destruct(YeVh x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3&D3&B3&C3&L3&M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_&Sa)Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T&_);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T&_);lia.
- intros a Wa;right;exact Wa. }
apply YmG in L;destruct L as[[E0 _]|(v4&_&_&L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl&a&b&Car&Rest);exists fl,a,b;exact(conj(Yi2 x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma&Ra&Ga&La);split;[exact Ma|split;[exact(Yha x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply Ygc in L;destruct L as[[E0 _]|(b5&ls5&rt5&v5&z5&En5&Run5&_&_&L)];[snc E0 Hc Hg|].
assert(C4:code x4=Yi)by exact(proj1(proj1 S4)).
pose proof(QgY.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 YJ2)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(YD bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(YD bs)));destruct S4 as(_&_&Ga&_);exact(proj2 Ga). }
destruct(YLO(set_locals ls5(dec_clock x4))z5 v5(YD bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5&D5&B5&C5&M5&R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(S5:sinv x5).
{ destruct S4 as(Ma&Ra&Ga&La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(Yha z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order(Yha x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(YD bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T&_);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma&Ra&Ga&La);destruct Q4 as(fl&a&b&Car&Fl&Ka&Kb2&Kk).
destruct(YdBf(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b(Yha x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl) (Yi2 x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5&_).
assert(L176:Y8(memory z5)ev 176=Y8(memory x4)ev 176).
{ unfold Y8;f_equal;apply M5;right;destruct(link_bounds(ev+n2w 176)%w ltac:(right;left;reflexivity))as(T&_);destruct Order;lia. }
exists fl,a,b;split;[exact(Yi2 z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|split;[exact Kb2|change(w2n(YD bs)+59<=w2n(Y8(memory z5)ev 176));rewrite L176;exact Kk]]]. }
apply YeE in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[snc E0 Hc Hg| |].
{ apply YE3 in L;destruct L as[[E0 _]|(w&_&L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg.
- apply YeE in L;destruct L as[[E0 _]|[L|(x7&E7&L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0&_);snc E0 Hc Hg|].
destruct(YeVd x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))E7)as(G7&D7&B7&C7&_&M7).
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+intros a Na;apply M7;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(YeVd x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))E)as(G6&D6&B6&C6&_&M6).
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+intros a Na;apply M6;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m&Em&Ew).
destruct(YeVd x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_&_&Ga&_);exact(proj1 Ga))Em)as(Gm&Dm&Bm&Cm&_&Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
apply(wsk_sinv m x6);[|exact Qm|exact Ew].
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+intros a Na;apply Mm;intro Q;apply Na;auto.
+intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
apply Ygc in L;destruct L as[[E0 ->]|(b8&ls8&rt8&v8&z8&_&_&_&_&L)];[exact S6|].
exfalso;destruct Hg as[->| ->];refine(YkU _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
  End Sload.
End Qw5.
Module QRu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qau Qbb QCO Qab.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Local Opaque Yi guestAst evaluate.
  Definition targ(q:prog 64):bool:=match q with panLang.Call _ _(Var Local k::_)=>bool_decide(k=strlit "t") |_=>false end.
          End QRu.
Module QRz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qaq Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qau Qbb QCO Qab.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QjN QCF SiteTracker.
Local Opaque Yi guestAst evaluate.
Lemma YeWx {F} ex(e:state 64 F)q y:lreach(panLang.Return ex)e q y ->q=panLang.Return ex.
Proof. induction 1 as[|p s q u R IH C];[reflexivity|subst;inversion C]. Qed.
Ltac nocall E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;destruct Hc.
  Lemma restore_shape:Yh guestFn_state_restore=Seq(While(Cmp asm.Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))journal_body)(panLang.Return(Const(n2w 0))).
Proof. vm_compute;reflexivity. Qed.
  End QRz.
Module Qu3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO Qat.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab Qit QeG QB7 QmE QrE Qpt Qau QaC QaK Qbi QaP.
Local Opaque Yi guestAst evaluate.
  Definition YHp(owns:word 64->N->Prop)(items:list table_instance)(b:word 64)(n:N):=owns b n \/exists m,List.In m items/\YV m b n.
Lemma YeWy {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->YiJ bs tx msg((old++fresh)++warm)a ->exists b len,YHp(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm)b len/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\YC b len a.
Proof.
intros Lay Cell;pose proof Lay as(_&_&_&_&_&FM&MF&_&_&_&_&_&_&Gr&_&Bounds).
destruct Cell as[Cb|[Ct|[Cm|(m&b&len&Im&Sg&Cc)]]].
- assert(O:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;split;reflexivity).
destruct(Bounds _ _ O)as(L&N&E);exists bs,80;exact(conj(or_introl O)(conj L(conj N(conj E Cb)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
destruct(Bounds _ _ O)as(L&N&E);exists tx,72;exact(conj(or_introl O)(conj L(conj N(conj E Ct)))).
- assert(O:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(Bounds _ _ O)as(L&N&E);exists fence,(w2n first-w2n fence);split;[exact(or_introl O)|split;[exact L|split;[exact N|split;[exact E|]]]].
unfold YC in*;lia.
- pose proof(proj1(proj1 Gr m Im))as(L&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep L Wide b len Sg)as(Lb&Ln&Eb).
exists b,len;split;[right;exists m;exact(conj Im Sg)|exact(conj Lb(conj Ln(conj Eb Cc)))].
Qed.
  Theorem YeWz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first r key rv(deleting:bool): (forall hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ybi s hp r/\ Yav(YHp(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->(deleting=false ->exists value,Ya s(strlit "value")value) ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),s)=(Some(panSem.Return rv),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Sep(hp&old&fresh&warm&Lay)M T K V Run.
destruct(Sep hp old fresh warm Lay)as(Ready&Apart).
pose proof Lay as(H&Al&Lim&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct deleting.
- pose proof(YwH s t r hp rv Ready(proj1 M)T Run)as Writes.
assert(Ht:Yn t hp)by(unfold Yn in*;rewrite(Qpt.delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 M)Run);exact H).
exists hp,old,fresh,warm.
refine(YrW s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Ht Al(conj(N.le_refl _)Lim) (Qpt.delete_global_read s t(strlit "bs")rv ltac:(cbn;tauto)(proj1 M)Run) (Qpt.delete_global_read s t(strlit "ts")rv ltac:(cbn;tauto)(proj1 M)Run)D B _).
intros a La;apply Writes;intros(c&k&Seg&Cin).
destruct(YeWy s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay La)as(b&len&Reg&_&_&_&Cc).
pose proof(Apart b len c k Reg Seg)as Sp;unfold YU,YC in*;lia.
- destruct(V eq_refl)as(value&Vv).
destruct(YpX s t hp rv M H Al Lim Run)as(Names&top&Pt&Alt&Span).
exists top,old,fresh,warm.
refine(YrW s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Alt Span(Names(strlit "bs")ltac:(cbn;tauto))(Names(strlit "ts")ltac:(cbn;tauto))D B _).
intros a La;apply(YIf s t hp r key value rv a Ready H Lim M T K Vv Run).
destruct(YeWy s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay La)as(b&len&Reg&Lb&Ln&Eb&Cc).
exists b,len;exact(conj Lb(conj Ln(conj Eb(conj(proj1(YfK _ r)Apart b len Reg)Cc)))).
Qed.
End Qu3.
Module QP6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qbh Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab Qit Qau QaK QaP Qu3 Qcy Qbh.
Local Opaque Yi guestAst evaluate.
Lemma Yzi {F}(s:state 64 F)base rws hp hq:forall xs ys,List.Forall2(YaV s base)rws xs ->List.Forall2(YaV s base)rws ys -> (forall x,List.In x xs ->Ybi s hp x) ->(forall y,List.In y ys ->Ybi s hq y) ->xs=ys.
Proof.
intros xs ys Fx;revert ys;induction Fx as[|row x rws' xs' Rx Fx IH];intros ys Fy Rdx Rdy;inversion Fy as[|row' y rws'' ys' Ry Fy' E1 E2];subst;[reflexivity|].
f_equal.
- destruct Rx as((_&Sx) &_);destruct Ry as((_&Sy) &_).
rewrite Sx in Sy;injection Sy as Ea.
exact(Ya9 s hp hq x y(Rdx x(or_introl eq_refl))(Rdy y(or_introl eq_refl))Ea).
- apply IH;[exact Fy'|intros x0 I;apply Rdx;right;exact I|intros y0 I;apply Rdy;right;exact I].
Qed.
    End QP6.
Module QDN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab Qit QeG Qau QaC QaK QaP Qu3 QP6.
Local Opaque Yi guestAst evaluate.
  Definition Yu9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(inners:list table_instance):=forall hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydd s hp(YS bs pl rows n bo arr tx log builder fence first)(inners++(old++fresh)++warm) /\ forall r m,List.In r inners ->List.In m((old++fresh)++warm) ->Yq r<>Yq m.
Theorem YDZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r:Yu9 s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->forall hp old fresh warm,Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ybi s hp r/\ Yav(YHp(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))r.
Proof.
intros Ext Ir hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Ir':List.In r(inners++(old++fresh)++warm))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gr r Ir')as(Ready&Own);split;[exact Ready|].
intros b len c k[Ob|(m&Im&Sm)]Sr;[exact(Own b len c k Ob Sr)|].
assert(Im':List.In m(inners++(old++fresh)++warm))by(apply in_or_app;right;exact Im).
exact(proj2 Gr r m Ir' Im'(Ne r m Ir Im)b len c k Sm Sr).
Qed.
  Theorem YeX0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first inners r key rv(deleting:bool):Yu9 s bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->(deleting=false ->exists value,Ya s(strlit "value")value) ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),s)=(Some(panSem.Return rv),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Ext Ir Rs M T K V Run.
exact(YeWz s t bs pl rows n bo arr tx log builder msg fence first r key rv deleting(YDZ s bs pl rows n bo arr tx log builder msg fence first inners r Ext Ir)Rs M T K V Run).
Qed.
End QDN.
Module QOm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ Qag ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qbk QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qfl Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab Qit Qau QaP Qu3 QP6 QDN QOg Qbk Qag Qfl QaK.
Local Opaque Yi guestAst evaluate.
Lemma YeX1:forallb(fun key=>forallb(entry_ok key YT6)(functions guestAst) &&keeps_key key YT6(Yh guestFn_htab_new))[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeX2 {F}(s t:state 64 F)name k:List.In k[strlit "bs";strlit "ts"] ->mapped s ->evaluate(YeGV name,s)=(None,t) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros I M Run.
destruct(Ydi s t(Some name)_ _ Run)as(body&ls&sh&ret&u& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 M)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals s)k);rewrite Frame.
pose proof(proj1(forallb_forall _ _)YeX1 k I)as Check;apply andb_true_iff in Check as[Closed Checked].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in Body end.
exact(Yap _ _ Closed(_,en)(proj1 M)Checked _ _ Body).
Qed.
Lemma YeX3 {F}(s:state 64 F)hp owns l1 l2:(forall x,List.In x l1<->List.In x l2) ->Ydd s hp owns l1 ->Ydd s hp owns l2.
Proof.
intros E(A&B);split;[intros r I;exact(A r(proj2(E r)I))|intros r q Ir Iq Ne;exact(B r q(proj2(E r)Ir)(proj2(E q)Iq)Ne)].
Qed.
  End QOm.
Module QQ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qa7 Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qa7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab Qau QaP Qu3 QP6 QDN QOm QGL Qit Qa7 Qag.
Local Opaque Yi guestAst evaluate.
    Definition YeX4 f:=Ydx f&&negb(existsb(fun n=>bool_decide(f=strlit n))["state_fresh_tx";"process_unchecked_system_transaction";
"process_checked_system_transaction";"process_transaction";"process_withdrawals";"execute_block";"process_general_purpose_requests"]).
Example miss_layout_keys:forallb(fun key=>forallb(Qag.entry_ok key YeX4)(functions guestAst) &&keeps_key key YeX4 Yru)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
End QQ0.
Module QPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat Qa0 Qbl QaT Qau QLw QaM QaX Qhf QbY Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ Qbl.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 Qa0 QaT Qas.
Open Scope N_scope.
Import Qbb QCO Qat.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qa0 Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab QeG Qau QaC QaP Qu3 QP6 QDN QaK QOm Qit QQ0 QbC.
Local Opaque Yi guestAst evaluate.
Lemma YxQ {F}(s:state 64 F)hp owns l1 l2:(forall x,List.In x l2 ->List.In x l1) ->Ydd s hp owns l1 ->Ydd s hp owns l2.
Proof. intros E(A&B);split;[intros r I;exact(A r(E r I))|intros r q Ir Iq Ne;exact(B r q(E r Ir)(E q Iq)Ne)]. Qed.
  Lemma YeX5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s -> (forall x,YC bs 80 x \/YC tx 72 x \/YC msg 176 x ->memory t x=memory s x) ->Ydd t top(YS bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm) ->Yg0 t bs pl rows n bo arr tx log builder msg fence first top old fresh warm.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Stop Al Span BG TG Dom Keep Gt.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[exact Gt|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
Qed.
  End QPq.
Module QQE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 QnD Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qit Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab Qau QaP Qu3 QcN QP6 QDN QaK QOm Qit QQ QQ0 QPq QDR QL5 Qlc QJw QB7 QMq QrE QoK Qat.
Local Opaque Yi guestAst evaluate.
  Theorem YeX6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc5(table_arrays_at r))(table_stride r)key(Yau r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Member Field R H Al Limit Rel M T K V Run.
pose proof(proj1 R)as Ready.
assert(Keep:forall base bytes addr,88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n hp ->YoM base bytes(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r) ->YC base bytes addr ->memory t addr=memory s addr).
{ intros base bytes addr(B1&B2&B3)Out Cell;apply(YIf s t hp r key value ret addr Ready H Limit M T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
destruct(YpX s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct(YeIc s t hp r key value ret R H Al Limit Rel M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- pose proof(Yrw t hp stop r(proj1 Span)Same)as New.
exact(proj1(YdEQ s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg Keep)).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exact(proj1(YdEV s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg Keep)).
Qed.
  Theorem YeX7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YZU hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Member Field R H Al Limit JK M T K V Run.
exact(YeX6 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit(YeJL hp r key JK)M T K V Run).
Qed.
End QQE.
Module QMn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw8 Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab Qau QaP Qu3 QcN QP6 QDN QaK QOm Qit QQ QQ0 QPq Qlc QJw QB7 QMq QrE Qat QQE QKX Qw8 QtM.
Local Opaque Yi guestAst evaluate.
  Lemma YeX8 {F}(t:state 64 F)(X:word 64->N->Prop)r hp stop ns ord:Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->YaR t stop(relocated_row r hp ns ord) ->Yav X(relocated_row r hp ns ord).
Proof.
intros Ap Below((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)b n0 c k Xb Seg.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
pose proof(Below b n0 Xb)as Bb.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- exact(Ap b n0 _ _ Xb(or_introl(conj eq_refl eq_refl))).
- left;cbn[relocated_row Yq table_arrays_at array_keys array_nodes array_order]in*;lia.
- left;cbn[relocated_row Yq table_arrays_at array_keys array_nodes array_order]in*;lia.
- left;cbn[relocated_row Yq table_arrays_at array_keys array_nodes array_order]in*;lia.
Qed.
  Theorem YeX9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YZU hp r key ->Yav(fun b n0=>b=log/\n0=YP)r ->88<=w2n log ->w2n log+YP<=w2n hp ->c<=YbO ->YlN s log c hp r ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ exists stop r',Yn t stop/\w2n hp<=w2n stop/\Yq r'=Yq r/\YaR t stop r' /\ YlN t log c stop r' /\Yav(fun b n0=>b=log/\n0=YP)r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split;[exact(YeX7 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit JK M T K V Run)|].
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off I Off;unfold Yl;apply(YIf s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(Yy7 log i ltac:(lia)Fit)as(Pos&End).
exists log,YP;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(YfK _ r)Away log YP(conj eq_refl eq_refl)).
- unfold YC;rewrite Yo by lia;destruct Off as[->| ->];lia. }
destruct(YpX s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(YeIc s t hp r key value ret R H Al Limit(YeJL hp r key JK)M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(Yrw t hp stop r(proj1 Span)Same)|]]]].
split;[exact(YM0 s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>YeJN hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(YM0 s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame(fun k Rg=>YeJO t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(YeX8 t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(YeX8 t X r hp stop ns ord AX BX Grown).
Qed.
End QMn.
Module QR8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit QaE Qbb QbL QHU QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qau Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QRz.
Import QHU Qab Qit.
Local Opaque Yi guestAst evaluate.
Lemma YeXA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yj t=Yj s ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Rs Fr;exact(Yha s t _ _ _ _ _ _ _ _ _ _ _ _ Rs(f_equal(@memory 64 F)Fr:memory t=memory s)(f_equal(@globals 64 F)Fr:globals t=globals s) (f_equal(@memaddrs 64 F)Fr:memaddrs t=memaddrs s)(f_equal(@be 64 F)Fr:be t=be s)).
Qed.
  Lemma rt_jn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first v:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yj t=Yj(set_global journal_key v s) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Before After Rs Fr;pose proof Rs as(h&_&_&_&Py&Ay&Hy&_).
assert(Gt:globals t=globals s|+(journal_key,v))by exact(f_equal(@globals 64 F)Fr).
assert(Mt:memory t=memory s)by exact(f_equal(@memory 64 F)Fr).
refine(YeVF s t bs pl rows n bo arr tx log builder msg fence first h h Rs Py _ Ay(conj(N.le_refl _)Hy)Before After _ _(f_equal(@memaddrs 64 F)Fr)(f_equal(@be 64 F)Fr)(fun a _ _=>ltac:(rewrite Mt;reflexivity))).
- unfold Yn in*;rewrite Gt,FLOOKUP_UPDATE;exact Py.
- rewrite Gt,FLOOKUP_UPDATE;reflexivity.
- rewrite Gt,FLOOKUP_UPDATE;reflexivity.
Qed.
    End QR8.
Module QPR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QRz.
Import Qab Qau QaP Qu3 QcN QP6 QDN QOm Qit QQ0 QPq QQE QKX QMn QR8.
Local Opaque Yi guestAst evaluate.
    Definition YuM {F}(w:state 64 F)(tx log:word 64):=forall hp jn,Yn w hp ->FLOOKUP(globals w)journal_key=Some(ValWord jn) ->forall off,List.In off[16;48;64] ->exists r,Yl w tx off=Word(Yq r) /\YaR w hp r/\ Yav(fun b n0=>b=log/\n0=YP)r/\YlN w log(w2n jn)hp r.
  End QPR.
Module QKh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 QnD Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 Qym QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw8 Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 Qa0 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QRz.
Import Qab QeG Qau QaC Qbi QaP Qu3 Qcy QcN QP6 QDN QaK QOm Qit QQ QQ0 QPq QB7 QMq Qat QQE QKX QR8 QPR QMn Qa0 Qfk Qlc Qw8.
Local Opaque Yi guestAst evaluate.
Lemma YOF {A}(l1 l2:list A):List.NoDup(l1++l2) ->List.NoDup l1/\List.NoDup l2.
Proof.
induction l1 as[|a l IH];intros N;cbn in N;[split;[constructor|exact N]|].
inversion N as[|x y Ni Nt];subst;destruct(IH Nt)as(N1&N2);split;[constructor;[intro I;apply Ni;apply in_or_app;left;exact I|exact N1]|exact N2].
Qed.
  Lemma YeXB {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->exists f16 f48 f64,List.In f16 fresh/\List.In f48 fresh/\List.In f64 fresh/\ Yl s tx 16=Word(Yq f16) /\Yl s tx 48=Word(Yq f48) /\Yl s tx 64=Word(Yq f64) /\ Yq f16<>Yq f48/\Yq f16<>Yq f64/\Yq f48<>Yq f64.
Proof.
intros Lay;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tl&_&_&ND&_).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YOF _ _ ND)as(ND1&_);destruct(YOF _ _ ND1)as(_&Nf).
cbn[List.map]in Nf.
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;inversion Nf3 as[|a3 l3 N3 Nf4];subst;inversion Nf4 as[|a4 l4 N4 Nf5];subst;inversion Nf5 as[|a5 l5 N5 Nf6];subst.
exists y1,y5,y7;split;[cbn;tauto|split;[cbn;tauto|split;[cbn;tauto|]]].
split;[exact(proj2(proj1 R1))|split;[exact(proj2(proj1 R5))|split;[exact(proj2(proj1 R7))|]]].
split;[intro E;apply N1;rewrite E;cbn;tauto|split;[intro E;apply N1;rewrite E;cbn;tauto|intro E;apply N5;rewrite E;cbn;tauto]].
Qed.
Lemma YeXC {F}(w:state 64 F)tx f16 f48 f64 off1 off2 r1 r2:Yl w tx 16=Word(Yq f16) ->Yl w tx 48=Word(Yq f48) ->Yl w tx 64=Word(Yq f64) ->Yq f16<>Yq f48 ->Yq f16<>Yq f64 ->Yq f48<>Yq f64 ->List.In off1[16;48;64] ->List.In off2[16;48;64] ->off1<>off2 ->Yl w tx off1=Word(Yq r1) ->Yl w tx off2=Word(Yq r2) ->Yq r1<>Yq r2.
Proof.
intros S16 S48 S64 D1 D2 D3 I1 I2 Ne E1 E2 E.
cbn[List.In]in I1,I2;destruct I1 as[<-|[<-|[<-|[]]]];destruct I2 as[<-|[<-|[<-|[]]]];try(apply Ne;reflexivity); [rewrite S16 in E1;rewrite S48 in E2|rewrite S16 in E1;rewrite S64 in E2|rewrite S48 in E1;rewrite S16 in E2|rewrite S48 in E1;rewrite S64 in E2|rewrite S64 in E1;rewrite S16 in E2|rewrite S64 in E1;rewrite S48 in E2];injection E1 as E1;injection E2 as E2;rewrite<-E1,<-E2 in E;auto.
Qed.
Lemma Y6b {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0:Yg0 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In off[16;48;64] ->Yl w tx off=Word(Yq r0) ->YaR w hp r0 ->List.In r0((old++fresh)++warm).
Proof.
intros Lay I S Tr;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_).
destruct(YeXB w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f48&f64&I16&I48&I64&S16&S48&S64&_).
assert(Fi:forall f,List.In f fresh ->List.In f((old++fresh)++warm))by(intros f If;apply in_or_app;left;apply in_or_app;right;exact If).
cbn[List.In]in I;destruct I as[<-|[<-|[<-|[]]]]; [rewrite S16 in S;pose proof(Fi f16 I16)as If|rewrite S48 in S;pose proof(Fi f48 I48)as If|rewrite S64 in S;pose proof(Fi f64 I64)as If];injection S as E;rewrite(Ya9 w hp hp r0 _(proj1 Tr)(proj1(proj1 Gr _ If))(eq_sym E));exact If.
Qed.
  Theorem YeXD {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv off:Yam w bs pl rows n bo arr tx log builder msg fence first ->YuM w tx log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n count<=YbO ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhD log(count-n2w 1)%w)0)) ->FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhD log(count-n2w 1)%w)8)) -> (exists value,Ya en(strlit "value")value) ->mapped en ->List.In off[16;48;64] ->Yl w(YhD log(count-n2w 1)%w)0=Yl w tx off ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\YuM fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos FrEn T K(value&V)Me Ioff Target Run Cf.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&ND&Bnd).
destruct(OH hp count H Count off Ioff)as(r&Sr&Tr&Ap&Hist).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Hist _ Lt ltac:(rewrite Target;exact Sr))as(key&Kw&JK).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After(Yha w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:YaR en hp r)by exact(Yij w en hp r Mem Dom Byt Tr).
assert(Ten:Ya en(strlit "t")(Yq r))by(unfold Ya;rewrite T,Target,Sr;reflexivity).
assert(Ken:Ya en(strlit "key")key)by(unfold Ya;rewrite K,Kw;reflexivity).
assert(Hen':YlN en log(w2n(count-n2w 1)%w)hp r).
{ refine(YM0 w en log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 _ _;unfold Yl;rewrite Mem;reflexivity. }
assert(LogHp:w2n log+YP<=w2n hp)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y6b w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YoM base bytes(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r) ->YC base bytes a ->memory fin a=memory w a).
{ intros base bytes a B1 B2 B3 Out Cell;rewrite<-Mem;apply(YIf en fin hp r key value rv a(proj1 Tren)Hen Lim Me Ten Ken V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yl fin tx o0=Yl w tx o0).
{ intros o0 O;unfold Yl;destruct(Bnd tx 72 Otx)as(L1&L2&L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(YfK _ r)ApO tx 72 Otx)|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->Yl fin(YhD log i)o0=Yl w(YhD log i)o0).
{ intros i o0 I Oo;unfold Yl;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
apply(FS log YP);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(YfK _ r)Ap log YP(conj eq_refl eq_refl))|].
unfold YC;rewrite Yo by lia;destruct Oo as[->| ->];lia. }
destruct(YeX9 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields(match off with 16=>Build_record_table 16 20 24 32|48=>Build_record_table 48 32 32 8|_=>Build_record_table 64 52 56 8 end)r hp key value rv(w2n(count-n2w 1)%w)Ren ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)ltac:(cbn[owner_record];unfold Yl in*;rewrite Mem;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)Tren Hen Al Lim JK Ap Low LogHp ltac:(lia)Hen' Me Ten Ken V Run)as(Rf&stop&r' &Pst&Grow&Ida&Tf&Kf&ApJ' &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(Ydf fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp count H Count off2 Ioff2)as(r2&Sr2&Tr2&Ap2&Hist2).
pose proof(Y6b w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(YeXB w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f48&f64&_&_&_&S16&S48&S64&D1&D2&D3).
pose proof(YeXC w tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+apply(Yrw fin hp stop r2 Grow).
apply(YeU w fin hp r2 Tr2 ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L&W&Wide&Rep).
destruct(YcI w hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exact(FS b len x Lb Ln Eb(proj1(YfK _ r)A12 b len Seg)Cell).
+split;[exact Ap2|].
refine(YM0 w fin log(w2n(count-n2w 1)%w)(w2n count)hp stop r2 r2 ltac:(lia)eq_refl _(fun k Rg=>YeJN hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
End QKh.
Module QSe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw8 Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QRz.
Import Qab QeG Qau QaC Qbi QcN QP6 QaK Qit QQ QQ0 QPq QB7 QMq QrE Qat QQE QKX QR8 QPR QMn Qfk Qlc Qw8 QKh QDN Qu3 QOm QmE Qpt QaP.
Local Opaque Yi guestAst evaluate.
  Lemma YeXE {F}(w fin:state 64 F)tx log hp count stop:Yn w hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->YuM w tx log ->Yn fin stop ->w2n hp<=w2n stop ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->memaddrs fin=memaddrs w ->be fin=be w -> (forall off r0,List.In off[16;48;64] ->Yl w tx off=Word(Yq r0) ->YaR w hp r0 ->forall b len x,YV r0 b len ->YC b len x ->memory fin x=memory w x) -> (forall o0,o0+8<=72 ->Yl fin tx o0=Yl w tx o0) -> (forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->Yl fin(YhD log i)o0=Yl w(YhD log i)o0) ->YuM fin tx log.
Proof.
intros H Count Pos OH Pst Grow Cf D B SegKeep TxKeep JKeep hp' jn' H' C' off Ioff.
pose proof(Ydf fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(OH hp count H Count off Ioff)as(r0&S0&T0&A0&K0).
exists r0;split;[rewrite TxKeep by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);exact S0|].
split;[exact(Yrw fin hp stop r0 Grow(YeU w fin hp r0 T0 D B(SegKeep off r0 Ioff S0 T0)))|].
split;[exact A0|].
refine(YM0 w fin log(w2n(count-n2w 1)%w)(w2n count)hp stop r0 r0 ltac:(lia)eq_refl _(fun k Rg=>YeJN hp r0 k stop Rg Grow)K0).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
  Theorem YeXF {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):Yam w bs pl rows n bo arr tx log builder msg fence first ->YuM w tx log ->Yu9 w bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n count<=YbO ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Ya en(strlit "t")(Yq r) ->Ya en(strlit "key")key ->(deleting=false ->exists value,Ya en(strlit "value")value) ->mapped en ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\YuM fin tx log.
Proof.
intros Rw OH Ext Ir LogOwn Before After Low Cap Count Pos FrEn Ten Ken V Me Run Cf.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&ND&Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(items:=(old++fresh)++warm)in*.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After(Yha w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Layen:Yg0 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YrW w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:Ydd en hp owns(inners++items))by exact(Ylx w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Exten:Yu9 en bs pl rows n bo arr tx log builder msg fence first inners).
{ intros hq o2 f2 w2 Lay2.
pose proof Layen as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydf en hp hq Hen Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x items ->Ybi en hp x)by(intros x I;exact(proj1(proj1 Gen x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi en hp x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yzi en bs _ hp hp o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yzi en tx _ hp hp f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yzi en msg _ hp hp w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gen Ne). }
split;[exact(YeX0 en fin bs pl rows n bo arr tx log builder msg fence first inners r key rv deleting Exten Ir Ren Me Ten Ken V Run)|].
assert(Iri:List.In r(inners++items))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
  assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YU b len c k) ->YC b len x ->memory fin x=memory w x).
{ intros b len x B1 B2 B3 Ap Cell;rewrite<-Mem.
destruct deleting.
- apply(YwH en fin r hp rv Ready(proj1 Me)Ten Run);intros(c&k&Seg&Cin).
pose proof(Ap c k Seg)as Sp;unfold YU,YC in*;lia.
- destruct(V eq_refl)as(value&Vv);apply(YIf en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YfK(fun b0 n0=>b0=b/\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
assert(OwnKeep:forall b len x,owns b len ->YC b len x ->memory fin x=memory w x).
{ intros b len x O Cell;destruct(Bnd b len O)as(L1&L2&L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
assert(Hfin:exists stop,Yn fin stop/\w2n hp<=w2n stop).
{ destruct deleting.
- exists hp;split;[unfold Yn in*;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|lia].
- destruct(YpX en fin hp rv Me Hen Al Lim Run)as(_&stop&Pst&_&Span);exists stop;exact(conj Pst(proj1 Span)). }
destruct Hfin as(stop&Pst&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(YeXE w fin tx log hp count stop H Count Pos OH Pst Grow Cf ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
pose proof(Y6b w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0 Lay Ioff S0 T0)as I0.
assert(I0':List.In r0(inners++items))by(apply in_or_app;right;exact I0).
pose proof(proj2 Gen r r0 Iri I0'(Ne r r0 Ir I0)b len)as A0.
destruct(proj1 T0)as(L&W&Wide&Rep);destruct(YcI w hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exact(Keep b len x Lb Ln Eb(fun c k Sr=>A0 c k Seg Sr)Cell).
- intros o0 O;unfold Yl;apply(OwnKeep tx 72);[left;right;split;reflexivity|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- intros i o0 I Oo;unfold Yl;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
apply(OwnKeep log YP _ LogOwn);unfold YC;rewrite Yo by lia;destruct Oo as[->| ->];lia.
Qed.
End QSe.
Module QR2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QRz.
Import Qab QeG Qau QaC Qbi QcN QP6 QaK Qit QQ QQ0 QB7 QrE Qat QQE QR8 QPR QMn Qlc QKh QDN Qu3 QOm QmE Qpt QaP QSe QPq Qsj QJw QMq QtM Qsx.
Local Opaque Yi guestAst evaluate.
Lemma apart_sym a b:Yav(YV a)b ->Yav(YV b)a.
Proof. intros H x n0 c k Sb Sa;exact(YeLn _ _ _ _(H c k x n0 Sa Sb)). Qed.
Lemma YeXG {F}(s:state 64 F)hp owns x rws:Ydd s hp owns rws ->Ybi s hp x ->Yav owns x -> (forall q,List.In q rws ->Yq x<>Yq q ->Yav(YV q)x/\Yav(YV x)q) ->Ydd s hp owns(x::rws).
Proof.
intros(A&B)Rx Ox P;split.
- intros r[<-|I];[exact(conj Rx Ox)|exact(A r I)].
- intros r q[<-|Ir][<-|Iq]Ne.
+contradiction.
+exact(proj1(P q Iq Ne)).
+exact(proj2(P r Ir(fun E=>Ne(eq_sym E)))).
+exact(B r q Ir Iq Ne).
Qed.
  Theorem YeXH {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):Yam w bs pl rows n bo arr tx log builder msg fence first ->Yu9 w bs pl rows n bo arr tx log builder msg fence first inners ->List.In r inners -> (forall hp,Yn w hp ->YaR w hp r) ->(deleting=false ->forall hp,Yn w hp ->YZU hp r key) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Ya en(strlit "t")(Yq r) ->Ya en(strlit "key")key ->(deleting=false ->exists value,Ya en(strlit "value")value) ->mapped en ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->exists r',Yq r'=Yq r/\ Yu9 fin bs pl rows n bo arr tx log builder msg fence first(r'::List.filter(fun q=>negb(bool_decide(Yq q=Yq r)))inners).
Proof.
intros Rw Ext Ir TrW JKW Before After FrEn Ten Ken V Me Run.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&ND&Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(items:=(old++fresh)++warm)in*.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yg0 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YrW w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:Ydd en hp owns(inners++items))by exact(Ylx w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Iri:List.In r(inners++items))by(apply in_or_app;left;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Tren:YaR en hp r)by exact(Yij w en hp r Mem Dom Byt(TrW hp H)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YU b len c k) ->YC b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 Ap Cell.
destruct deleting.
- apply(YwH en fin r hp rv Ready(proj1 Me)Ten Run);intros(c&k&Seg&Cin).
pose proof(Ap c k Seg)as Sp;unfold YU,YC in*;lia.
- destruct(V eq_refl)as(value&Vv);apply(YIf en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YfK(fun b0 n0=>b0=b/\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
  assert(Post:exists stop r',Yn fin stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ Yq r'=Yq r/\YaR fin stop r' /\ forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r').
{ destruct deleting.
- destruct(Yd4W en fin hp r rv Ready(proj2 Tren)(proj1 Me)Ten Run)as(Cont&Link).
exists hp,r;split;[unfold Yn in*;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[exact Al|split;[lia|]].
split;[exact(Qpt.delete_global_read en fin(strlit "bs")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[exact(Qpt.delete_global_read en fin(strlit "ts")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[reflexivity|split;[|intros X AX _;exact AX]].
destruct Ready as(B1&B2&B3&_);exact(conj(conj B1(conj B2(conj B3 Cont)))Link).
- destruct(V eq_refl)as(value&Vv).
destruct(YpX en fin hp rv Me Hen Al Lim Run)as(Names&stop&Pst&Alt&Span).
destruct(YeIc en fin hp r key value rv Tren Hen Al Lim(YeJL hp r key(JKW eq_refl hp H))Me Ten Ken Vv Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
+exists stop,r;refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))(conj eq_refl(conj _ _))))))); [exact(Yrw fin hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
+unfold Yn in Hp2,Pst;rewrite Pst in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto))(conj eq_refl(conj Grown _)))))));intros X AX BX;exact(YeX8 fin X r hp stop ns ord AX BX Grown). }
destruct Post as(stop&r' &Pst&Alt&Span&Gbs&Gts&Ida&Tr' &ApT).
set(others:=List.filter(fun q=>negb(bool_decide(Yq q=Yq r)))inners++items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yq q<>Yq r).
{ intros q I;apply in_app_or in I as[I|I].
- apply filter_In in I as(I&Q);split;[apply in_or_app;left;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q].
- split;[apply in_or_app;right;exact I|intro E;exact(Ne r q Ir I(eq_sym E))]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcI en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:Ydd fin stop owns others).
{ apply(Ylx en fin hp stop owns others(YxQ en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1&L2&L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:Ydd fin stop owns(r'::others)).
{ apply(YeXG fin stop owns r' others Gothers(proj1 Tr')).
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
exists r';split;[exact Ida|].
assert(Rec:forall x,YC bs 80 x \/YC tx 72 x \/YC msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len/\YC b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YC in*;lia]. }
destruct Ow as(b&len&O&Cell);destruct(Bnd b len O)as(L1&L2&L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
assert(Layf:Yg0 fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YeX5 en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layen Pst Alt Span Gbs Gts Dfin Rec).
apply(YxQ fin stop owns(r'::others));[|exact Gnew].
intros x I;right;apply in_or_app;right;exact I. }
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydf fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x items ->Ybi fin stop x)by(intros x I;exact(proj1(proj1 Gnew x(or_intror(in_or_app _ _ _(or_intror I)))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yzi fin bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yzi fin tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yzi fin msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gnew|].
intros q m[<-|Iq]Im.
- rewrite Ida;intro E;exact(Ne r m Ir Im E).
- apply filter_In in Iq as(Iq&_);exact(Ne q m Iq Im).
Qed.
End QR2.
Module QSo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw8 Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QRz.
Import Qab Qau QaC Qcy QcN QP6 QaK Qit QQ QQ0 Qat QQE QKX QR8 QPR QMn Qfk Qw8 QKh QDN Qu3 QOm QmE QaP QSe QPq QR2 Qpt Qsj.
Local Opaque Yi guestAst evaluate.
  Theorem YeXI {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv off:Yam w bs pl rows n bo arr tx log builder msg fence first ->YuM w tx log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n count<=YbO ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhD log(count-n2w 1)%w)0)) ->mapped en ->List.In off[16;48;64] ->Yl w(YhD log(count-n2w 1)%w)0=Yl w tx off ->evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\YuM fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos FrEn T Me Ioff Target Run Cf.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&ND&Bnd).
destruct(OH hp count H Count off Ioff)as(r&Sr&Tr&Ap&Hist).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After(Yha w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:YaR en hp r)by exact(Yij w en hp r Mem Dom Byt Tr).
assert(Ten:Ya en(strlit "t")(Yq r))by(unfold Ya;rewrite T,Target,Sr;reflexivity).
assert(LogHp:w2n log+YP<=w2n hp)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y6b w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
set(row:=match off with 16=>Build_record_table 16 20 24 32|48=>Build_record_table 48 32 32 8|_=>Build_record_table 64 52 56 8 end).
assert(Irow:List.In row(owner_rows transaction_fields))by(unfold row;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto).
assert(Field:Yl en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(Yq r))by(unfold row;cbn[owner_record];unfold Yl in*;rewrite Mem;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr).
destruct(Yd4W en fin hp r rv(proj1 Tren)(proj2 Tren)(proj1 Me)Ten Run)as(Cont&Link).
destruct(Yd3X en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row(Yq r)rv Ren Irow Field Me Ten Run)as(Rf&_&_).
{ intros _ hq r0 Hq Rep Rd.
pose proof(Ydf en hp hq Hen Hq)as E;subst hq.
destruct Rep as((_&S0) &_);rewrite Field in S0;injection S0 as E0.
rewrite(Ya9 en hp hp r0 r Rd(proj1 Tren)(eq_sym E0));exact Cont. }
split;[exact Rf|].
pose proof(YwH en fin r hp rv(proj1 Tren)(proj1 Me)Ten Run)as Writes.
assert(Keep:forall b len x,(forall c k,YV r c k ->YU b len c k) ->YC b len x ->memory fin x=memory w x).
{ intros b len x A Cell;rewrite<-Mem;apply Writes;intros(c&k&Seg&Cin);pose proof(A c k Seg)as Sp;unfold YU,YC in*;lia. }
assert(Hfin:Yn fin hp).
{ unfold Yn in*;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
assert(Otx:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yl fin tx o0=Yl w tx o0).
{ intros o0 O;unfold Yl;apply(Keep tx 72);[intros c k Seg;exact(ApO tx 72 c k Otx Seg)|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);destruct(Bnd tx 72 Otx);lia. }
assert(JKeep:forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->Yl fin(YhD log i)o0=Yl w(YhD log i)o0).
{ intros i o0 I Oo;unfold Yl;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
apply(Keep log YP);[intros c k Seg;exact(Ap log YP c k(conj eq_refl eq_refl)Seg)|].
unfold YC;rewrite Yo by lia;destruct Oo as[->| ->];lia. }
intros hp' jn' H' C' off2 Ioff2.
pose proof(Ydf fin hp hp' Hfin H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r;split;[rewrite TxKeep by(exact(O8 off Ioff));exact Sr|].
split;[destruct(proj1 Tren)as(B1&B2&B3&_);exact(conj(conj B1(conj B2(conj B3 Cont)))Link)|split;[exact Ap|]].
refine(YM0 w fin log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
- destruct(OH hp count H Count off2 Ioff2)as(r2&Sr2&Tr2&Ap2&Hist2).
pose proof(Y6b w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(YeXB w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f48&f64&_&_&_&S16&S48&S64&D1&D2&D3).
pose proof(YeXC w tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split;[apply(YeU w fin hp r2 Tr2 ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt));intros b len x Seg Cell;exact(Keep b len x(fun c k Sr0=>A12 b len c k Seg Sr0)Cell)|].
split;[exact Ap2|].
refine(YM0 w fin log(w2n(count-n2w 1)%w)(w2n count)hp hp r2 r2 ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist2).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
End QSo.
Module QQJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat Qa0 QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 Qym QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw8 Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 Qa0 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QRz.
Import Qab QeG Qau QaC Qbi Qcy QcN QP6 QaK Qit QQ QQ0 QB7 Qat QQE QKX QR8 QPR QMn Qa0 Qw8 QKh QDN Qu3 QOm QmE QaP QSe QPq QR2 Qpt Qsj QSo.
Local Opaque Yi guestAst evaluate.
  Lemma YeXJ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->exists f32,List.In f32 fresh/\Yl s tx 32=Word(Yq f32) /\ forall off r0,List.In off[16;48;64] ->Yl s tx off=Word(Yq r0) ->Yq r0<>Yq f32.
Proof.
intros Lay;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tl&_&_&ND&_).
unfold tx_rows in Tl.
inversion Tl as[|r0 y0 rs0 ys0 R0 T1];subst;inversion T1 as[|r1 y1 rs1 ys1 R1 T2];subst;inversion T2 as[|r2 y2 rs2 ys2 R2 T3];subst;inversion T3 as[|r3 y3 rs3 ys3 R3 T4];subst;inversion T4 as[|r4 y4 rs4 ys4 R4 T5];subst;inversion T5 as[|r5 y5 rs5 ys5 R5 T6];subst;inversion T6 as[|r6 y6 rs6 ys6 R6 T7];subst;inversion T7 as[|r7 y7 rs7 ys7 R7 T8];subst;inversion T8;subst.
rewrite !List.map_app in ND;destruct(YOF _ _ ND)as(ND1&_);destruct(YOF _ _ ND1)as(_&Nf).
cbn[List.map]in Nf.
inversion Nf as[|a0 l0 N0 Nf1];subst;inversion Nf1 as[|a1 l1 N1 Nf2];subst;inversion Nf2 as[|a2 l2 N2 Nf3];subst;inversion Nf3 as[|a3 l3 N3 Nf4];subst.
exists y3;split;[cbn;tauto|split;[exact(proj2(proj1 R3))|]].
intros off r0 Io S E;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]].
- pose proof(proj2(proj1 R1))as G1;cbn[record_offset]in G1;rewrite G1 in S;injection S as S;apply N1;rewrite S,E;cbn;tauto.
- pose proof(proj2(proj1 R5))as G5;cbn[record_offset]in G5;rewrite G5 in S;injection S as S;apply N3;rewrite<-E,<-S;cbn;tauto.
- pose proof(proj2(proj1 R7))as G7;cbn[record_offset]in G7;rewrite G7 in S;injection S as S;apply N3;rewrite<-E,<-S;cbn;tauto.
Qed.
Lemma YeXK {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r0:Yg0 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yl w tx 32=Word(Yq r0) ->YaR w hp r0 ->List.In r0((old++fresh)++warm) /\ forall off r1,List.In off[16;48;64] ->Yl w tx off=Word(Yq r1) ->Yq r1<>Yq r0.
Proof.
intros Lay S Tr;pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_).
destruct(YeXJ w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f32&I32&S32&D).
rewrite S32 in S;injection S as E.
assert(If:List.In f32((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact I32).
rewrite(Ya9 w hp hp r0 f32(proj1 Tr)(proj1(proj1 Gr f32 If))(eq_sym E));split;[exact If|exact D].
Qed.
  Theorem YeXL {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv r(deleting:bool):Yam w bs pl rows n bo arr tx log builder msg fence first ->YuM w tx log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n count<=YbO ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->Yl w tx 32=Word(Yq r) ->(forall hp,Yn w hp ->YaR w hp r) ->Yav(fun b n0=>b=log/\n0=YP)r ->(forall hp,Yn w hp ->YlN w log(w2n count)hp r) ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhD log(count-n2w 1)%w)0)) ->FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhD log(count-n2w 1)%w)8)) -> (deleting=false ->exists value,Ya en(strlit "value")value) ->mapped en ->Yl w(YhD log(count-n2w 1)%w)0=Yl w tx 32 ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\YuM fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Pos Sr TrW Ap HistW FrEn T K V Me Target Run Cf.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&ND&Bnd).
pose proof(TrW hp H)as Tr;pose proof(HistW hp H)as Hist.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
pose proof(rt_jn(dec_clock w)en bs pl rows n bo arr tx log builder msg fence first _ Before After(Yha w(dec_clock w)_ _ _ _ _ _ _ _ _ _ _ _ Rw eq_refl eq_refl eq_refl eq_refl)FrEn)as Ren.
assert(Tren:YaR en hp r)by exact(Yij w en hp r Mem Dom Byt Tr).
assert(Ten:Ya en(strlit "t")(Yq r))by(unfold Ya;rewrite T,Target,Sr;reflexivity).
assert(LogHp:w2n log+YP<=w2n hp)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YeXK w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Sr Tr)as(Ir&Dout).
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(Irow:List.In(Build_record_table 32 20 24 8)(owner_rows transaction_fields))by(cbn;tauto).
assert(Field:Yl en(owner_record transaction_fields bs tx msg)(record_offset(Build_record_table 32 20 24 8))=Word(Yq r))by(cbn[owner_record record_offset];unfold Yl in*;rewrite Mem;exact Sr).
  assert(Post:exists stop,Yn fin stop/\w2n hp<=w2n stop/\Yam fin bs pl rows n bo arr tx log builder msg fence first/\ forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YU b len c k) ->YC b len x ->memory fin x=memory w x).
{ destruct deleting.
- destruct(Yd4W en fin hp r rv(proj1 Tren)(proj2 Tren)(proj1 Me)Ten Run)as(Cont&Link).
destruct(Yd3X en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields _(Yq r)rv Ren Irow Field Me Ten Run)as(Rf&_&_).
{ intros _ hq r0 Hq Rep Rd;pose proof(Ydf en hp hq Hen Hq)as E;subst hq.
destruct Rep as((_&S0) &_);rewrite Field in S0;injection S0 as E0.
rewrite(Ya9 en hp hp r0 r Rd(proj1 Tren)(eq_sym E0));exact Cont. }
exists hp;split;[unfold Yn in*;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[lia|split;[exact Rf|]].
intros b len x _ _ _ A Cell;rewrite<-Mem;apply(YwH en fin r hp rv(proj1 Tren)(proj1 Me)Ten Run);intros(c&k&Seg&Cin).
pose proof(A c k Seg)as Sp;unfold YU,YC in*;lia.
- destruct(V eq_refl)as(value&Vv).
destruct(Hist _ Lt ltac:(rewrite Target;exact Sr))as(key&Kw&JK).
assert(Ken:Ya en(strlit "key")key)by(unfold Ya;rewrite K,Kw;reflexivity).
assert(Hen':YlN en log(w2n(count-n2w 1)%w)hp r).
{ refine(YM0 w en log(w2n(count-n2w 1)%w)(w2n count)hp hp r r ltac:(lia)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 _ _;unfold Yl;rewrite Mem;reflexivity. }
destruct(YeX9 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 32 20 24 8)r hp key value rv(w2n(count-n2w 1)%w)Ren Irow Field Tren Hen Al Lim JK Ap Low LogHp ltac:(lia)Hen' Me Ten Ken Vv Run)as(Rf&stop&r' &Pst&Grow&_&_&_&_&_).
exists stop;split;[exact Pst|split;[exact Grow|split;[exact Rf|]]].
intros b len x B1 B2 B3 A Cell;rewrite<-Mem;apply(YIf en fin hp r key value rv x(proj1 Tren)Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YfK(fun b0 n0=>b0=b/\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(A c k Seg))b len(conj eq_refl eq_refl)). }
destruct Post as(stop&Pst&Grow&Rf&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
split;[exact Rf|].
apply(YeXE w fin tx log hp count stop H Count Pos OH Pst Grow Cf ltac:(rewrite Dfin;exact Dom)ltac:(rewrite Bfin;exact Byt)).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
pose proof(Y6b w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r0 Lay Ioff S0 T0)as I0.
pose proof(proj2 Gr r r0 Ir I0(fun E=>Dout off r0 Ioff S0(eq_sym E)))as A0.
destruct(proj1 T0)as(L&W&Wide&Rep);destruct(YcI w hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exact(Keep b len x Lb Ln Eb(fun c k Sr0=>A0 b len c k Seg Sr0)Cell).
- intros o0 O;unfold Yl;assert(Otx:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
destruct(Bnd tx 72 Otx)as(L1&L2&L3).
apply(Keep tx 72 _ L1 L2 L3(fun c k Seg=>ApO tx 72 c k Otx Seg));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold Yl;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
apply(Keep log YP _ Low ltac:(change(24<=16777216);lia)LogHp(fun c k Seg=>Ap log YP c k(conj eq_refl eq_refl)Seg)).
unfold YC;rewrite Yo by lia;destruct Oo as[->| ->];lia.
Qed.
End QQJ.
Module QSg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qat Qa0 Qbl QaT Qbh Qau QLw QaM QaX Qhf QbY Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 QnD Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ Qbl.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 Qa0 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker QRz.
Import Qab QeG Qau QaC Qbi Qcy QP6 QaK Qit QQ0 Qat QQE QR8 QPR QMn Qa0 Qbh QKh QDN Qu3 QOm QaP QSe QPq QSo QQJ QR2 QbC.
Local Opaque Yi guestAst evaluate.
Definition YeXM(r r' q:table_instance):=if bool_decide(Yq q=Yq r)then r' else q.
Lemma YeXN r r' q:Yq r'=Yq r ->Yq(YeXM r r' q)=Yq q.
Proof. intros E;unfold YeXM;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;congruence|reflexivity]. Qed.
Lemma YeXO {F}(s:state 64 F)base r r' rws:forall xs,List.Forall2(YaV s base)rws xs -> (forall q,List.In q xs ->Yq q=Yq r ->q=r) ->Yq r'=Yq r ->Yau r'=Yau r ->table_stride r'=table_stride r ->List.Forall2(YaV s base)rws(List.map(YeXM r r')xs).
Proof.
intros xs Fx Uq Ea Eb Es;induction Fx as[|row x rws' xs' Rx Fx IH];[constructor|cbn[List.map];constructor].
- unfold YeXM;destruct(bool_decide _)eqn:B;[|exact Rx].
apply bool_decide_spec in B;pose proof(Uq x(or_introl eq_refl)B)as ->.
unfold YaV in*;rewrite Ea,Eb,Es;exact Rx.
- apply IH;intros q I;apply Uq;right;exact I.
Qed.
  Lemma YeXP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm old' fresh' warm':Yg0 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->List.Forall2(YaV t bs)(block_rows++[YaJ])old' ->List.Forall2(YaV t tx)tx_rows fresh' ->List.Forall2(YaV t msg)message_access_rows warm' ->Ydd t top(YS bs pl rows n bo arr tx log builder fence first)((old'++fresh')++warm') ->List.NoDup(List.map Yq((old'++fresh')++warm')) ->Yg0 t bs pl rows n bo arr tx log builder msg fence first top old' fresh' warm'.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&_&_&_&_&_&Bounds)Stop Al Span BG TG Fo Ft Fw Gt ND.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split;[exact Fo|split;[exact Ft|split;[exact Fw|split;[exact Gt|split;[exact ND|intros b len O;specialize(Bounds b len O);lia]]]]].
Qed.
  Theorem YeXQ {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in let items:=(old++fresh)++warm in Yg0 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ydd en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yq q<>Yq m) ->List.In r items ->Yn fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs fin=memaddrs en ->be fin=be en -> (forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YU b len c k) ->YC b len x ->memory fin x=memory en x) ->Yq r'=Yq r ->Yau r'=Yau r ->table_stride r'=table_stride r ->Ybi fin stop r' -> (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r') ->Yu9 fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es Rd' ApT.
pose proof Layen as(_&_&_&_&_&FM&MF&_&_&_&Bl&Tl&Wl&_&ND&Bnd).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Uq:forall q,List.In q items ->Yq q=Yq r ->q=r).
{ intros q I E;exact(Ya9 en hp hp q r(proj1(proj1 Gen q(in_or_app _ _ _(or_intror I))))Ready E). }
set(others:=inners++List.filter(fun q=>negb(bool_decide(Yq q=Yq r)))items).
assert(OthIn:forall q,List.In q others ->List.In q(inners++items) /\Yq q<>Yq r).
{ intros q I;apply in_app_or in I as[I|I].
- split;[apply in_or_app;left;exact I|intro E;exact(Ne q r I Ir E)].
- apply filter_In in I as(I&Q);split;[apply in_or_app;right;exact I|intro E;rewrite E in Q;rewrite bool_decide_eq_true_2 in Q by reflexivity;discriminate Q]. }
assert(SegBelow:forall q,List.In q(inners++items) ->forall b n0,YV q b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros q I b n0 Seg;destruct(proj1(proj1 Gen q I))as(L&W&Wide&Rep);exact(YcI en hp _ _ _ _ Rep L Wide b n0 Seg). }
assert(Gothers:Ydd fin stop owns others).
{ apply(Ylx en fin hp stop owns others(YxQ en hp owns(inners++items)others(fun q I=>proj1(OthIn q I))Gen)(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;destruct(OthIn q I)as(I' &Nq).
pose proof(proj2 Gen r q Iri I'(fun E=>Nq(eq_sym E)))as A.
destruct(SegBelow q I' b n0 Seg)as(L1&L2&L3);exact(Keep b n0 x L1 L2 L3(fun c k Sr=>A b n0 c k Seg Sr)Cell). }
assert(Gnew:Ydd fin stop owns(r'::others)).
{ apply(YeXG fin stop owns r' others Gothers Rd').
- exact(ApT owns ApO(fun b n0 O=>proj2(proj2(Bnd b n0 O)))).
- intros q I Nq;destruct(OthIn q I)as(I' &Nq').
pose proof(ApT(YV q)(proj2 Gen r q Iri I'(fun E=>Nq'(eq_sym E)))(fun b n0 Seg=>proj2(proj2(SegBelow q I' b n0 Seg))))as A.
exact(conj A(apart_sym q r' A)). }
assert(Rec:forall x,YC bs 80 x \/YC tx 72 x \/YC msg 176 x ->memory fin x=memory en x).
{ intros x Cx.
assert(Ow:exists b len,owns b len/\YC b len x).
{ destruct Cx as[Cx|[Cx|Cx]];[exists bs,80;split;[left;left;left;split;reflexivity|exact Cx]|exists tx,72;split;[left;right;split;reflexivity|exact Cx]|].
exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|unfold YC in*;lia]. }
destruct Ow as(b&len&O&Cell);destruct(Bnd b len O)as(L1&L2&L3);exact(Keep b len x L1 L2 L3(fun c k Seg=>ApO b len c k O Seg)Cell). }
pose proof Layen as(H&_&_&BsTx&TxF&FM2&MF2&FH&_).
assert(Bo:List.Forall2(YaV fin bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaV fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaV fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
set(rp:=YeXM r r').
assert(UqO:forall q,List.In q old ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;left;exact I).
assert(UqF:forall q,List.In q fresh ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;left;apply in_or_app;right;exact I).
assert(UqW:forall q,List.In q warm ->Yq q=Yq r ->q=r)by(intros q I;apply Uq;apply in_or_app;right;exact I).
assert(MapIn:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->x=r' \/List.In x others).
{ intros x I;rewrite<-!List.map_app in I;apply in_map_iff in I as(q& <- &Iq).
unfold rp,YeXM;destruct(bool_decide _)eqn:B;[left;reflexivity|right].
apply in_or_app;right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]. }
assert(RIn:List.In r'((List.map rp old++List.map rp fresh)++List.map rp warm)).
{ rewrite<-!List.map_app;apply in_map_iff;exists r;split;[unfold rp,YeXM;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity|exact Ir]. }
assert(Layf:Yg0 fin bs pl rows n bo arr tx log builder msg fence first stop(List.map rp old)(List.map rp fresh)(List.map rp warm)).
{ apply(YeXP en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts(YeXO fin bs r r' _ old Bo UqO Ea Eb Es)(YeXO fin tx r r' _ fresh To UqF Ea Eb Es)(YeXO fin msg r r' _ warm Wo UqW Ea Eb Es)).
- apply(YxQ fin stop owns(r'::others));[|exact Gnew].
intros x I;destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O].
- rewrite<-!List.map_app,List.map_map.
rewrite(List.map_ext(fun x=>Yq(rp x))Yq(fun q=>YeXN r r' q Ea));exact ND. }
intros hq o2 f2 w2 Lay2.
pose proof Layf as(_&_&_&_&_&_&_&_&_&_&Bl' &Tl' &Wl' &_).
pose proof Lay2 as(Hq&_&_&_&_&_&_&_&_&_&Bo2&To2&Wo2&Gr2&_).
pose proof(Ydf fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((List.map rp old++List.map rp fresh)++List.map rp warm) ->Ybi fin stop x).
{ intros x I;destruct(MapIn x I)as[->|O];[exact Rd'|exact(proj1(proj1 Gnew x(or_intror O)))]. }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=List.map rp old)by(apply(Yzi fin bs _ stop stop o2 _ Bo2 Bl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=List.map rp fresh)by(apply(Yzi fin tx _ stop stop f2 _ To2 Tl');intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=List.map rp warm)by(apply(Yzi fin msg _ stop stop w2 _ Wo2 Wl');intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split.
- apply(YxQ fin stop owns(r'::others));[|exact Gnew].
intros x I;apply in_app_or in I as[I|I];[right;apply in_or_app;left;exact I|destruct(MapIn x I)as[->|O];[left;reflexivity|right;exact O]].
- intros q m Iq Im;rewrite<-!List.map_app in Im;apply in_map_iff in Im as(m0& <- &Im0).
unfold rp;rewrite(YeXN r r' m0 Ea);exact(Ne q m0 Iq Im0).
Qed.
End QSg.
Module QSz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 QnD Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QRz.
Import Qab QeG Qau QaC Qbi QcN QP6 QaK Qit QQ QQ0 QB7 QrE Qat QQE QR8 QPR QMn Qlc QKh QDN Qu3 QOm QmE QaP QSe QPq QJw QMq QtM Qpt Qsj QSo QQJ QR2 QSg.
Local Opaque Yi guestAst evaluate.
  Theorem YeXR {F}(w en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first count rv inners r key(deleting:bool):Yam w bs pl rows n bo arr tx log builder msg fence first ->Yu9 w bs pl rows n bo arr tx log builder msg fence first inners -> (forall hp old fresh warm,Yg0 w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->List.In r((old++fresh)++warm)) -> (forall hp,Yn w hp ->YaR w hp r) ->(deleting=false ->forall hp,Yn w hp ->YZU hp r key) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->Ya en(strlit "t")(Yq r) ->Ya en(strlit "key")key ->(deleting=false ->exists value,Ya en(strlit "value")value) ->mapped en ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->Yu9 fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros Rw Ext IrW TrW JKW Before After FrEn Ten Ken V Me Run.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&ND&Bnd).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
pose proof(IrW hp old fresh warm Lay)as Ir.
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
set(items:=(old++fresh)++warm)in*.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yn en hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Layen:Yg0 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YrW w en bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay Hen Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)Dom Byt _).
intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Gen:Ydd en hp owns(inners++items))by exact(Ylx w en hp hp owns _ Gr(N.le_refl _)Dom Byt(fun r0 b n0 x _ _ _=>f_equal(fun m=>m x)Mem)).
assert(Iri:List.In r(inners++items))by(apply in_or_app;right;exact Ir).
destruct(proj1 Gen r Iri)as(Ready&ApO).
assert(Tren:YaR en hp r)by exact(Yij w en hp r Mem Dom Byt(TrW hp H)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c k,YV r c k ->YU b len c k) ->YC b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 Ap Cell.
destruct deleting.
- apply(YwH en fin r hp rv Ready(proj1 Me)Ten Run);intros(c&k&Seg&Cin).
pose proof(Ap c k Seg)as Sp;unfold YU,YC in*;lia.
- destruct(V eq_refl)as(value&Vv);apply(YIf en fin hp r key value rv x Ready Hen Lim Me Ten Ken Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YfK(fun b0 n0=>b0=b/\n0=len)r)ltac:(intros b0 n0 c k[-> ->]Seg;exact(Ap c k Seg))b len(conj eq_refl eq_refl)). }
assert(Post:exists stop r',Yn fin stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ Yq r'=Yq r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaR fin stop r' /\ forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r').
{ destruct deleting.
- destruct(Yd4W en fin hp r rv Ready(proj2 Tren)(proj1 Me)Ten Run)as(Cont&Link).
exists hp,r;split;[unfold Yn in*;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact Hen|].
split;[exact Al|split;[lia|]].
split;[exact(Qpt.delete_global_read en fin(strlit "bs")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[exact(Qpt.delete_global_read en fin(strlit "ts")rv ltac:(cbn;tauto)(proj1 Me)Run)|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[|intros X AX _;exact AX]]]].
destruct Ready as(B1&B2&B3&_);exact(conj(conj B1(conj B2(conj B3 Cont)))Link).
- destruct(V eq_refl)as(value&Vv).
destruct(YpX en fin hp rv Me Hen Al Lim Run)as(Names&stop&Pst&Alt&Span).
destruct(YeIc en fin hp r key value rv Tren Hen Al Lim(YeJL hp r key(JKW eq_refl hp H))Me Ten Ken Vv Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
+exists stop,r;refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto)) (conj eq_refl(conj eq_refl(conj eq_refl(conj _ _))))))))); [exact(Yrw fin hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
+unfold Yn in Hp2,Pst;rewrite Pst in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);refine(conj Pst(conj Alt(conj Span(conj(Names(strlit "bs")ltac:(cbn;tauto))(conj(Names(strlit "ts")ltac:(cbn;tauto)) (conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))))));intros X AX BX;exact(YeX8 fin X r hp stop ns ord AX BX Grown). }
destruct Post as(stop&r' &Pst&Alt&Span&Gbs&Gts&Ea&Eb&Es&Tr' &ApT).
exact(YeXQ en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners r r' stop Layen Gen Ne Ir Pst Alt Span Gbs Gts Dfin Bfin Keep Ea Eb Es(proj1 Tr')ApT).
Qed.
End QSz.
Module QSC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab QeG Qau Qbi Qcy QcN QP6 QaK Qit QQ0 QQE QKX QR8 QMn QKh QDN Qu3 QOm QaP QSe QPq QSo QQJ QR2 QSg QSz QPR QRz.
Local Opaque Yi guestAst evaluate.
    Lemma YeXS {F}(u:state 64 F)bs pl rows n bo arr tx log builder msg fence first(L M:list table_instance):Yu9 u bs pl rows n bo arr tx log builder msg fence first L -> (forall q,List.In q M ->exists q',List.In q' L/\Yq q'=Yq q) -> (forall q hp,List.In q M ->Yn u hp ->Ybi u hp q) ->Yu9 u bs pl rows n bo arr tx log builder msg fence first M.
Proof.
intros Ext Sub Rd hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
pose proof Lay as(H&_).
assert(In:forall q,List.In q M ->List.In q L).
{ intros q I;destruct(Sub q I)as(q' &I' &E).
rewrite(Ya9 u hp hp q q'(Rd q hp I H)(proj1(proj1 Gr q'(in_or_app _ _ _(or_introl I'))))(eq_sym E));exact I'. }
split.
- apply(YxQ u hp _(L++(old++fresh)++warm));[|exact Gr].
intros x I;apply in_app_or in I as[I|I];apply in_or_app;[left;exact(In x I)|right;exact I].
- intros q m Iq Im;exact(Ne q m(In q Iq)Im).
Qed.
Lemma YeXT {F}(x y:state 64 F)tx log:Yj y=Yj x ->YuM x tx log ->YuM y tx log.
Proof.
intros E Hx hp jn H C off Io.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
destruct(Hx hp jn ltac:(unfold Yn in*;rewrite<-Gl;exact H)ltac:(rewrite<-Gl;exact C)off Io)as(r&S&T&A&K).
exists r;split;[unfold Yl in*;rewrite Mem;exact S|split;[exact(Yij x y hp r Mem Dom Byt T)|split;[exact A|]]].
refine(YM0 x y log(w2n jn)(w2n jn)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)K).
intros i o0 _ _;unfold Yl;rewrite Mem;reflexivity.
Qed.
Lemma YeXU {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first L:Yj y=Yj x ->Yu9 x bs pl rows n bo arr tx log builder msg fence first L ->Yu9 y bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros E Hx hp old fresh warm Lay.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
pose proof Lay as(H&Al&Lim&_).
assert(Layx:Yg0 x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(YrW y x bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Lay ltac:(unfold Yn in*;rewrite<-Gl;exact H)Al(conj(N.le_refl _)Lim)ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity) (eq_sym Dom)(eq_sym Byt)_).
intros a _;rewrite Mem;reflexivity. }
destruct(Hx hp old fresh warm Layx)as(Gx&Ne);split;[|exact Ne].
exact(Ylx x y hp hp _ _ Gx(N.le_refl _)Dom Byt(fun r0 b n0 a _ _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End QSC.
Module QSI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker Qj1 QAQ Qxr.
Import Qab Qau QP6 QaK Qit QQ0 QQE QR8 QMn QKh QDN Qu3 QOm QaP QSe QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QMU.
Local Opaque Yi guestAst evaluate.
  Definition YeXV {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf address prior:=forall hp outer rws,Yn w hp ->Yq outer=address -> (forall ptr,Ygu rws ptr<->Ygu prior ptr) ->YnB w tx hp log kbuf outer rws ->Yu9 w bs pl rows n bo arr tx log builder msg fence first(List.filter(fun r=>bool_decide(Yau r=32))rws).
Lemma YeXW {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf address prior:w2n tx+72<=w2n address ->Yj y=Yj x ->YeXV x bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->YeXV y bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros Ord E Dx hp outer rws H Id Reg Dir.
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals 64 F)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs 64 F)E).
assert(Byt:be y=be x)by exact(f_equal(@be 64 F)E).
pose proof Dir as(_&_&_&Al&_&Lim&_&_& (Ro&_) &_).
pose proof(Yjm _ hp outer _ _ Ro(or_introl(conj eq_refl eq_refl)))as Header.
assert(Hx:Yn x hp)by(unfold Yn in*;rewrite<-Gl;exact H).
apply(YeXU x y _ _ _ _ _ _ _ _ _ _ _ _ _ E).
apply(Dx hp outer rws Hx Id Reg).
refine(YeJG y x tx hp hp log kbuf outer rws Dir ltac:(rewrite<-Id in Ord;lia)Hx Al(conj(N.le_refl _)Lim)_(eq_sym Dom)(eq_sym Byt)_).
- intros k _;rewrite Gl;reflexivity.
- intros b n0 a _ _;rewrite Mem;reflexivity.
Qed.
Definition YeXX {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf address prior:=Yam w bs pl rows n bo arr tx log builder msg fence first/\YuM w tx log/\ YeXV w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
    End QSI.
Module Qaz4.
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
Import QZ QU QN QT QJ Qw8 Qax6 Qxr Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ Qaa QaP Qac Qa8 Qj1 Qab QAQ QMq QKX QaE Qng QaxU.
Import QOJ QaZ ProtectedGlobal.
Import QOv QNe QaxW Qat.
Import QII QMx QMj Qaxy QFL.
Import FunctionalExtensionality PropExtensionality.
Definition f32(rws:list table_instance):=List.filter(fun r=>bool_decide(Yau r=32))rws.
Lemma in_f32 q rws:List.In q(f32 rws) <->List.In q rws/\Yau q=32.
Proof. unfold f32;rewrite filter_In;split;intros(I&B);split;[exact I|apply bool_decide_spec in B;exact B|exact I|apply bool_decide_spec;exact B]. Qed.
Lemma YeXY rws:Ygu(f32 rws)=Ygu rws.
Proof.
apply functional_extensionality;intros p;apply propositional_extensionality;split.
- intros(src&I&A&B);exists src;exact(conj(proj1(proj1(in_f32 src rws)I))(conj A B)).
- intros(src&I&A&B);exists src;exact(conj(proj2(in_f32 src rws)(conj I B))(conj A B)).
Qed.
  Lemma YeXZ {F}(u:state 64 F)tx floor log buf address prior c:YQy u tx floor log buf address prior c ->exists hp outer rows,(forall ptr,Ygu rows ptr<->Ygu prior ptr) /\ w2n floor<=w2n hp/\Yq outer=address/\YnB u tx hp log buf outer rows/\ Yyw u log c outer rows/\YlN u log c hp outer/\YYs u tx log c hp rows/\ forall r,List.In r rows ->Yau r=32.
Proof.
intros(hp&outer&rows&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
exists hp,outer,(f32 rows);rewrite YeXY.
split;[exact Reg|split;[exact Grow|split;[exact Id|]]].
split.
- destruct Dir as(Ts&Os&Bs&Al&H&Lim&J&C& (Ro&OL&Rows&Ap) &Own).
refine(conj Ts(conj Os(conj Bs(conj Al(conj H(conj Lim(conj J(conj C(conj(conj Ro(conj OL(conj _ _)))_))))))))).
+intros r I;exact(Rows r(proj1(proj1(in_f32 r rows)I))).
+intros r q Ir Iq;exact(Ap r q(proj1(proj1(in_f32 r rows)Ir))(proj1(proj1(in_f32 q rows)Iq))).
+rewrite YeXY;exact Own.
- split;[unfold Yyw in*;rewrite YeXY;exact Ptr|split;[exact Keys|split]].
+intros r I;exact(Inner r(proj1(proj1(in_f32 r rows)I))).
+intros r I;exact(proj2(proj1(in_f32 r rows)I)).
Qed.
Theorem YeXa {F}(s u v:state 64 F)tx floor log buf address prior(n:word 64)cnt(A:word 64 ->word 64 ->Prop):mapped s ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n n<=YbO ->Yty s log(w2n n)A -> (forall(deleting:bool)en hp outer rows tab key,reached journal_body u(Yh(if deleting then guestFn_htab_del else guestFn_htab_set))en ->Yj en=Yj(set_global journal_key(ValWord(cnt-n2w 1)%w)u) ->(forall r,List.In r rows ->Yau r=32) ->YnB en tx hp log buf outer rows ->Yq outer=address -> (forall ptr,Ygu rows ptr<->Ygu prior ptr) ->YeJm s en tx log ->tab<>address ->A tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (YeJb en tx hp log outer rows \/exists src,List.In src rows/\tab=Yq src)) ->reached(Yh guestFn_state_restore)s journal_body u ->FLOOKUP(globals u)journal_key=Some(ValWord cnt) ->0<w2n cnt<=w2n n ->YQy u tx floor log buf address prior(w2n cnt) ->YeJm s u tx log ->evaluate(journal_body,u)=(None,v) ->YeJm u v tx log/\YQy v tx floor log buf address prior(w2n(cnt-n2w 1)%w).
Proof.
intros M Tx Ord Low Cap Hist Targets Visit Cnt Range Seed Keep Body.
destruct(classic(Yl u(YhD log(cnt-n2w 1)%w)0=Word address))as[Target|Other].
{ exact(YeKg u v tx floor log buf address prior cnt(path_mapped _ _ _ _ M Visit)Tx Ord Low ltac:(lia)Cnt Seed Target Body). }
destruct(YeXZ u tx floor log buf address prior _ Seed)as(hp&outer&rows&Registry&Grow&Id&Dir&Ptr&Keys&Inner&W32).
pose proof(path_mapped _ _ _ _ M Visit)as Mu;pose proof Dir as(_&_&_&_&_&_&J&_& (R&L&_) &_).
pose proof(Yjm u hp outer _ _ R(or_introl(conj eq_refl eq_refl)))as Header.
assert(TxEnd:w2n tx+72<=w2n hp)by(rewrite<-Id in Ord;lia).
destruct(YeJW u v log cnt(proj1 Mu)J Cnt(proj1 Range)Body)as(en&fin&out&T&K&Before&After&Branch).
pose proof(YeJh s u log(w2n cnt)(w2n n)A Hist ltac:(lia)Cap ltac:(pose proof(w2n_lt hp);lia) (fun x Cell=>Keep x(or_intror Cell)))as Current.
assert(Lt:w2n(cnt-n2w 1)%w<w2n cnt)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cnt);lia);change(w2n cnt-1<w2n cnt);lia).
destruct(Current _ Lt)as(tab&key&val&Tab0&Key0&Val0&Allowed).
rewrite Tab0 in T;rewrite Key0 in K;assert(Distinct:tab<>address)by(congruence).
assert(Off:~Ya en(strlit "t")address).
{ unfold Ya;rewrite T;intro E;injection E as E;congruence. }
pose proof(YeJR u en tx hp log buf outer rows _ Dir TxEnd Before)as Den.
assert(Entry:YeJm s en tx log).
{ intros x Cell;exact(eq_trans(f_equal(fun z:state 64 F=>memory z x)Before)(Keep x Cell)). }
assert(Mem:memory en=memory u)by(exact(f_equal(@memory 64 F)Before)).
assert(HistEn:YYs en tx log(w2n cnt)hp rows)by(unfold YYs,YlN,Yl;rewrite Mem;exact Inner).
assert(RecT:Yl en(YhD log(cnt-n2w 1)%w)0=Word tab)by(unfold Yl;rewrite Mem;exact Tab0).
assert(RecK:Yl en(YhD log(cnt-n2w 1)%w)8=Word key)by(unfold Yl;rewrite Mem;exact Key0).
assert(Result:exists top rs,w2n hp<=w2n top/\(forall ptr,Ygu rs ptr<->Ygu rows ptr) /\ YnB fin tx top log buf outer rs/\YeJm en fin tx log/\YYs fin tx log(w2n(cnt-n2w 1)%w)top rs).
{ destruct Branch as[(At&Del)|(At&SetRun&V)].
all:pose proof(path_mapped _ _ _ _ Mu At)as Me.
- pose proof(Targets true en hp outer rows tab key At Before W32 Den Id Registry Entry Distinct Allowed T K)as Kind.
apply(YeKh en fin tx hp log buf outer rows(w2n cnt)(cnt-n2w 1)%w tab key out Den Tx TxEnd Low ltac:(lia)Me Lt ltac:(lia)HistEn RecT RecK T K).
+destruct Kind as[E|(src&I&EQ)];[left;exact E|right;exists src;auto].
+right;exact Del.
- rewrite Val0 in V;pose proof(Targets false en hp outer rows tab key At Before W32 Den Id Registry Entry Distinct Allowed T K)as Kind.
apply(YeKh en fin tx hp log buf outer rows(w2n cnt)(cnt-n2w 1)%w tab key out Den Tx TxEnd Low ltac:(lia)Me Lt ltac:(lia)HistEn RecT RecK T K).
+destruct Kind as[E|(src&I&EQ)];[left;exact E|right;exists src;auto].
+left;exists val;auto. }
destruct Result as(top&rs&More&Reg&Done&Saved&FinalKeys).
assert(Word:YeJm u v tx log).
{ intros x Cell;change(memory(Yj v)x=memory u x);rewrite After;change(memory fin x=memory u x);rewrite(Saved x Cell);exact(f_equal(fun z:state 64 F=>memory z x)Before). }
assert(Below:w2n(cnt-n2w 1)%w<w2n cnt)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n cnt);lia);change(w2n cnt-1<w2n cnt);lia).
split;[exact Word|];exists top,outer,rs;refine(conj _(conj(N.le_trans _ _ _ Grow More)(conj Id(conj(YeJQ fin v _ _ _ _ _ _ After Done)(conj _(conj _ _)))))).
- intro p;rewrite Reg;apply Registry.
- pose proof(YeJX u v log(w2n cnt)outer rows ltac:(lia)ltac:(pose proof(w2n_lt hp);lia) (fun x Cell=>Word x(or_intror Cell))Ptr)as Pres.
intros i I Target Flag;destruct(Pres i ltac:(lia)Target Flag)as(p&E&O);exists p;split;[exact E|apply(proj2(Reg p));exact O].
- refine(YM0 u v log(w2n(cnt-n2w 1)%w) (w2n cnt)hp top outer outer ltac:(lia)eq_refl _ _ Keys).
+intros i off I Offs;destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(Pos&End).
unfold Yl;apply Word;right;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);destruct Offs;lia.
+intros k0 Region;exact(YeJN hp outer k0 top Region More).
- unfold YYs,YlN,Yl in FinalKeys|-*;rewrite(f_equal(@memory 64 F)After:memory v=memory fin);exact FinalKeys.
Qed.
  End Qaz4.
Module QRJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU Qw8 Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QII QjN QCF SiteTracker QMj QdO QOU Qac QNe QAQ Qxr.
Import Qab Qau QP6 Qit QQ QQ0 QQE QR8 QMn Qw8 QKh QDN Qu3 QOm QaP QSe QPq QSo QQJ QR2 QSg QSz QPR QRz QOv QSC QFL QSI Qaz4.
Local Opaque Yi guestAst evaluate.
Definition YeXb {F}(e w:state 64 F)tx floor log buf address prior(rn:word 64):=reached(Yh guestFn_state_restore)e YEF w/\memaddrs w=memaddrs e/\ exists count,w2n count<=w2n rn/\FLOOKUP(globals w)journal_key=Some(ValWord count) /\YeJm e w tx log/\ YQy w tx floor log buf address prior(w2n count).
  Theorem YeXc {F}(e:state 64 F)(Q:state 64 F->Prop)tx floor log buf address prior rn(A:word 64->word 64->Prop):mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbO ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YQy e tx floor log buf address prior(w2n rn) ->Yty e log(w2n rn)A -> (forall x y,Yj y=Yj x ->Q x ->Q y) ->Q e -> (forall w count,witer Qng.journal_guard journal_body e w ->YeXb e w tx floor log buf address prior rn ->Q w ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->forall(deleting:bool)en hp outer rows tab key,reached journal_body(dec_clock w)(Yh(if deleting then guestFn_htab_del else guestFn_htab_set))en ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->(forall r,List.In r rows ->Yau r=32) ->YnB en tx hp log buf outer rows ->Yq outer=address -> (forall ptr,Ygu rows ptr<->Ygu prior ptr) ->YeJm e en tx log ->tab<>address ->A tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (YeJb en tx hp log outer rows \/exists src,List.In src rows/\tab=Yq src)) -> (forall w count en fin rv(deleting:bool),witer Qng.journal_guard journal_body e w ->YeXb e w tx floor log buf address prior rn ->Q w ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhD log(count-n2w 1)%w)0)) ->FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhD log(count-n2w 1)%w)8)) -> (deleting=false ->exists value,Ya en(strlit "value")value) ->reached journal_body(dec_clock w)(Yh(if deleting then guestFn_htab_del else guestFn_htab_set))en ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->Q fin) ->forall w,witer Qng.journal_guard journal_body e w ->YeXb e w tx floor log buf address prior rn/\Q w.
Proof.
intros M Tx Ord Low Cap N Seed Hist QF Qe TQ Step w Wi.
induction Wi as[|w wv r u Wi IH G Nz Tick B Rr].
- split;[|exact Qe].
split;[change(reached(Seq YEF(panLang.Return(Const(n2w 0))))e YEF e);eapply reached_child;[apply reached_root|apply seq_left_run]|].
split;[reflexivity|exists rn;split;[lia|split;[exact N|split;[intros x _;reflexivity|exact Seed]]]].
- destruct IH as(Hw&Qw);pose proof Hw as(At&Dw&count&Le&Count&Keep&Dir).
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfF journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
assert(Visit:reached(Yh guestFn_state_restore)e journal_body(dec_clock w))by(eapply reached_child;[exact At|exact(while_body_run _ _ _ _ G Nz Tick)]).
destruct(Yaps w wv G Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as Em;subst m.
pose proof(path_mapped _ _ _ _ M Visit)as Mv.
destruct(YeXa e(dec_clock w)u tx floor log buf address prior rn count A M Tx Ord Low Cap Hist ltac:(intros d en hp outer rows tab key At2 Fr2 W2;exact(TQ w count Wi Hw Qw Count ltac:(lia)d en hp outer rows tab key At2 Fr2 W2))Visit Count ltac:(lia)(YeKf w(dec_clock w)_ _ _ _ _ _ _ eq_refl Dir)Keep B)as(Delta&After).
assert(Hu:YeXb e u tx floor log buf address prior rn).
{ split;[exact(reached_child _ _ _ _ _ _ At(while_next_run _ _ _ _ _ _ G Nz Tick B(or_introl eq_refl)))|].
split;[destruct(evaluate_invariants _ _ _ _ B)as(Du&_);rewrite Du;exact Dw|].
exists(count-n2w 1)%w.
split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<=w2n rn);lia|].
split;[exact(YeJV _ _ count Mv Count B)|split;[intros x Cell;exact(eq_trans(Delta x Cell)(Keep x Cell))|exact After]]. }
split;[exact Hu|].
pose proof Dir as(hp&outer&rws&_&_&_&Dr&_).
pose proof Dr as(_&_&_&_&_&_&Jl&_).
pose proof(path_mapped _ _ _ _ M At)as Mw.
destruct(YeJW(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
pose proof(YeJV _ _ count Mv Count B)as Cu.
assert(Cf:FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w))by(rewrite<-(f_equal(@globals 64 F)FrU:globals u=globals fin);exact Cu).
apply(QF fin u FrU).
destruct Branch as[(Reach&Run)|(Reach&Run&Vl)].
+exact(Step w count en fin rv true Wi Hw Qw Count ltac:(lia)FrEn T K ltac:(discriminate)Reach Run Cf).
+refine(Step w count en fin rv false Wi Hw Qw Count ltac:(lia)FrEn T K _ Reach Run Cf).
intros _;lazymatch type of Vl with FLOOKUP _ _=Some(Val ?g)=>exists(theWord g);unfold Ya;rewrite Vl;destruct g;reflexivity end.
Qed.
End QRJ.
Module QSL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QU Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker QMj Qj1 QAQ Qxr.
Import Qab Qau QaC QcN QP6 Qit QQ0 Qat QQE QR8 QMn QKh QDN Qu3 QOm QaP QSe QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QGU QSI QRJ QNe QMU.
Local Opaque Yi guestAst evaluate.
  Theorem YeXd {F}(e w en:state 64 F)tx floor log kbuf address prior rn count bs pl rows n bo arr builder msg fence first hp outer rws tab key:w2n tx+72<=w2n address ->YeXb e w tx floor log kbuf address prior rn ->YeXX w bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->(forall r,List.In r rws ->Yau r=32) ->YnB en tx hp log kbuf outer rws ->Yq outer=address -> (forall ptr,Ygu rws ptr<->Ygu prior ptr) ->YeJm e en tx log ->tab<>address ->Yw9 e tx address prior tab key ->Ya en(strlit "t")tab ->YeJb en tx hp log outer rws \/exists src,List.In src rws/\tab=Yq src.
Proof.
intros Ord Hf(Rw&OH&DE)Count FrEn W32 Dir Id Reg Pres Ne Known T.
destruct Known as[(off&Ioff&_&Sl)|[Eo|Rg]];[|contradiction|].
2:{ right;destruct(proj2(Reg tab)Rg)as(src&I&A&_);exists src;exact(conj I(eq_sym A)). }
left.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be w)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
pose proof Dir as(_&Os&_&Al&He&Lim&_&_& (Ro&OL&Rows&ApR) &_).
assert(Hw:Yn w hp)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE in He;exact He).
pose proof Rw as(hq&old&fresh&warm&Lay).
pose proof Lay as(Hq&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_&Bnd).
pose proof(Ydf w hp hq Hw Hq)as E;subst hq.
destruct(OH hp count Hw Count off Ioff)as(r&Sr&Tr&Ap&_).
assert(Txw:forall o0,o0+8<=72 ->Yl en tx o0=Yl e tx o0).
{ intros o0 O;unfold Yl;apply Pres;left;unfold YC;rewrite Yo by(pose proof(w2n_lt address);lia);lia. }
assert(O8:off+8<=72)by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia).
assert(Er:tab=Yq r).
{ pose proof(Txw off O8)as X;rewrite Sl in X;unfold Yl in X,Sr;rewrite Mem,Sr in X;injection X as X;exact(eq_sym X). }
subst tab.
exists r;split;[exact T|split;[exact(proj1(Yij w en hp r Mem Dom Byt Tr))|]].
pose proof(Y6b w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
assert(Trout:YaR w hp outer)by exact(Yij en w hp outer(eq_sym Mem)(eq_sym Dom)(eq_sym Byt)Ro).
assert(Osw:Yl w tx 32=Word(Yq outer))by(unfold Yl in*;rewrite<-Mem;exact(proj2 Os)).
destruct(YeXK w bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay Osw Trout)as(Io&Dout).
assert(Dirw:YnB w tx hp log kbuf outer rws).
{ pose proof(Yjm _ hp outer _ _ Ro(or_introl(conj eq_refl eq_refl)))as Header.
refine(YeJG en w tx hp hp log kbuf outer rws Dir ltac:(rewrite<-Id in Ord;lia)Hw Al(conj(N.le_refl _)Lim)_(eq_sym Dom)(eq_sym Byt)_).
- intros k Ik;rewrite Gl,FLOOKUP_UPDATE;cbn[List.In]in Ik;destruct Ik as[<-|[<-|[<-|[]]]];reflexivity.
- intros b0 n0 a _ _;rewrite Mem;reflexivity. }
destruct(DE hp outer rws Hw Id Reg Dirw hp old fresh warm Lay)as(Gx&Nx).
intros b len c k Rg0 Seg.
destruct Rg0 as[[(-> & ->)|[So|(r0&I0&S0)]]|(-> & ->)].
- assert(Otx:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
exact(proj2(proj1 Gr r Ir)tx 72 c k Otx Seg).
- exact(proj2 Gr r outer Ir Io(Dout off r Ioff Sr)b len c k So Seg).
- assert(If0:List.In r0(List.filter(fun q=>bool_decide(Yau q=32))rws))by(apply filter_In;split;[exact I0|apply bool_decide_spec;exact(W32 r0 I0)]).
assert(Ir':List.In r(List.filter(fun q=>bool_decide(Yau q=32))rws++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
assert(I0':List.In r0(List.filter(fun q=>bool_decide(Yau q=32))rws++(old++fresh)++warm))by(apply in_or_app;left;exact If0).
exact(proj2 Gx r r0 Ir' I0'(fun E0=>Nx r0 r If0 Ir(eq_sym E0))b len c k S0 Seg).
- exact(Ap log YP c k(conj eq_refl eq_refl)Seg).
Qed.
End QSL.
Module QSP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae.
Import Qac.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw8 Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QII QjN QCF SiteTracker Qac Qxr.
Import Qab Qau QaC QcN QP6 QaK Qit QQ QQ0 Qat QQE QKX QR8 QMn Qw8 QKh QDN Qu3 QOm QaP QSe QPq QMq QSo QQJ QR2 QSg QSz QPR QRz QSC QDe QMx QGU QFL QSI QRJ QSL.
Local Opaque Yi guestAst evaluate.
Theorem YeXe {F}(e w en fin:state 64 F)tx floor log kbuf address prior rn count rv(deleting:bool)bs pl rows n bo arr builder msg fence first:mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbO ->FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YQy e tx floor log kbuf address prior(w2n rn) ->Yty e log(w2n rn)(Yw9 e tx address prior) ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->witer Qng.journal_guard journal_body e w ->YeXb e w tx floor log kbuf address prior rn ->YeXX w bs pl rows n bo arr tx log builder msg fence first kbuf address prior ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->0<w2n count ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhD log(count-n2w 1)%w)0)) ->FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhD log(count-n2w 1)%w)8)) -> (deleting=false ->exists value,Ya en(strlit "value")value) ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord(count-n2w 1)%w) ->YeXX fin bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist LogOwn Before After Wi Hf(Rw&OH&DE)Count Pos FrEn T K V Run Cf.
destruct Hf as(At&Dw&cnt&Le&Cnt&Keep&Dfull).
rewrite Count in Cnt;injection Cnt as Ec;subst cnt.
destruct Dfull as(hp&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&OutSlot&Base&Al&H&Lim&Jl&JC&SD&Owned).
pose proof SD as(Ro&OuterLog&RowsF&ApartR).
set(f32:=List.filter(fun r=>bool_decide(Yau r=32))).
pose proof(DE hp outer rws H Id Reg Dir)as Ext.
assert(InF:forall q,List.In q(f32 rws) <->List.In q rws/\Yau q=32)by(intros q;unfold f32;rewrite filter_In;split;intros(I&B);split;[exact I|apply bool_decide_spec in B;exact B|exact I|apply bool_decide_spec;exact B]).
pose proof(path_mapped _ _ _ _ M At)as Mw.
assert(Me:mapped en)by(split;[exact(eq_trans(f_equal(@code 64 F)FrEn:code en=code w)(proj1 Mw))|exact(eq_trans(f_equal(@memaddrs 64 F)FrEn:memaddrs en=memaddrs w)(proj2 Mw))]).
assert(CapC:w2n count<=YbO)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt(Yq outer));lia).
pose proof(YeJh e(dec_clock w)log(w2n count)(w2n rn)_ Hist Le Cap Fit(fun x Cx=>Keep x(or_intror Cx)))as Hd.
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Hd _ Lt)as(tab&key&old&Tab&Key&_&Known).
assert(Tab':Yl w(YhD log(count-n2w 1)%w)0=Word tab)by exact Tab.
assert(Key':Yl w(YhD log(count-n2w 1)%w)8=Word key)by exact Key.
assert(Tt:Ya en(strlit "t")tab)by(unfold Ya;rewrite T,Tab';reflexivity).
assert(Ken:Ya en(strlit "key")key)by(unfold Ya;rewrite K,Key';reflexivity).
assert(Region:forall r0 hp0,YlN w log(w2n count)hp0 r0 ->Yq r0=tab ->YZU hp0 r0 key).
{ intros r0 hp0 Rk Ea;destruct(Rk _ Lt ltac:(rewrite Tab',Ea;reflexivity))as(k0&K0&G0);rewrite Key' in K0;injection K0 as Ek;subst k0;exact G0. }
assert(DirFin:forall L,Yu9 fin bs pl rows n bo arr tx log builder msg fence first L -> (forall q,List.In q(f32 rws) ->exists q',List.In q' L/\Yq q'=Yq q) ->YeXV fin bs pl rows n bo arr tx log builder msg fence first kbuf address prior).
{ intros L ExtL Cover hpf outerf rwsf Hf Idf Regf Dirf.
apply(YeXS fin _ _ _ _ _ _ _ _ _ _ _ _ L _ ExtL).
- intros q Iq;apply filter_In in Iq as(Iq&Bq);apply bool_decide_spec in Bq.
assert(Rq:Ygu rwsf(Yq q))by(exists q;exact(conj Iq(conj eq_refl Bq))).
destruct(proj2(Reg _)(proj1(Regf _)Rq))as(q0&I0&A0&B0).
destruct(Cover q0(proj2(InF q0)(conj I0 B0)))as(q' &I' &A');exists q';split;[exact I'|rewrite A',A0;reflexivity].
- intros q hq Iq Hq;apply filter_In in Iq as(Iq&_);pose proof Dirf as(_&_&_&_&Hf' &_&_&_& (_&_&RowsFf&_) &_).
pose proof(Ydf fin hpf hq Hf' Hq)as E;subst hq;exact(proj1(proj1(RowsFf q Iq))). }
assert(SameCover:forall q,List.In q(f32 rws) ->exists q',List.In q' (f32 rws) /\Yq q'=Yq q)by(intros q I;exists q;auto).
destruct Known as[(off&Ioff&_&Sl)|[Eo|Rg]].
-   assert(Txe:Yl w tx off=Word tab).
{ unfold Yl;rewrite Keep;[exact Sl|left;unfold YC;rewrite Yo by(pose proof(w2n_lt address);cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
assert(Target:Yl w(YhD log(count-n2w 1)%w)0=Yl w tx off)by(rewrite Tab',Txe;reflexivity).
destruct(OH hp count H Count off Ioff)as(r&Sr&Tr&Ap&HistR).
assert(Er:Yq r=tab)by(rewrite Txe in Sr;injection Sr as E;exact(eq_sym E)).
assert(RfO:Yam fin bs pl rows n bo arr tx log builder msg fence first/\YuM fin tx log).
{ destruct deleting;[exact(YeXI w en fin bs pl rows n bo arr tx log builder msg fence first count rv off Rw OH Before After Low CapC Count Pos FrEn T Me Ioff Target Run Cf)|].
exact(YeXD w en fin bs pl rows n bo arr tx log builder msg fence first count rv off Rw OH Before After Low CapC Count Pos FrEn T K(V eq_refl)Me Ioff Target Run Cf). }
destruct RfO as(Rf&OHf);split;[exact Rf|split;[exact OHf|]].
apply(DirFin(f32 rws));[|exact SameCover].
refine(YeXR w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)r key deleting Rw Ext _ _ _ Before After FrEn ltac:(rewrite Er;exact Tt)Ken V Me Run).
+intros hq o f wa Lay;pose proof Lay as(Hq&_);pose proof(Ydf w hp hq H Hq)as E;subst hq.
exact(Y6b w bs pl rows n bo arr tx log builder msg fence first hp o f wa off r Lay Ioff Sr Tr).
+intros hq Hq;pose proof(Ydf w hp hq H Hq)as E;subst hq;exact Tr.
+intros _ hq Hq;pose proof(Ydf w hp hq H Hq)as E;subst hq;exact(Region r hp HistR Er).
-   assert(Er:Yq outer=tab)by(rewrite Id;exact(eq_sym Eo)).
assert(Os:Yl w tx 32=Word(Yq outer))by exact(proj2 OutSlot).
assert(Target:Yl w(YhD log(count-n2w 1)%w)0=Yl w tx 32)by(rewrite Tab',Os,Er;reflexivity).
assert(TrW:forall hq,Yn w hq ->YaR w hq outer)by(intros hq Hq;pose proof(Ydf w hp hq H Hq)as E;subst hq;exact Ro).
assert(Ap:Yav(fun b n0=>b=log/\n0=YP)outer)by exact(YJ3 w hp log outer Ro OuterLog).
assert(HW:forall hq,Yn w hq ->YlN w log(w2n count)hq outer)by(intros hq Hq;pose proof(Ydf w hp hq H Hq)as E;subst hq;exact Keys).
destruct(YeXL w en fin bs pl rows n bo arr tx log builder msg fence first count rv outer deleting Rw OH Before After Low CapC Count Pos Os TrW Ap HW FrEn T K V Me Target Run Cf)as(Rf&OHf).
split;[exact Rf|split;[exact OHf|]].
apply(DirFin(f32 rws));[|exact SameCover].
refine(YeXR w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)outer key deleting Rw Ext _ TrW _ Before After FrEn ltac:(rewrite Er;exact Tt)Ken V Me Run).
+intros hq o f wa Lay;pose proof Lay as(Hq&_);pose proof(Ydf w hp hq H Hq)as E;subst hq.
exact(proj1(YeXK w bs pl rows n bo arr tx log builder msg fence first hp o f wa outer Lay Os Ro)).
+intros _ hq Hq;pose proof(Ydf w hp hq H Hq)as E;subst hq;exact(Region outer hp Keys Er).
-   destruct(proj2(Reg tab)Rg)as(src&Isrc0&Asrc&Bsrc).
assert(Isrc:List.In src(f32 rws))by exact(proj2(InF src)(conj Isrc0 Bsrc)).
assert(Ts':Ya en(strlit "t")(Yq src))by(rewrite Asrc;exact Tt).
destruct(YeXF w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)src key deleting Rw OH Ext Isrc LogOwn Before After Low CapC Count Pos FrEn Ts' Ken V Me Run Cf)as(Rf&OHf).
split;[exact Rf|split;[exact OHf|]].
destruct(YeXH w en fin bs pl rows n bo arr tx log builder msg fence first count rv(f32 rws)src key deleting Rw Ext Isrc ltac:(intros hq Hq;pose proof(Ydf w hp hq H Hq)as E;subst hq;exact(proj1(RowsF src Isrc0)))ltac:(intros _ hq Hq;pose proof(Ydf w hp hq H Hq)as E;subst hq;exact(Region src hp(proj2(Inner src Isrc0))Asrc))Before After FrEn Ts' Ken V Me Run)as(r' &Ida&ExtF).
apply(DirFin _ ExtF).
intros q Iq;destruct(bool_decide(Yq q=Yq src))eqn:B.
+apply bool_decide_spec in B;exists r';split;[left;reflexivity|rewrite Ida,B;reflexivity].
+exists q;split;[right;apply filter_In;split;[exact Iq|rewrite B;reflexivity]|reflexivity].
Qed.
  End QSP.
Module QQ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 QnD Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw8 Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker.
Import Qab Qau QaC Qbi QcN QP6 QaK Qit QQ QQ0 QB7 QrE Qat QQE QKX QR8 Qfk Qlc Qw8 QKh QDN Qu3 QOm QaP QPq QJw QMq QtM QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QoK.
Local Opaque Yi guestAst evaluate.
Theorem YeXf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r)key(Yau r) ->Yav(fun b n0=>b=log/\n0=YP)r ->88<=w2n log ->w2n log+YP<=w2n hp ->c<=YbO ->YlN s log c hp r ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ exists stop r',Yn t stop/\w2n hp<=w2n stop/\Yq r'=Yq r/\YaR t stop r' /\ YlN t log c stop r' /\Yav(fun b n0=>b=log/\n0=YP)r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split;[exact(YeX6 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit JK M T K V Run)|].
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off I Off;unfold Yl;apply(YIf s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(Yy7 log i ltac:(lia)Fit)as(Pos&End).
exists log,YP;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(YfK _ r)Away log YP(conj eq_refl eq_refl)).
- unfold YC;rewrite Yo by lia;destruct Off as[->| ->];lia. }
destruct(YpX s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(YeIc s t hp r key value ret R H Al Limit JK M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(Yrw t hp stop r(proj1 Span)Same)|]]]].
split;[exact(YM0 s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>YeJN hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(YM0 s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame(fun k Rg=>YeJO t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(YeX8 t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(YeX8 t X r hp stop ns ord AX BX Grown).
Qed.
Lemma YeXg {F}(w fin:state 64 F)tx log hp count stop c:Yn w hp ->FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n c<=w2n count ->YuM w tx log ->Yn fin stop ->w2n hp<=w2n stop ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->memaddrs fin=memaddrs w ->be fin=be w -> (forall off r0,List.In off[16;48;64] ->Yl w tx off=Word(Yq r0) ->YaR w hp r0 ->forall b len x,YV r0 b len ->YC b len x ->memory fin x=memory w x) -> (forall o0,o0+8<=72 ->Yl fin tx o0=Yl w tx o0) -> (forall i o0,w2n i<w2n count ->(o0=0 \/o0=8) ->Yl fin(YhD log i)o0=Yl w(YhD log i)o0) ->YuM fin tx log.
Proof.
intros H Count Le OH Pst Grow Cf D B SegKeep TxKeep JKeep hp' jn' H' C' off Ioff.
pose proof(Ydf fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
destruct(OH hp count H Count off Ioff)as(r0&S0&T0&A0&K0).
exists r0;split;[rewrite TxKeep by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia);exact S0|].
split;[exact(Yrw fin hp stop r0 Grow(YeU w fin hp r0 T0 D B(SegKeep off r0 Ioff S0 T0)))|].
split;[exact A0|].
refine(YM0 w fin log(w2n c)(w2n count)hp stop r0 r0 Le eq_refl _(fun k Rg=>YeJN hp r0 k stop Rg Grow)K0).
intros i o0 I Oo;exact(JKeep i o0 ltac:(lia)Oo).
Qed.
Import QKh.
  Theorem YeXh {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first c rv off key value:Yam en bs pl rows n bo arr tx log builder msg fence first ->YuM en tx log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n c<=YbO ->FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] -> (forall hp r,Yn en hp ->Yl en tx off=Word(Yq r) ->YaR en hp r ->YpU(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc5(table_arrays_at r))(table_stride r)key(Yau r)) ->Ya en(strlit "t")(theWord(Yl en tx off)) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->mapped en ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\YuM fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Ioff RQ T0 K V Me Run Cf.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&ND&Bnd).
destruct(OH hp c H Count off Ioff)as(r&Sr&Tr&Ap&Hist).
assert(T:Ya en(strlit "t")(Yq r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+YP<=w2n hp)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y6b en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YoM base bytes(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r) ->YC base bytes a ->memory fin a=memory en a).
{ intros base bytes a B1 B2 B3 Out Cell;apply(YIf en fin hp r key value rv a(proj1 Tr)H Lim Me T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yl fin tx o0=Yl en tx o0).
{ intros o0 O;unfold Yl;destruct(Bnd tx 72 Otx)as(L1&L2&L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(YfK _ r)ApO tx 72 Otx)|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->Yl fin(YhD log i)o0=Yl en(YhD log i)o0).
{ intros i o0 I Oo;unfold Yl;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
apply(FS log YP);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(YfK _ r)Ap log YP(conj eq_refl eq_refl))|].
unfold YC;rewrite Yo by lia;destruct Oo as[->| ->];lia. }
destruct(YeXf en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields(match off with 16=>Build_record_table 16 20 24 32|48=>Build_record_table 48 32 32 8|_=>Build_record_table 64 52 56 8 end)r hp key value rv(w2n c)Rw ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)ltac:(cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)Tr H Al Lim(RQ hp r H Sr Tr)Ap Low LogHp Cap Hist Me T K V Run)as(Rf&stop&r' &Pst&Grow&Ida&Tf&Kf&ApJ' &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(Ydf fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp c H Count off2 Ioff2)as(r2&Sr2&Tr2&Ap2&Hist2).
pose proof(Y6b en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(YeXB en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f48&f64&_&_&_&S16&S48&S64&D1&D2&D3).
pose proof(YeXC en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+apply(Yrw fin hp stop r2 Grow).
apply(YeU en fin hp r2 Tr2 Dfin Bfin).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L&W&Wide&Rep).
destruct(YcI en hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exact(FS b len x Lb Ln Eb(proj1(YfK _ r)A12 b len Seg)Cell).
+split;[exact Ap2|].
refine(YM0 en fin log(w2n c)(w2n c)hp stop r2 r2(N.le_refl _)eq_refl _(fun k Rg=>YeJN hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
End QQ1.
Module QSf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs Qag ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qa7 Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qa7 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker.
Import Qab Qau Qbi QcN QP6 Qa7 Qag QQ0 Qat QQE QKX QR8 Qfk Qlc QKh QDN Qu3 QOm QaP QPq QSo QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 Qit Qsx.
Local Opaque Yi guestAst evaluate.
  Lemma YeXi {F}(s z en:state 64 F)tx log hp top n:YuM s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord n) ->Yn s hp ->Yyo s z hp log ->memaddrs z=memaddrs s ->be z=be s ->Yn z top ->w2n hp<=w2n top ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n hp -> (forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)top outer) ->Yj en=Yj(set_global journal_key(ValWord(n+n2w 1)%w)z) ->w2n n+1<dimword 64 ->YuM en tx log.
Proof.
intros OH Cs Hs Older Dz Bz Hz Grow LogTx TxHp RetZ FrEn Fit hq jn Hq Cq off Ioff.
assert(Mem:memory en=memory z)by exact(f_equal(@memory 64 F)FrEn).
assert(Dom:memaddrs en=memaddrs z)by exact(f_equal(@memaddrs 64 F)FrEn).
assert(Byt:be en=be z)by exact(f_equal(@be 64 F)FrEn).
assert(Gl:globals en=globals z|+(journal_key,ValWord(n+n2w 1)%w))by exact(f_equal(@globals 64 F)FrEn).
assert(Hen:Yn en top)by(unfold Yn in*;rewrite Gl,FLOOKUP_UPDATE;exact Hz).
pose proof(Ydf en top hq Hen Hq)as E;subst hq.
rewrite Gl,FLOOKUP_UPDATE in Cq;injection Cq as Ej;subst jn.
destruct(OH hp n Hs Cs off Ioff)as(r&Sr&Tr&Ap&Hist).
assert(Keep:forall b len x,(forall c k,YV r c k ->True) ->w2n b+len<=w2n hp ->YU b len log YP ->YC b len x ->memory en x=memory s x).
{ intros b len x _ Bl Sp Cell;rewrite Mem;apply Older;[unfold YC in Cell;lia|intro Q;unfold YU,YC in*;lia]. }
assert(O8:off+8<=72)by(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia).
exists r;split.
- unfold Yl in*;rewrite(Keep tx 72 _(fun _ _ _=>I)TxHp ltac:(unfold YU;lia));[exact Sr|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact Ap|]].
+apply(Yrw en hp top r Grow).
apply(YeU s en hp r Tr ltac:(rewrite Dom;exact Dz)ltac:(rewrite Byt;exact Bz)).
intros b len x Seg Cell;destruct(proj1 Tr)as(L&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exact(Keep b len x(fun _ _ _=>I)Eb(YeLn _ _ _ _(Ap log YP b len(conj eq_refl eq_refl)Seg))Cell).
+assert(Wn:w2n(n+n2w 1)%w=w2n n+1)by(rewrite Yo by lia;reflexivity).
rewrite Wn;refine(YM0 z en log(w2n n+1)(w2n n+1)top top r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)(RetZ r Tr Hist)).
intros i o0 _ _;unfold Yl;rewrite Mem;reflexivity.
Qed.
Import Qw5 Qag Qa7.
Definition YeXj f:=Ydx f&&negb(existsb(fun m=>bool_decide(f=strlit m))["state_fresh_tx";"jset";"jdel";"state_restore";"process_withdrawals";
"set_account";"set_storage";"destroy_storage";"set_transient_storage";"set_code";"frame_epilogue";"finish_child";"process_message";"process_create_message";
"process_unchecked_system_transaction";"process_checked_system_transaction";"process_transaction";"execute_block";"destroy_account";"modify_state_commit";
"clear_account_preserving_balance";"op_sstore";"op_tstore";"set_delegation";"run_frames";"start_child";"create_finish";"process_message_call";
"process_general_purpose_requests";"move_ether";"create_ether";"set_account_balance";"increment_nonce";"op_dispatch";"depth0_prepare";"generic_create";
"generic_call";"op_selfdestruct";"frame_prologue";"op_create";"op_create2";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";"frame_start"]).
Example jn_set_check:forallb(Qag.entry_ok journal_key YeXj)(functions guestAst) &&keeps_key journal_key YeXj(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeXk {F}(en u:state 64 F)r:code en=Yi ->evaluate(Yh guestFn_htab_set,en)=(r,u) ->FLOOKUP(globals u)journal_key=FLOOKUP(globals en)journal_key.
Proof. intros C Run;pose proof jn_set_check as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yap _ _ Closed(_,en)C Checked _ _ Run). Qed.
Lemma YeXl {F}(x y:state 64 F)tx log:memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->YuM x tx log ->YuM y tx log.
Proof.
intros Mem Gl Dom Byt Hx hp jn H C off Io.
destruct(Hx hp jn ltac:(unfold Yn in*;rewrite<-Gl;exact H)ltac:(rewrite<-Gl;exact C)off Io)as(r&S&T&A&K).
exists r;split;[unfold Yl in*;rewrite Mem;exact S|split;[exact(Yij x y hp r Mem Dom Byt T)|split;[exact A|]]].
refine(YM0 x y log(w2n jn)(w2n jn)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)K).
intros i o0 _ _;unfold Yl;rewrite Mem;reflexivity.
Qed.
Lemma YeXm {F}(z z1:state 64 F)nj:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord nj) ->evaluate(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]),z)=(None,z1) ->Yj z1=Yj(set_global journal_key(ValWord(nj+n2w 1)%w)z) /\locals z1=locals z/\code z1=code z.
Proof.
intros N E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
assert(Ad:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(nj+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite Ad in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
split;[reflexivity|split;reflexivity].
Qed.
  Lemma YeXn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)).
Proof. vm_compute;reflexivity. Qed.
Example jn_del_check:forallb(Qag.entry_ok journal_key YeXj)(functions guestAst) &&keeps_key journal_key YeXj(Yh guestFn_htab_del)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeXo {F}(en u:state 64 F)r:code en=Yi ->evaluate(Yh guestFn_htab_del,en)=(r,u) ->FLOOKUP(globals u)journal_key=FLOOKUP(globals en)journal_key.
Proof. intros C Run;pose proof jn_del_check as Ck;apply andb_true_iff in Ck as[Closed Checked];exact(Yap _ _ Closed(_,en)C Checked _ _ Run). Qed.
End QSf.
Module Qaz5.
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
Import QT QZ QaZd QaX QaP Qaa Qbe QaE Qw8 QDB QaM QJ Qab QN Qa1.
Import alignment.
Import Qaa QT QaE Qw8 QbL QJ Qab QN.
Import Qaxd Qaxe QDB Qau QZ Qarh Qaxj Qit.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeXp {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbO ->w2n log+YP<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->reached root start(Ye2j deleting tail)s ->evaluate(Ye2j deleting tail,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ globals z=globals s/\Ye2f z(YhD log n)table copy(Ye2h deleting flag)old/\ (forall i off,w2n i<w2n n ->off+8<=32 ->Yl z(YhD log i)off=Yl s(YhD log i)off) /\YvZ(Yd2m(YhD log n))(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd2r s log n J N)as Addr.
unfold Ye2j in At,Run.
destruct(YC8 _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Sh&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YhD log n))s)in*.
destruct(Yy7 log n Room Fit)as(Pos&End).
destruct(Ye2i root start en last deleting tail(YhD log n)table copy flag old ret ltac:(lia)ltac:(apply YaT)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)as(z&Next&Final&Names&Payload&Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
split;[|exact Away].
intros i off Earlier Size;destruct(Yy7 log i ltac:(lia)Fit)as(I&Ei).
unfold Yl;apply Away;unfold Yd2m;rewrite Yo by lia;lia.
Qed.
End Qaz5.
Module QSM.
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
Import Qaj Qbc QT QZ QaZd QaD QaX QuS QaP Qaa QaN QKP QU Qbe QaE QaZc Qw8 QDB QaM QQ QJ Qab QN Qa1 Qae Qad.
Import alignment.
Import Qaa QMq Qbc QaD QT Qaan QU QaE Qw8 QQ QbL QJ Qab Qfn QN Qae Qad.
Import QKX QKP Qaxg Qaxd Qaao Qaxe QDB Qaj Qau QcN QZ Qarh Qaxj Qit Qyo Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeXq {F}(s t:state 64 F):=forall arg,List.In arg[strlit "t";strlit "key";strlit "value"] ->FLOOKUP(locals t)arg=FLOOKUP(locals s)arg.
Lemma YeXr {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->reached root start(Yd2k(Ye2g deleting)tail)s ->evaluate(Yd2k(Ye2g deleting)tail,s)=(Some(panSem.Return ret),t) ->exists z,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),t) /\locals z=locals s/\globals z=globals s/\Ye2f z slot table copy(Ye2h deleting flag)old/\ YvZ(Yd2m slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:Ye2g deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(Ye2h deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[Ye2h eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[Yd2k fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At=>let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in destruct(YaE(Store(Yd2j off)exp)_ st t ret eq_refl Run)as(u&Write&Tail);let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;let A:=fresh "Address" in assert(A:eval st(Yd2j off)=Some(ValWord(slot+n2w off)%w))by(apply Yd2n;unfold Ya in*;repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;exact R);let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;reflexivity]);let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(YbmL _ _ _ _ _ _ A V Write)as(_&Hit&Miss);let Global:=fresh "G" in pose proof(proj2(Ybm _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(Ybm _ _ _ _ Write))as Eq;clear Run At Write A V)in repeat lazymatch goal with Run:evaluate(Seq(Store(Yd2j ?off)?e)?q,?st)=_,At:reached ?root ?start(Seq(Store(Yd2j ?off)?e)?q)?st|- _=>lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e(Ye2h deleting flag)Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z,Ev:evaluate(tail,?z)=_|- _=>exists z;refine(conj At(conj Ev(conj _(conj _(conj _ _)))))end.
all:try solve[congruence].
all:try solve[unfold Ye2f,Yl;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a|- memory ?v ?addr=_=>rewrite H by(intro E;apply(f_equal(@w2n 64))in E;rewrite !Yo in E by lia;lia)end]].
all:intros a Outside;unfold Yd2m in Outside;repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a|- memory ?v ?addr=_=>rewrite H by(intros ->;apply Outside;rewrite Yo by lia;lia)end].
Qed.
Theorem YeXs {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbO ->w2n log+YP<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->reached root start(Ye2j deleting tail)s ->evaluate(Ye2j deleting tail,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ globals z=globals s/\Ye2f z(YhD log n)table copy(Ye2h deleting flag)old/\ (forall i off,w2n i<w2n n ->off+8<=32 ->Yl z(YhD log i)off=Yl s(YhD log i)off) /\YvZ(Yd2m(YhD log n))(memory s)(memory z) /\YeXq s z.
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd2r s log n J N)as Addr.
unfold Ye2j in At,Run.
destruct(YC8 _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Sh&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YhD log n))s)in*.
destruct(Yy7 log n Room Fit)as(Pos&End).
destruct(YeXr root start en last deleting tail(YhD log n)table copy flag old ret ltac:(lia)ltac:(apply YaT)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)as(z&Next&Final&Loc&Names&Payload&Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
split;[|split;[exact Away|]].
2:{ intros arg I;rewrite Loc;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
intros i off Earlier Size;destruct(Yy7 log i ltac:(lia)Fit)as(I&Ei).
unfold Yl;apply Away;unfold Yd2m;rewrite Yo by lia;lia.
Qed.
Theorem YeXt {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbO ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->aligned 3 hp ->reached root start(YeJx deleting tail)s ->evaluate(YeJx deleting tail,s)=(Some(panSem.Return ret),t) ->exists bytes z fin,eval s Yd2u=Some(ValWord bytes) /\reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n hp+w2n bytes<=w2n(Yab hp bytes)<=w2n Yy/\Yn z(Yab hp bytes) /\(forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)(Yab hp bytes)outer) /\Yyo s z hp log/\globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes)) /\YeXq s z.
Proof.
intros M H Fit LogEnd J N Room T O Align At Run.
unfold YeJx in At,Run.
destruct(YC8 _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Ycyz _ root start en last hp bytes ret M H Fit ltac:(apply YaT)Visit Ev)as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yl mid(YhD log i)off=Yl s(YhD log i)off).
{ intros i off In Size;destruct(Yy7 log i ltac:(lia)Bound)as(Pos&End).
unfold Yl;apply W;left;rewrite Yo by lia;lia. }
destruct(YeXs root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Fz&Names& (Target&Copy&_) &Keep&Away&ArgsZ).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold Yn;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
split;[|split;[|split;[exact(eq_trans Names G)|]]].
3:{ intros arg I;rewrite(ArgsZ arg I),L;unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
2:{ intros a Low Out;rewrite(Away a);[exact(W a(or_introl Low))|].
unfold Yd2m;destruct(Yy7 log n Room Bound);lia. }
intros outer Row Past i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key&K0&Reg);exists key;split.
+rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+exact(YeJN hp outer key(Yab hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(YeJM s hp outer(Yab hp bytes)Row Align).
+unfold Yab;apply aligned_align.
+rewrite Id in T;rewrite<-(YeKE s hp outer bytes Row T Read);exact Span.
Qed.
Theorem YeXu {F} root(start s t:state 64 F)hp log n tab ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->aligned 3 hp ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top z fin,reached root start YGW z/\evaluate(YGW,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n n<YbO/\w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\(forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)top outer) /\Yyo s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\YeXq s z.
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_set_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIh v(YUH _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
destruct(YaE journal_guard Yd2v b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd2q b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbO)in Room.
assert(V:reached root start Yd2v b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(YeXt root start b last false YGW hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe&Older&Globals&Params).
assert(Post:(forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)(Yab hp bytes)outer) /\Yyo s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes)) /\YeXq s z).
{ split;[intros r Row Past;apply(Safe r(Yij s b hp r Mem Dom Byte Row));unfold YlN,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(YbJ _ _ _ _ Next')(eq_sym(YbJ _ _ _ _ At)))|split;[exact(eq_trans(Qyo.reached_byte_order _ _ _ _ Next')(eq_sym(Qyo.reached_byte_order _ _ _ _ At)))|split;[rewrite Globals,G;reflexivity|intros arg I;rewrite(Params arg I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity]]]. }
exists(Yab hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Post))))))).
- lia.
- unfold Yab;apply aligned_align.
Qed.
Theorem YeXv {F} root(start s t:state 64 F)hp log n tab ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->aligned 3 hp ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) -> (Yx t=Yx s) \/exists top z fin,reached root start YMV z/\evaluate(YMV,z)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\w2n n<YbO/\w2n hp<=w2n top<=w2n Yy/\aligned 3 top/\Yn z top/\(forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)top outer) /\Yyo s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top) /\YeXq s z.
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_delete_shape in Run,At.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YIh v(YUH _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YI _ _ _ _ Get M)).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Early:Yj last=Yj b ->Yx t=Yx s).
{ intro Fm;change(Yx(Yj t)=Yx s);rewrite End,Fm;change((memory mid,globals mid)=(memory s,globals s));rewrite Mem,Gl;reflexivity. }
destruct(classic(x=n2w 0))as[Zero|Positive].
{ left;apply Early;subst x;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn Y5p)in Body;cbn[Y5p YeK2 evaluate_body eval]in Body;rewrite Old in Body;rewrite(evaluate_eqn(panLang.Return _))in Body.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals b)=(Some(panSem.Return ret),last))in Body;injection Body as _<-;reflexivity. }
destruct(YeK4 root start b last ret Next Body)as[Same|(Visit&Work)];[left;exact(Early Same)|right].
destruct(YaE YeK0 Y1i b last ret eq_refl Work)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(YeK1 b u(n2w YbO)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbO)in Room.
assert(V:reached root start Y1i b)by(eapply reached_child;[exact Visit|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(YeXt root start b last true YMV hp log n tab(Word x)(Word y)ret Mb ltac:(unfold Yn;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe&Older&Globals&Params).
assert(Post:(forall outer,YaR s hp outer ->YlN s log(w2n n)hp outer ->YlN z log(w2n n+1)(Yab hp bytes)outer) /\Yyo s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes)) /\YeXq s z).
{ split;[intros r Row Past;apply(Safe r(Yij s b hp r Mem Dom Byte Row));unfold YlN,Yl;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(YbJ _ _ _ _ Next')(eq_sym(YbJ _ _ _ _ At)))|split;[exact(eq_trans(Qyo.reached_byte_order _ _ _ _ Next')(eq_sym(Qyo.reached_byte_order _ _ _ _ At)))|split;[rewrite Globals,G;reflexivity|intros arg I;rewrite(Params arg I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[<-|[<-|[<-|[]]]];reflexivity]]]. }
exists(Yab hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Post))))))).
- lia.
- unfold Yab;apply aligned_align.
Qed.
End QSM.
Module QTq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN QQ SiteTracker QJ QU QaK Qw8 Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker.
Import Qab Qau QaC Qbi Qcy QcN QP6 QaK QQ QQ0 QB7 QrE Qat QQE QKX QR8 Qfk QKh QDN Qu3 QOm QPq.
Import QQJ QR2 QSg QSz QPR QRz QSC QSI QRJ QSL QSP QMn QSe QQ1 Qit QSf QSM Qw8 QSo Qpt Qsj QmE QaP.
Local Opaque Yi guestAst evaluate.
  Theorem YeXw {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first c rv off:Yam en bs pl rows n bo arr tx log builder msg fence first ->YuM en tx log ->w2n log+YP<=w2n tx ->w2n c<=YbO ->FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] ->Ya en(strlit "t")(theWord(Yl en tx off)) ->mapped en ->evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\YuM fin tx log.
Proof.
intros Rw OH After Cap Count Ioff T0 Me Run Cf.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&ND&Bnd).
destruct(OH hp c H Count off Ioff)as(r&Sr&Tr&Ap&Hist).
assert(Ten:Ya en(strlit "t")(Yq r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+YP<=w2n hp)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y6b en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
set(row:=match off with 16=>Build_record_table 16 20 24 32|48=>Build_record_table 48 32 32 8|_=>Build_record_table 64 52 56 8 end).
assert(Irow:List.In row(owner_rows transaction_fields))by(unfold row;cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto).
assert(Field:Yl en(owner_record transaction_fields bs tx msg)(record_offset row)=Word(Yq r))by(unfold row;cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr).
destruct(Yd4W en fin hp r rv(proj1 Tr)(proj2 Tr)(proj1 Me)Ten Run)as(Cont&Link).
destruct(Yd3X en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row(Yq r)rv Rw Irow Field Me Ten Run)as(Rf&_&_).
{ intros _ hq r0 Hq Rep Rd;pose proof(Ydf en hp hq H Hq)as E;subst hq.
destruct Rep as((_&S0) &_);rewrite Field in S0;injection S0 as E0.
rewrite(Ya9 en hp hp r0 r Rd(proj1 Tr)(eq_sym E0));exact Cont. }
split;[exact Rf|].
pose proof(YwH en fin r hp rv(proj1 Tr)(proj1 Me)Ten Run)as Writes.
assert(Keep:forall b len x,(forall c0 k,YV r c0 k ->YU b len c0 k) ->YC b len x ->memory fin x=memory en x).
{ intros b len x A Cell;apply Writes;intros(c0&k&Seg&Cin);pose proof(A c0 k Seg)as Sp;unfold YU,YC in*;lia. }
assert(Hfin:Yn fin hp).
{ unfold Yn in*;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact H. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
assert(Otx:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yl fin tx o0=Yl en tx o0).
{ intros o0 O;unfold Yl;apply(Keep tx 72);[intros c0 k Seg;exact(ApO tx 72 c0 k Otx Seg)|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);destruct(Bnd tx 72 Otx);lia. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->Yl fin(YhD log i)o0=Yl en(YhD log i)o0).
{ intros i o0 I Oo;unfold Yl;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
apply(Keep log YP);[intros c0 k Seg;exact(Ap log YP c0 k(conj eq_refl eq_refl)Seg)|].
unfold YC;rewrite Yo by lia;destruct Oo as[->| ->];lia. }
intros hp' jn' H' C' off2 Ioff2.
pose proof(Ydf fin hp hp' Hfin H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r;split;[rewrite TxKeep by(exact(O8 off Ioff));exact Sr|].
split;[destruct(proj1 Tr)as(B1&B2&B3&_);exact(conj(conj B1(conj B2(conj B3 Cont)))Link)|split;[exact Ap|]].
refine(YM0 en fin log(w2n c)(w2n c)hp hp r r(N.le_refl _)eq_refl _(fun k Rg=>Rg)Hist).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
- destruct(OH hp c H Count off2 Ioff2)as(r2&Sr2&Tr2&Ap2&Hist2).
pose proof(Y6b en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(YeXB en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f48&f64&_&_&_&S16&S48&S64&D1&D2&D3).
pose proof(YeXC en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split;[apply(YeU en fin hp r2 Tr2 Dfin Bfin);intros b len x Seg Cell;exact(Keep b len x(fun c0 k Sr0=>A12 b len c0 k Seg Sr0)Cell)|].
split;[exact Ap2|].
refine(YM0 en fin log(w2n c)(w2n c)hp hp r2 r2(N.le_refl _)eq_refl _(fun k Rg=>Rg)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
  Theorem YeXx {F}(en fin:state 64 F)tx log c hp g key rv(deleting:bool):YuM en tx log ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)journal_key=Some(ValWord c) ->mapped en ->Ybi en hp g ->Ya en(strlit "t")(Yq g) ->Ya en(strlit "key")key -> (deleting=false ->exists value,Ya en(strlit "value")value) ->88<=w2n tx ->w2n tx+72<=w2n hp ->88<=w2n log ->w2n log+YP<=w2n hp ->w2n c<=YbO ->Yav(fun b n0=>b=tx/\n0=72)g ->Yav(fun b n0=>b=log/\n0=YP)g -> (forall off r0,List.In off[16;48;64] ->Yl en tx off=Word(Yq r0) ->YaR en hp r0 ->Yav(YV r0)g) ->evaluate(Yh(if deleting then guestFn_htab_del else guestFn_htab_set),en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->YuM fin tx log.
Proof.
intros OH H Al Lim Count Me Ready T K V Tx TxHp Low LogHp Cap ApTx ApJ ApOwn Run Cf.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Keep:forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->(forall c0 k,YV g c0 k ->YU b len c0 k) ->YC b len x ->memory fin x=memory en x).
{ intros b len x B1 B2 B3 A Cell.
destruct deleting.
- apply(YwH en fin g hp rv Ready(proj1 Me)T Run);intros(c0&k&Seg&Cin).
pose proof(A c0 k Seg)as Sp;unfold YU,YC in*;lia.
- destruct(V eq_refl)as(value&Vv);apply(YIf en fin hp g key value rv x Ready H Lim Me T K Vv Run).
exists b,len;refine(conj B1(conj B2(conj B3(conj _ Cell)))).
exact(proj1(YfK(fun b0 n0=>b0=b/\n0=len)g)ltac:(intros b0 n0 c0 k[-> ->]Seg;exact(A c0 k Seg))b len(conj eq_refl eq_refl)). }
assert(Post:exists stop,Yn fin stop/\w2n hp<=w2n stop).
{ destruct deleting.
- exists hp;split;[unfold Yn in*;rewrite(Qpt.delete_global_read en fin(strlit "heap_ptr")rv ltac:(cbn;tauto)(proj1 Me)Run);exact H|lia].
- destruct(YpX en fin hp rv Me H Al Lim Run)as(_&stop&Pst&_&Span);exists stop;exact(conj Pst(proj1 Span)). }
destruct Post as(stop&Pst&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
apply(YeXg en fin tx log hp c stop c H Count(N.le_refl _)OH Pst Grow Cf Dfin Bfin).
- intros off r0 Ioff S0 T0 b len x Seg Cell.
destruct(proj1 T0)as(L&W&Wide&Rep);destruct(YcI en hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exact(Keep b len x Lb Ln Eb(fun c0 k Sg=>ApOwn off r0 Ioff S0 T0 b len c0 k Seg Sg)Cell).
- intros o0 O;unfold Yl;apply(Keep tx 72 _ Tx ltac:(lia)TxHp(fun c0 k Sg=>ApTx tx 72 c0 k(conj eq_refl eq_refl)Sg)).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold Yl;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
apply(Keep log YP _ Low ltac:(change(24<=16777216);lia)LogHp(fun c0 k Sg=>ApJ log YP c0 k(conj eq_refl eq_refl)Sg)).
unfold YC;rewrite Yo by lia;destruct Oo as[->| ->];lia.
Qed.
Import QQJ QDN.
  End QTq.
Module QTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu QjN QCF SiteTracker.
Import Qab Qau QP6 QQ0 QQE QR8 QKh QDN Qu3 QOm QPq.
Import QQJ QR2 QSg QSz QPR QRz QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC Qxr.
Local Opaque Yi guestAst evaluate.
  Theorem YeXy {F}(w:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf address prior L:Yu9 w bs pl rows n bo arr tx log builder msg fence first L -> (forall p,Ygu prior p ->exists q,List.In q L/\Yq q=p) ->YeXV w bs pl rows n bo arr tx log builder msg fence first kbuf address prior.
Proof.
intros Ext Cover hp outer rws H Id Reg Dir.
apply(YeXS w _ _ _ _ _ _ _ _ _ _ _ _ L _ Ext).
- intros q Iq;apply filter_In in Iq as(Iq&Bq);apply bool_decide_spec in Bq.
destruct(Cover(Yq q)(proj1(Reg _)(ex_intro _ q(conj Iq(conj eq_refl Bq)))))as(q' &I' &A');exists q';exact(conj I' A').
- intros q hq Iq Hq;apply filter_In in Iq as(Iq&_);pose proof Dir as(_&_&_&_&H' &_&_&_& (_&_&Rows&_) &_).
pose proof(Ydf w hp hq H' Hq)as E;subst hq;exact(proj1(proj1(Rows q Iq))).
Qed.
    End QTH.
Module QTx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX QeK Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qdj Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qit QaE Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu Qng QjN QCF SiteTracker.
Import Qab Qau QaC QP6 QaK QQ0 QQE QR8 QKh QDN Qu3 QOm QPq.
Import QQJ QR2 QSg QSz QPR QRz QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QTH QeK QaT.
Local Opaque Yi guestAst evaluate.
  Theorem YeXz {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->YS bs pl rows n bo arr tx log builder fence first log YP ->FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) -> (forall off,List.In off[16;48;64] ->exists tab,Yl s tx off=Word tab/\Yep s tab) ->YuM s tx log.
Proof.
intros(hq&old&fresh&warm&Lay)LogOwn C0 Empty hp jn H C off Ioff.
pose proof Lay as(Hq&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_).
pose proof(Ydf s hp hq H Hq)as E;subst hq.
rewrite C0 in C;injection C as Ej;subst jn.
destruct(YeXB s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f48&f64&I16&I48&I64&S16&S48&S64&_).
assert(Pick:exists f,List.In f fresh/\Yl s tx off=Word(Yq f)).
{ cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];[exists f16|exists f48|exists f64];auto. }
destruct Pick as(f&If&Sf).
assert(If':List.In f((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact If).
destruct(proj1 Gr f If')as(Ready&ApO).
destruct(Empty off Ioff)as(tab&St&Et).
rewrite Sf in St;injection St as Ea.
exists f;split;[exact Sf|split;[split;[exact Ready|left;rewrite Ea;exact Et]|split]].
- intros b n0 c k[-> ->]Seg;exact(ApO log YP c k LogOwn Seg).
- intros i I;change(w2n(n2w 0:word 64))with 0 in I;lia.
Qed.
  Lemma YeY0 {F}(t:state 64 F)base:forall rws lo hi,records_in_order t base lo hi rws ->forall r,List.In r rws ->exists tab,Yl t base(record_offset r)=Word tab/\Yep t tab.
Proof.
induction rws as[|r0 more IH];intros lo hi Ord r I;[destruct I|].
destruct Ord as(tab&stop&_& (Slot&_& (ks&ns&ord&half&_&_&Em&_)) &_&Rest).
destruct I as[<-|I];[exists tab;exact(conj(proj2 Slot)Em)|exact(IH stop hi Rest r I)].
Qed.
    End QTx.
Module QTI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qae QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qw8 Qit QaE Qad Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QeG QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx QaC Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qaa Qas Qg7.
Import QRu Qng QjN QCF SiteTracker.
Import Qab Qau QaC Qbi QP6 QaK QQ0 Qat QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRz QRJ QSL QMn QSe QQ1 Qit QSf QSM Qw8 QSo QaP QTq QSP QSI QSC QTH QaT QTx QDN QOm Qu3 QeG.
Local Opaque Yi guestAst evaluate.
  Theorem YeY1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first L hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yu9 s bs pl rows n bo arr tx log builder msg fence first L ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ Yu9 t bs pl rows n bo arr tx log builder msg fence first L.
Proof.
intros(hq&old&fresh&warm&Lay)Ext H Pt At Span Gbs Gts Dom Byt Keep.
pose proof Lay as(Hq&_).
pose proof(Ydf s hp hq H Hq)as E;subst hq.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Layt:Yg0 t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YrW s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Gbs Gts Dom Byt).
intros a La;apply Keep;exact(Yt4 s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Lay a La). }
split;[exists stop,old,fresh,warm;exact Layt|].
assert(Gt:Ydd t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Ylx s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;apply Keep;destruct(proj1(proj1 Gr r I))as(B&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End);unfold YC in Cell;lia. }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Ydf t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybi t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yzi t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yzi t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yzi t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
Import QQ1 Qw8.
  Theorem YeY2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop c:Yam s bs pl rows n bo arr tx log builder msg fence first ->YuM s tx log ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->FLOOKUP(globals s)journal_key=Some(ValWord c) ->FLOOKUP(globals t)journal_key=Some(ValWord c) ->w2n c<=YbO ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->(forall x,w2n x+8<=w2n hp ->memory t x=memory s x) ->YuM t tx log.
Proof.
intros Rs OH H Pt Grow Cs Ct Cap Before After Dom Byt Keep.
pose proof Rs as(hq&_&_&_&Hq&_&Lim&_&TxF&FM&MF&FH&_).
pose proof(Ydf s hp hq H Hq)as E;subst hq.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
apply(YeXg s t tx log hp c stop c H Cs(N.le_refl _)OH Pt Grow Ct Dom Byt).
- intros off r0 _ _ T0 b len x Seg Cell;apply Keep;destruct(proj1 T0)as(B&W&Wide&Rep).
destruct(YcI s hp _ _ _ _ Rep B Wide b len Seg)as(_&_&End);unfold YC in Cell;lia.
- intros o0 O;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros i o0 I Oo;unfold Yl;apply Keep;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
rewrite Yo by lia;destruct Oo as[->| ->];lia.
Qed.
End QTI.
Module Qaz6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ Qaq QU Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QP6 QDM QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI QSC QaT QTx QDN QOm Qu3 QTH QTI QjN QCF QRz.
Local Opaque Yi guestAst evaluate.
Definition YeY3:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");Const(n2w 24)]).
Lemma YeY4 {F}(s:state 64 F)e w:eval s(Cmp NotEqual e(Const(n2w 0)))=Some(ValWord w) ->w<>n2w 0 ->exists w1,eval s e=Some(ValWord w1) /\w1<>n2w 0.
Proof.
intros G N;cbn[eval]in G;destruct(eval s e)as[[[w1]| |]|];try discriminate G.
cbn in G;injection G as G;exists w1;split;[reflexivity|].
intro E;subst w1;apply N;rewrite<-G;unfold word_cmp;cbn;reflexivity.
Qed.
Lemma YeY5 {F}(s:state 64 F)q u:lreach panLang.Skip s q u ->q=panLang.Skip.
Proof. induction 1 as[|p s0 q0 u0 R IH C];[reflexivity|subst p;inversion C]. Qed.
  Lemma YeY6 {F}(en u:state 64 F)q f args:lreach(Yh guestFn_frame_epilogue)en q u ->YN q f args ->u=en/\f=strlit "state_restore" /\args=[YeY3] /\ exists flag,eval en(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 160)]))=Some(ValWord flag) /\flag<>n2w 0.
Proof.
intros L Hc;cbn[Yh guestFn_frame_epilogue body]in L.
apply YeE in L;destruct L as[[E0 _]|[L|(m&_&L)]].
- rewrite E0 in Hc;cbn[YN]in Hc;destruct Hc.
- apply YE3 in L;destruct L as[[E0 _]|(w&G&L)];[rewrite E0 in Hc;cbn[YN]in Hc;destruct Hc|].
destruct(negb(bool_decide(w=n2w 0)))eqn:B.
+destruct(call_leaf _ _ _ _ _ L)as(-> & ->);cbn[YN]in Hc;destruct Hc as(<- & <-).
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
apply(YeY4 _ _ w G);intro E;subst w;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B.
+apply YeY5 in L;subst q;cbn[YN]in Hc;destruct Hc.
- apply YeWx in L;subst q;cbn[YN]in Hc;destruct Hc.
Qed.
  Lemma YeY7 {F}(u:state 64 F)b ls rt:code u=Yi ->QJ.entry_call u(strlit "state_restore")[YeY3]b ls rt ->exists w,eval u YeY3=Some(ValWord w) /\b=Yh guestFn_state_restore/\ Ya(set_locals ls(dec_clock u))(strlit "snap")w/\Yj(set_locals ls(dec_clock u))=Yj u.
Proof.
intros C(vs&Args&Lk&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval u YeY3)as[v|]eqn:A;[|discriminate Args];cbn in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite C,Fn in Lk;destruct(_&&_)%bool eqn:Lc in Lk;[injection Lk as<- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct v as[[w]| |];cbn in Sh;try discriminate Sh.
exists w;split;[reflexivity|split;[reflexivity|split;[|reflexivity]]].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
  End Qaz6.
Module QAI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QaP Qao.
Import Qaa QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QaK QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QaK Qw8 Qit QaE Qbb QbL QjN Qkm QeL QCO Qaa Qo3.
Import alignment.
Import QaP Qv8 Qo7 Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas QaE.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QP6 QaK QQ0 QQE.
Import QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM QSo QaP QTq QSP QSI Qxr QaT QTx QDN QOm Qu3 QTH QFL QII QGU QjN QCF QRz Qng Qaz6 QTI QSC QR8 QMU Qj1 QKX Qat Qw8 Qaa Qbs.
Local Opaque Yi guestAst evaluate.
  Definition YsU {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:=exists rn prior L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbO/\ YQy x tx floor log kbuf address prior(w2n rn) /\ Yty x log(w2n rn)(Yw9 x tx address prior) /\ Yam x bs pl rows n bo arr tx log builder msg fence first/\YuM x tx log/\ Yu9 x bs pl rows n bo arr tx log builder msg fence first L/\ (forall p,Ygu prior p ->exists q,List.In q L/\Yq q=p).
Lemma YeY8 {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:Yj y=Yj x ->YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->YsU y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros Fr(rn&prior&L&N&Cap&D&T&R&O&E&Cv).
exists rn,prior,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(YeKf x y _ _ _ _ _ _ _ Fr D).
- change(Yty(Yj y)log(w2n rn)(Yw9(Yj y)tx address prior));rewrite Fr;exact T.
- exact(YeXA x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(YeXT x y _ _ Fr O).
- exact(YeXU x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.
  Lemma YeY9 {F}(x y:state 64 F)(log tx hp i:word 64)off:w2n i<YbO ->w2n log+YP<=w2n tx ->w2n tx<w2n hp ->off+8<=32 -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Yl y(YhD log i)off=Yl x(YhD log i)off.
Proof.
intros I After Below O Keep;assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(Yy7 log i I Fit)as(Ps&Es);unfold Yl;apply Keep;rewrite Yo by lia;lia.
Qed.
Lemma YeYA {F}(x y:state 64 F)(log tx hp stop:word 64)c r:YlN x log c hp r ->c<=YbO ->w2n log+YP<=w2n tx ->w2n tx<w2n hp ->w2n hp<=w2n stop -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->YlN y log c stop r.
Proof.
intros K Cap After Below Grow Keep i I C0.
rewrite(YeY9 x y log tx hp i 0 ltac:(lia)After Below ltac:(lia)Keep)in C0.
destruct(K i I C0)as(key&K8&st&A1&A2&B1&B2&Sep).
exists key;split;[rewrite(YeY9 x y log tx hp i 8 ltac:(lia)After Below ltac:(lia)Keep);exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
  Theorem YeYB {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first:YsU x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->table_heap_frame x y hp stop ->FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsU y bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof.
intros(rn&prior&L&N&Cap&D&T&R&O&E&Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq&old&fresh&warm&Hq&_&_&_&TxF&FM&MF&FH&_).
pose proof(Ydf x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(YeY1 x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry&Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(YeY2 x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,prior,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(_&_&_&_&H0&_&_&_&Sd&_).
pose proof(Ydf x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro&_&Rws&_).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+apply(YeJG x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
*intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
*intros b n0 a Rg Cw;apply Keep;unfold YC in Cw;destruct Rg as[(-> & ->)|[Seg|(r&Ir&Seg)]].
-- lia.
-- pose proof(Yjm x hp outer b n0 Tro Seg);lia.
-- pose proof(Yjm x hp r b n0(proj1(Rws r Ir))Seg);lia.
+intros i I C0 C16.
rewrite(YeY9 x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C0.
rewrite(YeY9 x y log tx hp i 16 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr&P24&Rp);exists ptr;split;[|exact Rp].
rewrite(YeY9 x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep);exact P24.
+exact(YeYA x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+intros r Ir;destruct(Inner r Ir)as(Lo&Rk);split;[exact Lo|exact(YeYA x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab&key&o&W0&W8&W24&Kn).
exists tab,key,o;rewrite(YeY9 x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeY9 x y log tx hp i 8 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(YeY9 x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off&Io&Ma&Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold Yl in*;rewrite Keep;[exact Gc|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
  End QAI.
Module Qaz7.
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
Import QJ Qab QT QfG.
Open Scope N_scope.
Import Parameters.
Import QjN.
Lemma YeYC {F} g p(s s1 t:state 64 F)wv r:eval s g=Some(ValWord wv) ->wv<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,s1) -> (r=None \/r=Some panSem.Continue) ->witer g p s1 t ->witer g p s t.
Proof.
intros G N C E R W;induction W as[|w wv' r' u W IH G' N' C' E' R'].
- exact(wi1 g p s s wv r s1(wi0 g p s)G N C E R).
- exact(wi1 g p s w wv' r' u IH G' N' C' E' R').
Qed.
Lemma while_exit {F} g p(s t:state 64 F):(forall(x y:state 64 F),evaluate(p,x)<>(Some panSem.Break,y)) ->evaluate(While g p,s)=(None,t) ->witer g p s t/\eval t g=Some(ValWord(n2w 0)).
Proof.
intros NB;remember(clock s)as c eqn:Ec;revert s t Ec;induction c as[c IH]using(well_founded_induction N.lt_wf_0);intros s t Ec Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[wv]| |]|]eqn:G;try discriminate Run.
destruct(negb(bool_decide(wv=n2w 0)))eqn:B.
- destruct(clock s=?0)eqn:Cz;[discriminate Run|].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,dec_clock s))as[r s1]eqn:E.
assert(N:wv<>n2w 0)by(intro Z;assert(T:bool_decide(wv=n2w 0)=true)by(apply bool_decide_spec;exact Z);rewrite T in B;discriminate B).
apply N.eqb_neq in Cz.
assert(Lt:clock s1<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as K;cbn[dec_clock clock]in K|-*;unfold dec_clock in K;cbn in K;lia).
destruct r as[res|].
+destruct res;try discriminate Run;[exfalso;exact(NB _ _ E)|].
destruct(IH(clock s1)ltac:(lia)s1 t eq_refl Run)as(W&Z);split;[|exact Z].
exact(YeYC g p s s1 t wv _ G N Cz E(or_intror eq_refl)W).
+destruct(IH(clock s1)ltac:(lia)s1 t eq_refl Run)as(W&Z);split;[|exact Z].
exact(YeYC g p s s1 t wv _ G N Cz E(or_introl eq_refl)W).
- injection Run as<-;split;[apply wi0|].
destruct(bool_decide(wv=n2w 0))eqn:B2;[apply bool_decide_spec in B2;subst wv;exact G|discriminate B].
Qed.
Import QfR.
Lemma YeYD {F} g p(s t:state 64 F)r:(forall(x y:state 64 F)r0,evaluate(p,x)=(r0,y) ->YaBb r0) ->evaluate(While g p,s)=(r,t) ->YaBb r.
Proof.
intros Ok;remember(clock s)as c eqn:Ec;revert s t r Ec;induction c as[c IH]using(well_founded_induction N.lt_wf_0);intros s t r Ec Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[wv]| |]|];try(injection Run as<- _;exact Logic.I).
destruct(negb _);[|injection Run as<- _;exact Logic.I].
destruct(clock s=?0)eqn:Cz;[injection Run as<- _;exact Logic.I|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(p,dec_clock s))as[r0 s1]eqn:E.
apply N.eqb_neq in Cz.
assert(Lt:clock s1<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as K;unfold dec_clock in K;cbn in K;lia).
pose proof(Ok _ _ _ E)as O.
destruct r0 as[res|];[destruct res;cbn in O;try contradiction O;injection Run as<- _;exact Logic.I|exact(IH(clock s1)ltac:(lia)s1 t r eq_refl Run)].
Qed.
End Qaz7.
Module QU0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qko QkC QLI.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qak.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QLn QKY QLc Qhx Qeg Qgv Qoz QhQ QIy QK9 QaA QKL QbL QcG QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QLv QMe QMV QNw QMk QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOh QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 QOj Qh5 QmM Qhl Qj7 Qh7 Qwc.
Import Qo3 LinRel LinDom.
Import QOK QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL.
Import Qwc QIJ QOu QCJ QNf QOV QHP QO0 QzA QOO.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QHQ QnJ.
Import QN SiteTracker QJ QU Qw8 Qit Qbb QbL QjN Qkm QeL QCO Qo3.
Import alignment.
Import QaP Qv8 Qo7 QaA Qbb QHQ.
Import QE9 QKo QJl QDD Qmx Qao Qow QL7 QCF QN FirstDirectRows Qg7 QaT Qas.
Open Scope N_scope.
Import Qbb QCO.
Import Qw5 QE9 Qmx FirstDirectRows QzA QnJ Qas Qg7.
Import QRu SiteTracker.
Import Qab Qau QP6 QDM QQ0 QQE QR8 QKh QPq.
Import QQJ QR2 QSg QSz QPR QRJ QSL QMn QSe QQ1 Qit QSf QSM Qw8 QSo QaP QTq QSP QSI QSC QaT QTx QDN QOm Qu3 QTH QTI QjN QCF QRz Qaz6 Qaz7 Qng QaA QcG QdE.
Local Opaque Yi guestAst evaluate.
Lemma restore_shape:Yh guestFn_state_restore=Seq YEF(panLang.Return(Const(n2w 0))).
Proof. vm_compute;reflexivity. Qed.
  Lemma Y4D {F}(e z:state 64 F)ret:evaluate(Yh guestFn_state_restore,e)=(Some(panSem.Return ret),z) ->exists w,witer journal_guard journal_body e w/\eval w journal_guard=Some(ValWord(n2w 0)) /\z=empty_locals w.
Proof.
rewrite restore_shape;intros Run.
destruct(YdA _ _ _ _ _(fun x y v H=>YeYD journal_guard journal_body x y _(YiD journal_body eq_refl)H)Run)as(w&L&R).
destruct(while_exit journal_guard journal_body e w(fun x y H=>YiD journal_body eq_refl x y _ H)L)as(W&G).
exists w;split;[exact W|split;[exact G|]].
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;destruct(_<=?_)in R;[injection R as _<-;reflexivity|discriminate R].
Qed.
  Theorem YeYE {F}(mid ep:state 64 F):code mid=Yi ->evaluate(epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid \/exists e w sw,Yj e=Yj mid/\Ya e(strlit "snap")sw/\ eval(set_locals(locals e)mid)YeY3=Some(ValWord sw) /\ witer journal_guard journal_body e w/\eval w journal_guard=Some(ValWord(n2w 0)) /\Yj ep=Yj w.
Proof.
intros C Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock mid))in*.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdA _ _ _ _ _(fun x y v H=>YiD p eq_refl x y _ H)Body)as(m&Choose&End)end.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-.
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- right;destruct(YbM _ _ _ _ _ Choose Logic.I)as(vs2&b2&ls2&rt2&rv2&z2&Args&L2&Body2&_& ->).
cbn[extra.OPT_MMAP]in Args;match type of Args with context[eval en ?a]=>destruct(eval en a)as[v|]eqn:A end;[|discriminate Args];cbn in Args;injection Args as<-.
assert(Fr:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
assert(Cen:code en=Yi)by exact C.
unfold lookup_code in L2;rewrite Cen,Fr in L2;match type of L2 with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection L2 as<- <- _|discriminate L2].
apply andb_true_iff in Lc as(_&Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct v as[[w0]| |];cbn in Sh;try discriminate Sh.
destruct(Y4D _ _ _ Body2)as(w&W&G& ->).
exists(set_locals(FEMPTY|++ [(strlit "snap",ValWord w0)])(dec_clock en)),w,w0.
split;[reflexivity|split;[unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|split;[exact A|split;[exact W|split;[exact G|reflexivity]]]]].
- left;rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity.
Qed.
End QU0.
Module QIE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavN Qe3 Qas Qau QeF QqS QbC QcP QbG Qa0 Qbh QaT Qbl Qay QZ QU Qab QN QT QJ QQ Qae Qcw Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qava QcX Qj9 Qdi Qy6 QcA Qhk QhD Qa0 QaP QJC QFw Qcq Qa8 Qad.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdF(YbC bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Definition YcK(s:state 64 F) :=Ya3 s bs pl rows count bo arr tx log builder/\ (forall hp,Yn s hp ->forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ (forall hp old fresh,Yn s hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->Yd6 s hp regular(old++fresh) ->forall item,List.In item(old++fresh) ->Yav extra item).
Lemma YeYF(s t:state 64 F) (in_block:bool)row tab key value ret:YcK s ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,extra b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcK t/\ forall b len a,extra b len ->YC b len a ->memory t a=memory s a.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Yd6 s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,YcM key(record_key_size row)a ->exists b len,combined b len/\YC b len a)by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaV s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Ycxt s t hp combined pre item post key value ret Full Unique Range ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,combined b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyJ s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(YcyP pre item post a)as Same;rewrite<-ListEq in Same.
destruct(YcyQ old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
assert(Rest:Yd6 t stop regular(old'++fresh')).
{ rewrite<-NewList;split;[|exact(proj2 Kept)];intros item' I;destruct(proj1 Kept item' I)as(R&A).
split;[exact R|intros b len c k Own Seg;exact(A b len c k(or_introl Own)Seg)]. }
assert(B1:List.Forall2(YaV t bs)(block_rows++[YaJ])old').
{ refine(YcyR t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros spec J;apply in_app_or in J as[J|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ J)|reflexivity]. }
assert(T1:List.Forall2(YaV t tx)tx_rows fresh').
{ refine(YcyR t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros spec J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Final:Ya3 t bs pl rows count bo arr tx log builder).
{ exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split;[exact B1|split;[exact T1|]].
split;[rewrite<-NewList,map_app;rewrite map_app in Unique;exact Unique|split;[exact Rest|]].
intros b len O;specialize(Bounds b len O);lia.
}
split;[|intros b len x E C;exact(W b len x(or_intror E)C)].
split;[exact Final|split].
- intros h Ht b len E;unfold Yn in Ht,P;rewrite P in Ht;injection Ht as<-.
specialize(Ext hp H b len E);lia.
- intros h os fs Ht B' T' G' r I.
destruct(YqU t stop h bs tx _ _ old' fresh' os fs regular regular B1 T1 Rest B' T' G')as(<- & <-).
rewrite<-NewList in I;intros b len c k E S;exact(proj2(proj1 Kept r I)b len c k(or_intror E)S).
Qed.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YD bs)+52<=w2n tx.
Lemma ordinary_catalog_set(s t:state 64 F) (block:bool)row tab key value ret:YcK s ->scan s ->List.In row(if block then block_rows++[YaJ]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,extra b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcK t/\scan t/\forall b len a,extra b len ->YC b len a ->memory t a=memory s a.
Proof.
intros L Catalog In Slot M T K V Fit Query Body.
split;[exact(proj1(YeYF s t block row tab key value ret L In Slot M T K V Fit Query Body))|].
destruct L as(G&Bounds&Apart).
exact(withdrawal_catalog_owned_record_set s t bs pl rows count bo arr tx log buf cell directory floor block row tab key value ret extra G Catalog CellFit BufFit KeyFit In Slot M T K V Fit ltac:(intros h os fs Bl Tr Gr a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_intror(or_introl R))W))Bounds Apart Body).
Qed.
Lemma ordinary_record_mark(s t:state 64 F)addr ret:mapped s ->YcK s ->scan s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YcK t/\ scan t/\ forall b len a,extra b len ->YC b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block In)as(pre&item&post&_& (Slot&_)).
destruct(YpV s t bs(Yq item)ret(proj1 M)Bs Slot Run)as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:YcK ent)by(change(YcK(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yq item))by(change(Yl(Yj ent)bs 72=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin true YaJ(Yq item)addr(n2w 1)v L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)In SlotE Me T K V Fit Query Body)as(Updated&New&Keep).
split;[change(YcK(Yj t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yj t)a=memory(Yj s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Lemma ordinary_transaction_mark(s t:state 64 F)addr:mapped s ->YcK s ->scan s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yec 8 "addr",s)=(None,t) ->YcK t/\ scan t/\ forall b len a,extra b len ->YC b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybq s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 8 "addr" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:YcK ent)by(change(YcK(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yq item))by(change(Yl(Yj ent)tx 8=Word(Yq item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin false row(Yq item)addr(n2w 1)v L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)In SlotE Me T K V Fit Query Body)as(Updated&New&Keep).
split;[change(YcK(Yj t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yj t)a=memory(Yj s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Local Abbreviation owns_words s t:= (forall b len a,extra b len ->YC b len a ->memory t a=memory s a).
Theorem ordinary_optional_account(s t:state 64 F)addr rv:mapped s ->YcK s ->scan s ->query_owned extra addr ->Ya s(strlit "addr")addr -> (forall u v r,reached opt s after_block_read u ->YcK u ->scan u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->YcK v/\scan v/\owns_words u v) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YcK t/\scan t/\owns_words s t.
Proof.
intros M L C Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>YcK u/\scan u/\owns_words s u)_ _ _ s t addr rv M(conj L(conj C(fun _ _ _ _ _=>eq_refl)))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W);split.
+change(YcK(Yj v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
intros b len a E A;change(memory(Yj v)a=memory s a);rewrite Frame;exact(W b len a E A).
- intros u v key Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_transaction_mark u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v key r Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_record_mark u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v r Here(Lu&Cu&W)Body Time.
destruct(Witness u v r Here Lu Cu Body Time)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
Qed.
End OrdinaryMarks.
End QIE.
Module Q6C.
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
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar QvB Qav QG QkC QiP QBV Qtb QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qai Qci QbY QaX Qoy.
Definition YeYG(p:prog 64):=match p with|Seq(Assign Global k _)(DecCall _ _ name _ _)=>bool_decide(k=strlit "bal_index") &&bool_decide(name=strlit "encode_transaction") |_=>false end.
Example ordinary_after_fresh_observer:forallb(YaF YeYG YmW)(functions guestAst)=true/\ forallb(YaF YeYG YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeYH {F}(start m:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Ydn false)m ->lower<=clock m ->YZ m.
Proof.
intros M B U P At Cut;destruct ordinary_after_fresh_observer as(Closed&Init).
refine(Yli YeYG start m(Ydn false)lower Closed Init eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Q6C.
Module QJt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM SiteTracker QeL QJ.
Open Scope N_scope.
Import QaW.
Local Lemma selected_lexical_site {F} root(start s:state 64 F)q select:lreach root start q s ->select q=true ->List.In q(collect_sites select root).
Proof.
intros At Mark.
assert(Found:forall p,List.In p(collect_sites select q) ->List.In p(collect_sites select root)).
{ clear Mark;induction At as[|a x b y Prefix IH Edge];[auto|].
intros p InSite;apply IH;destruct Edge;try exact InSite;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
apply Found;destruct q;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity.
Qed.
Fixpoint binding_before_sites(mark select:prog 64->bool)(p:prog 64):option(prog 64):=if mark p then Some p else if select p then None else match p with|Dec _ _ _ q|DecCall _ _ _ _ q=>binding_before_sites mark select q|Seq a b=>match collect_sites select a with[]=>binding_before_sites mark select b|_=>None end|_=>None end.
Theorem YeYI {F} mark select p q(s u:state 64 F)site:binding_before_sites mark select p=Some q ->lreach p s site u ->select site=true ->exists mid,caller_path mark q mid p s/\lreach q mid site u.
Proof.
revert s;induction p;intros entry Check Path Here;cbn[binding_before_sites]in Check;lazymatch type of Check with context[if mark ?cmd then _ else _]=>destruct(mark cmd)eqn:On in Check end;try solve[injection Check as<-;exists entry;split;[apply at_mark;exact On|exact Path]];lazymatch type of Check with context[if select ?cmd then _ else _]=>destruct(select cmd)eqn:Off in Check end;try discriminate Check.
- destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&t&Edge&Way)];[congruence|].
inversion Edge;subst;destruct(IHp _ Check Way Here)as(mid&Cut&Tail);exists mid;split;[eapply after_dec;first[eassumption|reflexivity]|exact Tail].
- destruct(collect_sites select p1)eqn:NoneLeft in Check;[|discriminate].
destruct(lreach_seq _ _ _ _ _ Path)as[(-> &_)|[Left|(v&Run&Rest)]];[congruence| |].
+pose proof(selected_lexical_site _ _ _ _ _ Left Here)as Member;rewrite NoneLeft in Member;contradiction.
+destruct(IHp2 _ Check Rest Here)as(mid&Cut&Tail);exists mid;split;[eapply after_seq;eassumption|exact Tail].
- destruct(lreach_first _ _ _ _ Path)as[(-> &_)|(q0&t&Edge&Way)];[congruence|].
inversion Edge;subst;destruct(IHp _ Check Way Here)as(mid&Cut&Tail);exists mid;split;[eapply after_bind;first[eassumption|reflexivity]|exact Tail].
Qed.
End QJt.
Module QYZ.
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
Import QN QT QaP Qh5 Qeg QJ QmM QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf Qdu Qhl QbL QagY QT QN QJ QhQ Qav QG Qbb QaP Qgv QaM QaMl.
Import Qbv ProtectedGlobal Qc7.
Import words alignment.
Import QT QN QJ Qav QG QhQ QaP Qc7 Qhf QaM Qdu Qbv QgF Qbg Qbb.
Import alist.
Import option.
Import QT QaP QJ Qab QN QgF Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst Ybe.
  Import Qc7 Qcb.
Import SourceSemantics.
Import Qrg.
Definition YeYJ(p:prog 64):=match p with|panLang.Call _ f[_]=>bool_decide(f=strlit "process_withdrawals") |_=>false end.
Example withdrawal_after_block_record:forallb(cut_entry Yim YeYJ Yv3)(functions guestAst)=true/\ Yfu Yim YeYJ Yv3 QG.entry_call=true/\ Yfu Yim YeYJ Yv3 YiM=false/\ forallb(YaF YeYJ Qc7.writer_family)(functions guestAst)=true/\ excludes_site YeYJ Qc7.writer_family YtK=true/\ forallb(YaF YeYJ YQm)(functions guestAst)=true/\excludes_site YeYJ YQm Yqv=true/\ YeYJ Yas=false/\YeYJ(Seq Yqv YsO)=false/\YeYJ YiM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QYZ.
