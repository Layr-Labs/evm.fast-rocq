From Candidate Require Import ProofBatch0024 ProofBatch0095 ProofBatch0069 ProofBatch0001 ProofBatch0034 ProofBatch0054 ProofBatch0039 ProofBatch0020 ProofBatch0036 ProofBatch0021 ProofBatch0000 ProofBatch0013 ProofBatch0002 ProofBatch0012 ProofBatch0007 ProofBatch0078 ProofBatch0053 ProofBatch0105 ProofBatch0111 ProofBatch0070 ProofBatch0062 ProofBatch0104 ProofBatch0003 ProofBatch0068 ProofBatch0072 ProofBatch0040 ProofBatch0067 ProofBatch0011 ProofBatch0057 ProofBatch0051 ProofBatch0044 ProofBatch0047 ProofBatch0006 ProofBatch0055 ProofBatch0080 ProofBatch0043 ProofBatch0079 ProofBatch0089 ProofBatch0077 ProofBatch0029 ProofBatch0074 ProofBatch0023 ProofBatch0073 ProofBatch0046 ProofBatch0035 ProofBatch0075 ProofBatch0090 ProofBatch0061 ProofBatch0076 ProofBatch0052 ProofBatch0085 ProofBatch0022 ProofBatch0014 ProofBatch0037 ProofBatch0026 ProofBatch0018 ProofBatch0032 ProofBatch0005 ProofBatch0028 ProofBatch0096 ProofBatch0097 ProofBatch0109 ProofBatch0098 ProofBatch0103 ProofBatch0058 ProofBatch0084 ProofBatch0045 ProofBatch0102 ProofBatch0093 ProofBatch0094 ProofBatch0019 ProofBatch0063 ProofBatch0100 ProofBatch0083 ProofBatch0081 ProofBatch0004 ProofBatch0099 ProofBatch0108 ProofBatch0092 ProofBatch0066 ProofBatch0065 ProofBatch0091 ProofBatch0086 ProofBatch0071 ProofBatch0056 ProofBatch0059 ProofBatch0025 ProofBatch0010 ProofBatch0060 ProofBatch0088 ProofBatch0009 ProofBatch0049 ProofBatch0038 ProofBatch0042 ProofBatch0050 ProofBatch0041 ProofBatch0008 ProofBatch0064 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module Qc3z.
Import QaI Qac Q9n QH7 Qcb Qah Qaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb3 Qas Qai Qb9 QfF QaH QU QY Qab QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
    Import QaH Qb5X Qb8.
  Import Qbr3 Qbr5 Qc3y QawA QYM QboR.
Theorem YhS8 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA actual ->Ya actual(strlit "msg")message ->evaluate(YaA,actual)=(Some(panSem.Return(ValWord frame)),final) ->forall a,w2n a+8<=w2n message ->memory final a=memory actual a ->YNk start sys lower a.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(Yh4L input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first& (address&PFields) &JournalName&TxP&HdMsg&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&WarmProcess&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh4P input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)as(after&tailfin&AFields&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock&BelowMsg).
assert(Cs:code sys=Yi)by exact(YN _ _(proj1 Mo)_ _ Site).
assert(actual=after)by(eapply YQe;[exact Cs|eapply reached_trans;[exact Here|apply YrU]|exact(reached_trans _ _ _ _ _ _ Body(reached_trans _ _ _ _ _ _ TailAt(YrU after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _<-.
unfold Ya in Message,Msg;rewrite Msg in Message;injection Message as<-.
intros a Low Keep en z v Entry Eval Clock.
assert(en=process)by exact(YeFI sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _<-.
change(memory(Yj mid)a=memory process a);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg a Low)).
Qed.
Lemma YhS9 input ctxt s0 k b lower bo arr pl rows n bs cell be:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->YbR b bo arr pl rows n bs cell ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->w2n(be+n2w 32)%w+8<=w2n bo.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YYp start b lower M(Yaa _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env&hpE&Be&Hp&Room&_).
rewrite BeB,Be in Name;injection Name as<-.
destruct(Entry _ hpE Hp Room)as(_&BoB).
destruct Cat as(_& (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (N&_) &_) &_).
rewrite BoB in N;injection N as<-;exact Room.
Qed.
End Qc3z.
Module QVy.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import QlC Qau QaT Qab QaJ Qae QcF Qpl Qbi Qa0 Qbm Qat QZ Qbv Qyq QBD QOH QMP QQf Qaa QbE.
  Definition scan_kept {F}(u:state 64 F)(bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:= (b=bs/\len=80) \/(b=tx/\len=72) \/exists r,List.In r rows/\Yo r<>load_table(memory u)bs 72/\Yo r<>load_table(memory u)tx 40/\YV r b len.
Lemma YhSA {A B}(R:A->B->Prop)xs ys y:List.Forall2 R xs ys ->List.In y ys ->exists x,List.In x xs/\R x y.
Proof. intros H;induction H as[|x y0 xs ys Rxy _ IH];[intros[]|intros[<-|I];[exists x;split;[now left|exact Rxy]|destruct(IH I)as(x' &I' &R');exists x';split;[now right|exact R']]]. Qed.
Lemma YhSB {F}(u v:state 64 F)(K:word 64->N->Prop)base len off:Ycf K u v ->K base len ->off+8<=len ->w2n base+len<dimword 64 ->Yl v base off=Yl u base off.
Proof. intros Keep Kb O Fit;unfold Yl;apply(Keep base len _ Kb);unfold YD;rewrite Yq by lia;lia. Qed.
Lemma YhSC(a b:word 64):panSem.Word a=panSem.Word b ->a=b.
Proof. intros E;now injection E. Qed.
  Theorem YhSD {F}(u v:state 64 F)bs tx buf arr dir hu os fs:memaddrs v=memaddrs u ->be v=be u ->Yn u hu ->List.Forall2(YaU u bs)(block_rows++[YaL])os ->List.Forall2(YaU u tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl u hu r) ->w2n bs+80<w2n tx ->w2n tx+72<w2n hu -> (forall h,Yn v h ->w2n hu<=w2n h) ->Ycf(scan_kept u bs tx(os++fs))u v ->YrP u v ->YPR v dir buf ->w2n buf<=w2n(load_table(memory v)tx 40) -> (forall h r,Yn v h ->Ybl v h r ->Yo r=load_table(memory v)bs 72 ->YaB v h r) ->Yru v bs ->Yjp u bs tx buf arr ->Yjp v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0&H0&G0&I0).
assert(h0=hu)by(unfold Yn in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1&S2&S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:load_table(memory v)bs 72=load_table(memory u)bs 72).
{ change(theWord(Yl v bs 72)=theWord(Yl u bs 72));f_equal;apply(YhSB u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:load_table(memory v)tx 40=load_table(memory u)tx 40).
{ change(theWord(Yl v tx 40)=theWord(Yl u tx 40));f_equal;apply(YhSB u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
  assert(KeptReady:forall r,List.In r(os++fs) ->Yo r<>load_table(memory u)bs 72 ->Yo r<>load_table(memory u)tx 40 ->Ybl v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ymt u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
  assert(Same:forall base specs rows p spec len,(base=bs/\len=80 \/base=tx/\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->List.Forall2(YaU u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->List.In spec specs ->YaU v base spec p ->Ybl v hv p ->Yo p<>load_table(memory v)bs 72 ->Yo p<>load_table(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(Ybv u base specs rows spec Rows Ins)as(pre&r&post&Eq&Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_&Gp) &_);destruct Rr as((_&Gr) &_).
assert(Cell:Yl v base(record_offset spec)=Yl u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)]; [apply(YhSB u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(YhSB u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply YhSC in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(Yba v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p&In&PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(Yo p=load_table(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(Yo p=load_table(memory v)tx 40))as[E40|N40].
{ pose proof(YtX v hv p b len Rp PS)as Above.
pose proof(proj2(Span hv ix Hv G' I' c k Sg))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(YhSA _ _ _ _ B' In)as(spec&Is&Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))Yf0G Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(YhSA _ _ _ _ T' In)as(spec&Is&Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))Yf0H Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.
End QVy.
Module Qc40.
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
Import Qr5 QlC Qau Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qbi QaT QbE Qas Qbm QaJ QcF QZ QeN Qa9 Qnc QVy QazI Qdr.
Definition YvI {F}(s:state 64 F)bs:=forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw.
Lemma YhSE {F}(u v:state 64 F)bs:Yj v=Yj u ->YvI u bs ->YvI v bs.
Proof. intros E Em;change(YvI(Yj v)bs);now rewrite E. Qed.
Lemma YhSF {F}(s t:state 64 F)bs(K:word 64->N->Prop)len os hp:List.Forall2(YaU s bs)block_rows os -> (forall r,List.In r os ->Ybl s hp r) ->w2n bs+len<dimword 64 ->40<=len ->K bs len -> (forall q,List.In q os ->Yaw q=20 ->Yl s bs 32=Word(Yo q) ->K(Yo q)88) ->Ycf K s t ->YvI s bs ->YvI t bs.
Proof.
intros Bl Rd Fit Low Region Header Keep Empty bw Slot.
rewrite(YhSB s t K bs len 32 Keep Region Low Fit)in Slot.
destruct(Ybv s bs _ os(Build_record_table 32 20 24 32)Bl ltac:(cbn;tauto))as(xs&q&ys&Eq& (_&Stamp) &Width&_).
assert(Q:List.In q os)by(rewrite Eq;apply List.in_elt).
change(Yl s bs 32=Word(Yo q))in Stamp.
rewrite Stamp in Slot;injection Slot as<-.
pose proof(YSc s hp q(Yo q)88(Rd q Q)(or_introl(conj eq_refl eq_refl)))as Bound;pose proof(w2n_lt hp)as HpLim.
pose proof(Header q Q Width Stamp)as H.
unfold YeB,Yl.
apply eq_trans with(memory s(Yo q+n2w 56)%w);[|exact(Empty _ Stamp)].
apply(Keep _ _ _ H);unfold YD;rewrite Yq;lia.
Qed.
Lemma YhSG {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s hp r) ->List.NoDup(map Yo((os++fs)++ws)) ->w2n bs+80<dimword 64 ->Ycf(scan_kept s bs tx(os++fs))s t ->YvI s bs ->YvI t bs.
Proof.
intros Bl Tl Rd ND Fit Keep.
destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix&tail&B&T& ->).
inversion T as[|spec mark sl ol Bound Nil];subst;inversion Nil;subst.
assert(Incl:forall q,List.In q prefix ->List.In q((prefix++[mark])++fs)).
{ intros q I;apply in_or_app;left;apply in_or_app;now left. }
refine(YhSF s t bs _ 80 prefix hp B(fun q I=>Rd q(Incl q I))Fit ltac:(lia) (or_introl(conj eq_refl eq_refl))_ Keep).
intros q I W Stamp;right;right;exists q;split;[exact(Incl q I)|split;[|split]].
- destruct Bound as((_&M) &_);change(Yl s bs 72=Word(Yo mark))in M.
change(Yo q<>theWord(Yl s bs 72));rewrite M.
rewrite<-!List.app_assoc in ND;apply(YeXB prefix _ q mark ND I);now left.
- destruct(Ybv s tx _ fs(Build_record_table 40 52 56 8)Tl ltac:(cbn;tauto))as(us&codeRow&vs&C& (_&Code) &Size&_).
change(Yl s tx 40=Word(Yo codeRow))in Code.
change(Yo q<>theWord(Yl s tx 40));rewrite Code;intro E.
assert(J:List.In codeRow((prefix++[mark])++fs))by(apply in_or_app;right;rewrite C;apply List.in_elt).
pose proof(Yba s hp hp q codeRow(Rd q(Incl q I))(Rd codeRow J)E)as Same.
change(Yaw codeRow=52)in Size;congruence.
- left;split;reflexivity.
Qed.
End Qc40.
Module Qc41.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qei QgT Qbm QaT QJc Qc40 Qdr QuJ QZ Qaz.
Open Scope N_scope.
  Definition YgA {F}(s:state 64 F)bs tab:=Yl s bs 32=Word tab/\YeB s tab/\ w2n bs+80<=w2n tab/\w2n tab+88<=w2n(YE bs).
Theorem YhSH {F}(s:state 64 F)bs arr:sourceBase<=w2n bs ->YsL s bs ->Ye3 s bs arr/\exists tab,YgA s bs tab.
Proof.
intros Low Init;split.
- exact(YewO s bs(YE bs)arr Low Init(N.le_refl _)).
- destruct Init as(L&_&Rows).
destruct(YcRs s bs _ _(List.app block_rows(cons YaL nil)) (Build_record_table 32 20 24 32)ltac:(right;right;right;left;reflexivity)Rows)as(tab&stop&A& ((_&Slot) &Size& (ks&ns&os&half&_&_&Empty&_)) &B).
exists tab;split;[exact Slot|split;[exact Empty|lia]].
Qed.
Lemma YhSI {F}(s t:state 64 F)bs tab:YgA s bs tab ->Yl t bs 32=Yl s bs 32 ->Yl t tab 56=Yl s tab 56 ->YvI t bs.
Proof.
intros(Slot&Empty&_)H R bw W;rewrite H,Slot in W;injection W as<-.
unfold YeB;rewrite R;exact Empty.
Qed.
End Qc41.
Module Qc42.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa5 QQ QN QT QJ QaW QKL QaI Qd5 Qb8 QdK QSa.
Open Scope N_scope.
  Fixpoint pcalls(p:prog 64):nat:=match p with|Seq a b|If _ a b=>pcalls a+pcalls b|Dec _ _ _ a|While _ a=>pcalls a|DecCall _ _ _ _ a=>S(pcalls a) |Call _ _ _=>1|_=>0 end.
Fixpoint passigns(p:prog 64):nat:=match p with|Seq a b|If _ a b=>passigns a+passigns b|Dec _ _ _ a|While _ a|DecCall _ _ _ _ a=>passigns a|Assign _ _ _=>1|_=>0 end.
Definition fp(p:prog 64):nat*nat*nat:=(psize p,pcalls p,passigns p).
Definition fp_eqb(x y:nat*nat*nat):bool:=Nat.eqb(fst(fst x))(fst(fst y)) &&Nat.eqb(snd(fst x))(snd(fst y)) &&Nat.eqb(snd x)(snd y).
Lemma YhSJ x:fp_eqb x x=true.
Proof. unfold fp_eqb;now rewrite !Nat.eqb_refl. Qed.
  Definition YhSK(n:nat*nat*nat)(p:prog 64):bool:=match p with|Dec _ _ _ a=>fp_eqb(fp a)n|Seq a b|If _ a b=>fp_eqb(fp a)n||fp_eqb(fp b)n|While _ a=>fp_eqb(fp a)n||fp_eqb(fp p)n|DecCall _ _ _ _ q=>fp_eqb(fp q)n|Call(Some(_,Some(_,(_,h))))_ _=>fp_eqb(fp h)n|_=>false end.
  Lemma YhSL {F}(n:nat*nat*nat)root(t en:state 64 F)q:fp root<>n ->Ye1(YhSK n)root=[] ->code t=Yi ->reached root t q en ->fp q=n ->clock en<clock t.
Proof.
intros Root Sites C R Q;inversion R as[E1 E2|p u q' x Rp Step E1 E2];subst;[congruence|].
assert(NoChild:YhSK(fp q)p=false).
{ destruct(YhSK(fp q)p)eqn:B;[|reflexivity].
pose proof(Yc7(YhSK(fp q))_ _ _ _ C Rp B)as In;rewrite Sites in In;contradiction. }
pose proof(Yas _ _ _ _ Rp)as Pu.
clear - Step NoChild Pu.
destruct Step;cbn[YhSK]in NoChild;try match type of NoChild with context[if ?c then _ else _]=>destruct c end;try(rewrite YhSJ in NoChild;rewrite ?Bool.orb_true_r in NoChild;discriminate NoChild);match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&_&NZ)end;cbn;lia.
Qed.
Example beacon_tail_entry_check:fp Yof<>fp(Yh guestFn_process_unchecked_system_transaction) /\ Ye1(YhSK(fp(Yh guestFn_process_unchecked_system_transaction)))Yof=[].
Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.
  Theorem YhSM {F}(b f en:state 64 F):mapped b ->Yvc Yk2 b en ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)f ->Y09 Yk2 b Yof f en ->False.
Proof.
intros M C R(rv&mid&t&Ev&_&Cl&Rt&Rs).
assert(Cen:clock en=clock b-1)by(destruct C as(vs&body&ls&rt&_&_& ->);reflexivity).
destruct beacon_call_shape as(S&A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk2)Yof)b(Yh guestFn_process_unchecked_system_transaction)f)by(rewrite<-A,<-S;exact R).
destruct(Yfza Yk2 Yof b f M R')as(e0&_&_&C0&W0).
assert(Ce0:clock e0=clock b-1)by(destruct C0 as(vs&body&ls&rt&_&_& ->);reflexivity).
assert(Fb:clock f<=clock b-1).
{ destruct W0 as[<-|(rv' &mid' &t' &Ev' &_&Cl' &_&Rs')];[lia|].
pose proof(Yas _ _ _ _ Rs');pose proof(evaluate_clock _ _ _ _ Ev');lia. }
pose proof(evaluate_clock _ _ _ _ Ev).
assert(Ct:code t=Yi).
{ rewrite(YlT _ _ _ _ Rt);exact(proj1 M). }
destruct beacon_tail_entry_check as(Ne&Sites).
pose proof(YhSL _ Yof t en _ Ne Sites Ct Rs eq_refl);lia.
Qed.
End Qc42.
Module Qc43.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qd5 Qb8 QQ Qah QJ QN QT Qac Qab QU Qai Qan QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5X QbqR QkP QSa Qc42.
  Theorem YhSN input ctxt s0 k b sys lower bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Yvc Yk2 b sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbR b bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\ Yj sys=Yj b/\Y8v sys bo arr pl rows n bs cell.
Proof.
intros D start At Pl Sys Frame Cut U P Prior Sp End.
destruct(Yh3X input ctxt s0 k sys lower D Sys Cut U P)as(b2&first&bo2&arr2&pl2&rows2&n2&bs2&At2&Body&Same&Which&J&W&Index&SIndex&Pairs&hp&directory&parts&keybuf&SView&Dir&Floor&Range&Key&Views&Block&Buffer&KeyReg&Cell).
pose proof(YeT start b2 b(evaluate_decls_functions _ guestAst s0 D)At2 At)as ->.
destruct Prior as(Payload& (idx&Journal) &_&h&d&ps&rs&zs&kb&lo&_&_&_&_&_&KeyEnd&_).
pose proof Payload as(Bs&_&_&_&_&Row&Count).
destruct W as(Pl2&Bs2&_&_&_&_&Row2&Count2).
unfold Ya in Pl,Pl2;rewrite Pl in Pl2;injection Pl2 as Epl;subst pl2.
rewrite Bs in Bs2;injection Bs2 as Eb;subst bs2.
rewrite Row in Row2;injection Row2 as Er;subst rows2.
rewrite Count in Count2;injection Count2 as En;subst n2.
pose proof J as(h2&k2&l2&owner2&tab2&_&_&_&_&_&_&_&_& (N2&_&_&Fields2) &_).
pose proof Journal as(h1&k1&l1&owner1&tab1&_&_&_&_&_&_&_&_& (N1&_&_&Fields1) &_).
change(FLOOKUP(globals(Yj first))(strlit "bo")=Some(ValWord bo2))in N2.
rewrite Same in N2;change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo2))in N2.
rewrite N1 in N2;injection N2 as Ebo;subst bo2.
destruct(Fields2 56 arr2 ltac:(now left))as(_&_&A2).
destruct(Fields1 56 arr ltac:(now left))as(_&_&A1).
change(Yl(Yj first)bo 56=Word arr2)in A2;rewrite Same in A2.
change(Yl b bo 56=Word arr2)in A2;rewrite A1 in A2;injection A2 as Ea;subst arr2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Which as[<-|Later];[|exfalso;exact(YhSM b first sys(path_mapped _ _ _ _ M At)Frame Body Later)].
split;[exact Body|split;[exact Same|]].
split.
- change(YeAg(Yj first)pl rows n bs);rewrite Same;exact Payload.
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell cell Sp End)(conj Buffer(conj KeyReg(conj SIndex(conj SView Pairs))))))).
Qed.
End Qc43.
Module Qc44.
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
Import QhL QaB Qhr QbOe QcA Qdd QbY QT Qag Qa4 QU QaVK Qbw Qaw Qi7 QiC Qan Qc6 Qbl Qah QaXm QaXl QiO QaI Qb2D Qb27 Qmf QaY QcB QeT QaX QbN QQ Qda Qac Qai QJ QaZL QaXk Qaj QaS Qjn Qdb QN QG Qdi QgP Qak Qiz Qb29 QdZ QaYE QaA Q71 Qar Qad Qiw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem world_versioned_input_spans input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start YsF t ->YZ t/\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaJ(w2n hdr)(globals t) /\Yfyd t pl/\YMY t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(YeX _ _ _ _ _ _(proj1 allocated_hash_route)(proj1 M)Root)as(s&At&Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached YqJ s YsF t).
{ destruct Path as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&q5&t5&_&E5&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(YeiD input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yas _ _ _ _ To);lia)At)as(si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Ptr&Low&Cap) &Rows).
destruct(hash_payload_world input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yas _ _ _ _ To);lia)At)as(ptr&val&_&_&Inp&_&_&Obj0&World).
unfold Ya in Inp;rewrite Input in Inp;injection Inp as<-.
rewrite Obj in Obj0;injection Obj0 as<-.
destruct(Ycqo start s lower M Base Prior Saved At ltac:(pose proof(Yas _ _ _ _ To);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
pose proof(Ycqn start s M Base At)as Scratch.
destruct allocated_hash_route as(U&Slot&Check&Pure).
pose proof(YnB _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q&b& [= <-] &Al&q2&u& [= <-] &Ha&Steps).
destruct(Ymq[seq_second;binding_tail;seq_second;seq_second]Ycqi _ _ _ _ _ YsF s b U(proj1 Ms)Al)as(pc&ls&rt&ret&mid& (vs&Args&L&_) &Run& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite(proj1 Ms)in L.
destruct(YAE _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> &Fit&Pm&Om&Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in*end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YI _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:Yb5 b YcZ YcY YG).
{ destruct Scratch as(S&Pa&Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid); [rewrite(Qa4.YbM(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S|rewrite(Qa4.YbM(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yac hp(n2w 32))in*;change(w2n hp+32<=w2n next)in Fit.
destruct(Ycqf b u(loc "hdr")(loc "bh")next fp sp YcZ YcY YG hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu&Su&W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]Ycqi Ycqh YsF)by(exact(proj2(proj2 U))).
pose proof(YI _ _ _ _ Hash Mb)as Mu.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_&Prefix&Mg).
assert(Same:Yx t=Yx u)by(rewrite<-Mg;exact(YgH _ YcqZ _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold YaH;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(Yaf _ _(proj1 QgP.block_pointer_after_init)YqJ _ _ _(proj1 Ms)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
split;[destruct World as(wp&Wp&Wb);exists wp;rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)YqJ _ _ _(proj1 Ms)eq_refl To));auto|].
apply(Y2D s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
Theorem world_validation_input_spans input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start Yn2 s ->YZ s/\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\Ya s(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory s si=Word pl/\YaJ(w2n hdr)(globals s) /\Yfyd s pl/\YMY s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct count_validation_path as(_&U&Slot&Spine&Pure).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Root)as(b&V&Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached YsF b Yn2 s).
{ destruct Steps as(q1&t1&_&E1&q2&t2&_&E2&q3&t3&_&E3&q4&t4&_&E4&Eq&Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(world_versioned_input_spans input ctxt s0 k b lower D Prior Saved ltac:(pose proof(Yas _ _ _ _ To);lia)V)as((hp&fp&sp&Ptr&Order) &si&pl&hdr&Block&Input&Front&Gap&Obj& (floor&Hp&Low&High) &World&Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as<-.
pose proof(YnB _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q&c& [= <-] &Bound&Rest).
destruct(Ymq[seq_second;seq_second;seq_second] (Ylo "validate_header")_ _ _ _ _ Yn2 b c U(proj1 Mb)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&_) &Run& ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yal b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Init:YcqS entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycqa entry entry mid hp fp sp _ Init Run Logic.I)as(_&fin&Pf&Ofn&Gr&Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in*end.
assert(Mc:mapped c)by(exact(YI _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylo "validate_header")Ycqe Yn2)by(exact(proj2 U)).
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last&Prefix&Mg).
assert(Same:Yx s=Yx mid)by(rewrite<-Mg;exact(YgH no_reads Yh3 _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold YaH;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(Yaf _ _(proj1 QgP.block_pointer_after_init)YsF _ _ _(proj1 Mb)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[destruct World as(wp&Wp&Wb);exists wp;rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)YsF _ _ _(proj1 Mb)eq_refl To));auto|].
apply(Y2D b s pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
Theorem world_environment_input_spans input ctxt s0 k out lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock out ->reached QG.entry_call start Ypi out ->exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ybe start pl/\Ya out(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory out si=Word pl/\YaJ(w2n hdr)(globals out) /\Yfyd out pl/\YMY out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(YeX _ _ _ _ _ _ U(proj1 M)Root)as(s&Visit&q&t& [= <-] &Edge&_& <-).
assert(Next:reached Yn2 s Ypi t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(world_validation_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yas _ _ _ _ Next);lia)Visit)as((hp&fp&sp&P&O) &si&pl&hdr&Block&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &World&Rows).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YcxD start s Yn2 M(Yaa _ _ _ D) (YHD _ _ D)eq_refl Visit)as(ws&HpW&W).
pose proof(YeiF input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YcrW start s M(Yaa _ _ _ D)Visit)as Sc.
assert(Normal:evaluate(YKf,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(YbP _ _ _ _ _ Normal Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(YyA,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(At:reached QG.entry_call start YyA en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Normal)]]. }
pose proof(YctT start en ws M At W)as Writes.
destruct(YcrS en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor&Keep).
exists si,pl,hdr;split;[rewrite(proj2(Yaf _ _(proj1 QgP.block_pointer_after_init)Yn2 _ _ _(proj1 Ms)eq_refl Next));exact Block|].
split;[exact(YeiH input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];split;[destruct World as(wp&Wp&Wb);exists wp;rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Yn2 _ _ _(proj1 Ms)eq_refl Next));auto|].
apply(Y2D s _ pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
Theorem world_execute_suffix_spans input ctxt s0 k t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start YAn t ->exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ybe start pl/\Ya t(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory t si=Word pl/\YaJ(w2n hdr)(globals t) /\Yfyd t pl/\YMY t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct execute_from_setup as(_&U&Ch&SlotCheck).
destruct(YeX _ _ _ _ _ _ U(proj1 M)Root)as(s&Site&Path).
pose proof(YdD _ _ _ _ _ Path)as At.
destruct(world_environment_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(Yas _ _ _ _ At);lia)Site)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj& (floor&Ptr&Low&High) &World&Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YctX start s lower M(Yaa _ _ _ D)Prior Saved Site ltac:(pose proof(Yas _ _ _ _ At);lia))as(hp&fp&sp&P&O).
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(YfS _ _ _ _ _(YtS _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last&Run&Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y6W)Ypi s YAn t)in Path.
destruct Path as(q&i& [= <-] &Sk&b&j& [= <-] &Al&Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as<-.
assert(Alloc:evaluate(YavG,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y6W(Ylo "execute_block")YavF YAn)by(exact(proj2(proj2 U))).
rewrite(YnB _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(YavD _ _ _ _ _ Alloc);reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite<-(f_equal fst Mg:memory last=memory t);apply(Ycpl s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(Yaf _ _(proj1 QgP.block_pointer_after_init)Ypi _ _ _(proj1 Ms)eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+rewrite<-(f_equal snd Mg:globals last=globals t);refine(Yqo _(Yts _)_(YbJo _) (before_mark(Ylo "execute_block")Ypi)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
+split;[destruct World as(wp&Wp&Wb);exists wp;rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ypi _ _ _(proj1 Ms)eq_refl At));auto|].
apply(Y2D s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.
Theorem world_block_entry_spans input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock en ->reached QG.entry_call start Yjs en ->exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\Ybe start pl/\Ya en(strlit "si")si/\w2n YG<=w2n si/\w2n si+96<=w2n pl/\memory en si=Word pl/\YaJ(w2n hdr)(globals en) /\Yfyd en pl/\YMY en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(ProofBatch0076.Qb2D.timed_execute_caller start en M Root)as(c&Call&Time&G&Mem&_&S).
destruct(YeX _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(world_execute_suffix_spans input ctxt s0 k c lower D Prior Saved ltac:(lia)Z)as(si&pl&hdr&Block&Nibble&Si&Front&Gap&Obj&Cap&World&Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
split;[unfold Yfyd;rewrite G;exact World|].
apply(Y2D c en pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qc44.
Module Qc45.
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
Import Qhr Qc44 QbOe Qyp QaXY Qb8 Qdd Qb9 QbY QZ Qag QU Qbw Qah QaI QaX QQ Qac Qai Qep Qb6T Qaf QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Theorem output_payload_world input ctxt s0 k lower out pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->Yfyd out pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeX _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en&Entry&a&u& [= <-] &E1&b&v& [= <-] &E2&_& <-).
assert(Path:reached Yjs en Yaq v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(world_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(Yas _ _ _ _ Path);lia)Entry)as(si&p&bs&_&_&Si&Sponge&Gap&Obj&_&World&_).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(YgT _ _ _ V)as(w& ->);destruct(YMg en(strlit "si")0 w V)as(ptr&B&W);unfold Ya in B;rewrite Si in B;injection B as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as<-.
exact World.
Qed.
Local Opaque evaluate Yi guestAst.
Theorem beacon_payload_world input ctxt s0 k b lower pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->Yfyd b pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start b Route(proj1 M)At)as(out&Visit&Path).
pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
assert(T:lower<=clock out)by(pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Path));lia).
assert(L:Ya out(strlit "pl")pl)by(unfold Ya in*;rewrite<-Keep;exact Pl).
destruct(output_payload_world input ctxt s0 k lower out pl D U P Visit T L)as(ws&W&End).
exists ws;rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Yaq out _ _(proj1(path_mapped _ _ _ _ M Visit))eq_refl(YdD _ _ _ _ _ Path))).
exact(conj W End).
Qed.
Lemma beacon_world_floor input ctxt s0 k b lower pl p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->lower<=clock b ->Ya b(strlit "pl")pl ->reached YaM b p s ->Yfyd s pl.
Proof.
intros D start U P At Cut Pl Path.
destruct(beacon_payload_world input ctxt s0 k b lower pl D U P At Cut Pl)as(ws&W&End).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
exists ws;rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)YaM b p s C eq_refl Path)).
exact(conj W End).
Qed.
End Qc45.
Module Qc46.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QNA QbcG Q9A QO0 QbyY QEF QbnH QbZ1 QbZ0 QE5 QbWs QbZ7 Qas QT QeY Qb1 Qan Qap QaG QbD QGj Q7k QaE QbP QaV QbEJ Qbo QmL QaM QQ QbF QjM Qba Qac Qai Qb4 Qq8 QJ QaU Qab Qaj QlI QY QN QG Qaz Qlk Qar Qa7.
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
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhSO input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall pre en mid,evaluate(Ydu(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhIi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Layout pre ->Ytp pre t ev ->Layout t/\Ycs t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(Y2c start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfRT op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Yj6 start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgRL en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YgRS h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t/\Ycs t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfRU op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP L(Y2e t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(YgRY h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qc46.
Module Qc47.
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
Import QaD QcD QblM QyT QE5 QEU Qas Qwr QaE QnT Qlb QeR Qp9 Qbh QN Qau Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YhSP {F}(start x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall ws item,Yay x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Yk9 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Ydo x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Ydo x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yjd x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(Yl7 x hp ws item Base Ready b len R)as(_&_&End).
unfold YD in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YuG x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
destruct Cache as(_&_&_&q&o&f&w&L&Sep).
pose proof(Ydo x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(Ysg x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YgtX x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;try solve[unfold YD in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcE x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YD in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qc47.
Module Qc48.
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
Import QmW Qb8m Qbz8 Qc46 QaH Qbc.
Import QbeA Qbe9 Qbdv Qbwi QbdW Q18 QmB Q9A QbZJ QbdY Qbwj QbnZ Qbdw Qbdx Qbwk QbgI QbgP QEF QWb QbZA Q7X Qbc7 Qbwl QSf QE5 QbWs Qbn3 QbmT Qbwm Qbdr Qbe6 Qas QZ QT Qb1 Qan QaF FrameIterationWork Qbk QbJ QaG Qft Qzs QaE QoL QQ Qbu Qac Qhb Qai QJ Qab QY QN QG Qaz.
Import Qc47 QbnG QbnQ Qbf2 QNA Qe5 QaU Qad Qae.
Import alignment.
Import Parameters.
Import QbU8 QbnE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhSQ op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim).
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhJc start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhSO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgbM input ctxt s0 k sys s s op lower bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgbJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgSJ s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgS3 s bs pl rows n bo arr tx log buf address msg fence first lo start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(Yax op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Ygcw s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Yqc en ev rec).
{ unfold Yqc,Yl;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YgcW en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaC en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (Yhj pre en ev rec _(eq_sym(f_equal fst Data)) (Ygd7 s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgdC en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygxb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yn mid stop).
{ change(Yn(Yj mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ygfa en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
refine(YhSP start pre mid top stop bs pl rows n bo arr tx log buf address msg fence first lo kb Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygxu input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End Qc48.
Module Qc49.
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
Import QcD Qbe9 QmW Qhe Qb8m QNA Qbz8 Q18 QbeJ QyT QbeH Q9A Qbca QDs Qc2S QO0 QbeG QbgK QbgS QbgI Qbno QDQ QbgU QbgW QbZA QE5 Qbe6 QqS QEU Qas QT Qb1 Qan QaF Qbk QbJ QaG Qft Qzs QaE QoL Qbo QmL QQ QaH Qbc Qac Qai QJ QaU Qab Qaj QY QN QG Qaz Qar Qbl5 QbWw Qe5 Qbnn QD9 QbU8 QbnE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhSR op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP.
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhJc start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhPA s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact E).
assert(Flow:YaX(@None(result 64)))by exact Logic.I.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgdW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygiw s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YgdT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgdR s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgYv s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgSR s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Ygcw s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ AtEn))as Clock.
assert(Aen:YZ en).
{ refine(YwF input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(YeG pre en ev rec Same Stack)as St.
pose proof(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaC pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Ygd7 s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y8J pre bs pl rows n bo arr tx log buf address msg fence first lo labels Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(Y3D s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YBm en).
{ refine(Y3o _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(Y0B h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ygis pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YTe h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
pose proof(proj1 Prefix)as PreCache.
destruct(Yk9 pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(Ypm pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
destruct(YgyZ pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys input ctxt s0 k lower en mid ev rec tail root stack D U P Root AtEn Bottom Ceiling Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(Ready&Band).
assert(PlacedMid:Ycm mid ws bs).
{ apply(Yhg pre mid ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Low Top;apply Band;lia. }
assert(Initial:YoI s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(YgyR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(YgyY pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)as Last.
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct(live_cache_unique pre ws item w q PreCache(proj1(proj2(Initial w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;exact(conj Work(conj PW(conj PlacedMid(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
Qed.
End Qc49.
Module Qc4A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QmW Qzk QA1 Q8D QbgI QbkV QE5 Qas QT QZl Qan QzU Qco QaF QaG QaE QoL QQ QaH Qai QJ QY QN QG Qaz QdZ.
Import Qb4 QbU8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhSS input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->G t/\Ycs t/\Live t/\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
destruct(Ygrn input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(Gt&StackT&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
- destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,items;exact State|exact Bound].
- exists ws,next,items;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qc4A.
Module Qc4B.
Import QnM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QmW Qbkf Qbkz QbcG Qzk QA1 Q8D QbgI Qba2 QE5 Qas QT QZl Qan QzU Qco QaF Qaa QaG QaE QoL QQ QaH Qai QJ QY QN QG Qaz QdZ.
Import Qb4 QbU8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhST input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->G t/\Ycs t/\Live t/\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Target Layout.
pose proof(YjX input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
destruct(YkK s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YNw ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(proj1(proj2 Target))as Marks.
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&K&Place).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
destruct K as[K0|K0].
- destruct(Ygsh input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia)Lev)as(Gt&StackT&new&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
- destruct(Ygs5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache items(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia)Lev)as(Gt&StackT&new&RowsT&Pt&next&Ct&GapT&LocT&Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+destruct RowsT as(prior& (rn&State) &Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qc4B.
Module Qc4C.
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
Import QmW Qbl5 Qblb Qb8m QbWw QbgI QE5 Qas QT Qan QaF QaG Qzs QaE QoL QQ QaH Qai QJ QY QN QG QbrN QbrH QbU8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhSU input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.
refine(Yh4m input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good _ Layout).
destruct Read as(Loc&Marks&_).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
exact(Yh4u s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))) (Loc ev E)Order Fetch Call).
Qed.
End Qc4C.
Module Qc4D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qjr QVo QbWB QbFs Qlu Q7y QbNc QD4 QYN Qju QfZ QbWG Qhe QyT QEb QbhQ Qdl Qbmt QbkO QbkP Qbgi Q2r QFa QEU QZ QT Qkq Qan Qvo Qaa Qah QrX QaE Qf8 QaV QtB QdJ QdE QQ Qwm Qba Qbu QeU Qac Qai QJ QaU QbR QY QN Qkc QG QMy QdB Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhSV input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Ycp bs tx msg fence first h target ->Yb7 h tx ->Ya1 start ws ->let P:=fun s=>Ycm s ws bs/\YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Yfz h s bs tx msg fence first/\rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&_&J0&Ix0&_).
refine(Ygm3 body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Placed&Cc&Rows&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Ypg x y ws bs F Placed)|].
split;[exact(YcV x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[exact(Yc2 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(YvD h x y _ _ _ _ _ F Rec)|].
exact(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Placed&Cc&Rows&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split.
{ apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&_&Keep).
pose proof Cc as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia. }
split;[exact(Yfvn ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
split;[exact(Yfex stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(YgMa stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (ex_intro _ a(ex_intro _ b(proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Placed&Cc&Rows&Rec&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yet en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(YgKV input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc Placed)|].
split;[exact(Yfvl input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split;[exact(YgKd input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows)|].
destruct(YgMW input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(Yrd h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb7 en tx).
{ apply(Yic h en tx Fields).
intros spec I;pose proof(YDh spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yt0 YrS h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YTV h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgjU input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(Ygm2 en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ destruct(Yk9 en ws bs item(proj1 Cc)Placed)as(Bottom&Ceiling).
apply(Yhg en z ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
intros q W BoundQ.
exact(YgwX input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target v D M Sys Visit U V Bottom Ceiling(proj1 L)Work Floor Kp Kb Key Get ltac:(lia)q ltac:(lia)BoundQ). }
split;[exact(Ygrc input ctxt s0 k lower sys en z ws item kb bs pl rows n bo arr tx log builder msg fence first target v D M Sys Visit U V Cc Work Floor Kp Kb Key Get ltac:(lia))|].
split;[exact(Ygrd input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(Yrd h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qc4D.
Module Qc4E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qlu Q7y QD4 Qju Qhe QyT Qc4D Qdl QbNd QbWD QFa QZ QT Qan Qvo QaF Qah QaE QaV QtB QdJ QQ Qba Qbu QeU Qac Qai Qct QJ QbR Qab QY QN QG QdB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhSW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Ycp bs tx msg fence first s target ->Yb7 s tx ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ya1 start ws ->Ycm s ws bs ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) -> (Ycm t ws bs/\YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first) /\ YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Work Placed Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys(Yh guestFn_op_selfbalance)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_selfbalance,h)=(r,y) ->Yah r ->Ya9 y ev rec/\(Ycm y ws bs/\YbV y ws item kb bs pl rows n bo arr tx log builder msg fence first) /\ YbN y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
assert(RegH:Yfz s h bs tx msg fence first).
{ refine(YvD s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb7 h tx).
{ apply(Yic s h tx Fields);intros;unfold Yl;now rewrite Mem. }
pose proof(YcV s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Cache.
assert(Id:Yfz h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(YhSV input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb D Sys Site U V Time Floor Order Before After N Lim Ch Th(Ymd bs tx msg fence first s h target RegH TK)FieldsH Work(conj(Ypg s h ws bs Eq Placed)(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh))))))))Run Good)as(Py&Cy&By&_&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))(conj(conj Py Cy)By)). }
split.
- refine(YgKX main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Lo Gap _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&C0&_);exact(conj A C0).
- refine(Yfvs main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl)At Fetch Ms N Lo Before After _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&_&B);exact(conj B A).
Qed.
End Qc4E.
Module Qc4F.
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
Import QmW Qb8m QbgI Qc4E QE5 Qas QT Qan QaF QaG Qzs QaE QoL QQ QaH Qbc Qai QJ QY QN QG QbU8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhSX input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint(_&Fields) (Ready&_) (ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
destruct(YhSW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Work Placed Prefix Live Fetch Call)as((Pt&Ct) &Rows).
exists ws,item,L0;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 Rows)))))).
Qed.
End Qc4F.
Module Qc4G.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qbi QbO Qa0 Qc2 Qau QfS Qae QaJ QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QiN QdO Qbm QbE Qdq Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QQ QbO Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QlO QLc.
Definition YhSY {F}(s:state 64 F)hp bs tx dir parts records zones members index b len:= (b=bs/\len=80) \/(b=tx/\len=72) \/(exists r,List.In r members/\YV r b len) \/YeW s hp dir parts records zones b len \/YV index b len.
Theorem YhSZ {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes:mapped s ->Yn s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->exists parts records zones old fresh index,let members:=old++fresh in let reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in YcW s hp dir parts records zones/\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\List.Forall2(YaU s tx)tx_rows fresh/\ Ydn s hp reg members/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) /\YaB s hp index/\ forall(t:state 64 F)top,Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,YhSY s hp bs tx dir parts records zones members index b len ->YD b len a ->memory t a=memory s a) ->YAv t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Ptr Before TxEnd(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&DirAway&IndexAway).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
exists parts,records,zones,old,fresh,index;cbn zeta;refine(conj Dir(conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,YD bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,YD tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a)by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a)by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YlZ s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply TxRead;unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YxF s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End Qc4G.
Module Qc4H.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv Qmu Q78 QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaJ QaD QLc Qb3 QJq QlO QqA QeX Qe2 QKz Q0I Qb4T.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Theorem YhSa {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YAv t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
Proof.
intros regular owns M(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)Bin Tin Sizes D S Row Dst Key Value Run.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(Iother:List.In other(old++fresh))by(apply in_or_app;right;rewrite FreshEq;apply in_elt).
destruct(YeGi s hp extended peers item other key(proj1(proj1 Group other Iother))Peer ltac:(congruence)ltac:(congruence))as(Fit&Query).
destruct(Yepi s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YYc t bs _ pre item post arrays);rewrite<-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-Slot;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**destruct Regions as(B&T&C&K&S0).
assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[intros b len Q;apply DirGap;exact(YxF s t hp top directory parts more records zones Dir(fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End Qc4H.
Module Qc4I.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 QbO Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 Qaws Qawu Qawn QVv QUI QfA QKz Q0I Qc4H.
Theorem YhSb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key value rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped s ->Inv s ->Yl s bs 32=Word dst ->Yl s tx 32=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->Inv t/\forall a,Yf6 pl bo a ->memory t a=memory s a.
Proof.
intros owns Inv M[G Cat]D S Row T K V Run.
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaL]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(YenH s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)as(N&Keep).
split;[split;[exact N|exact(YhSa s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)]|].
clear B. destruct G as(hp&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(P:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;apply(YeFY s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End Qc4I.
Module Qc4J.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qaa Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 Qaws Qawu Qawn QVv QUI QKz Q0I Qc4H Qc4I Qawx QaEj QaR.
Definition YhSc {F}(s:state 64 F)bs tx dst src:=Yl s bs 32=Word dst/\Yl s tx 32=Word src.
Lemma YhSd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key value rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped s ->Inv s ->YhSc s bs tx dst src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YhSc t bs tx dst src.
Proof.
intros owns Inv M[G Cat] (D&S)Row T K V Run.
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaL]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(YenH s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)as(_&Keep).
destruct G as(h&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&_).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
split;unfold Yl;[rewrite(Keep bs 80 _ BO);[exact D|]|rewrite(Keep tx 72 _ TO);[exact S|]];unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma YhSe {F}(s t:state 64 F)bs tx msg fence first owns dst src rv:mapped s ->Y7 s bs tx msg fence first owns ->YhSc s bs tx dst src ->evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->YhSc t bs tx dst src.
Proof.
intros M(h&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&_) (D&S)Run.
pose proof(Ybo2 s t h rv M H Fit Run)as Keep.
split;unfold Yl;rewrite Keep;try assumption;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qc4J.
Module Qc4K.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat Qbi QbO Qa0 Qau QfS Qae QaJ QaD QaT Qa9 QQ QT QJ QZ QaQ Qb5 QeB Qbh QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT Qaa QiN QQ QbO Qab QJ QaJ Qau Qae Qad.
Open Scope N_scope.
Import Qbi Qbm Qa0 Qa9 QlO Qc4G QWs Qc4J Qawn QqA Qbh Qb3 QfA.
Definition YhSf {F}(s:state 64 F)hp owns members dir parts records zones ix b len:=Yop owns members b len \/YeW s hp dir parts records zones b len \/YV ix b len.
Theorem YhSg {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped s ->Inv s ->YhSc s bs tx dst src ->exists hp old fresh warm parts records zones ix,let members:=(old++fresh)++warm in let reads:=YhSf s hp owns members dir parts records zones ix in Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\YcW s hp dir parts records zones/\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\List.Forall2(YaU s tx)tx_rows fresh/\ List.Forall2(YaU s msg)message_access_rows warm/\Ydn s hp owns members/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) /\YaB s hp ix/\ (forall b len,reads b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ forall(t:state 64 F)top,Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->YD b len a ->memory t a=memory s a) -> (Inv t/\YhSc t bs tx dst src) /\forall a,Yf6 pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv Map[G C] (Ds&Ss).
pose proof G as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
destruct(YBr s bs tx msg fence first hp owns G H)as(old&fresh&warm&B&T&Warm&RG&Runtime).
destruct(YhSZ s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes Map H ltac:(lia)ltac:(lia)C)as(parts&records&zones&os' &fs' &ix&Dir&CB&CT&CG&Name&Ready&Catalog).
assert(O:os'=old).
{ apply(Yif s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(Yif s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _))))))))))).
- intros b len[[Owned|(r&I&Seg)]|[Piece|Ix]].
+exact(Bounds b len Owned).
+destruct(proj1(proj1 RG r I))as(Base&Width&Wide&Live);exact(YcE s hp _ _ _ _ Live Base Wide b len Seg).
+exact(Yon s hp dir parts records zones Dir b len Piece).
+destruct Ready as(Base&Width&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span(Globals _ ltac:(cbn;tauto))(Globals(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[B0|[T0|[M0|(r&b&len&I&Seg&Wd)]]].
+exact(Out bs 80 a BO B0).
+exact(Out tx 72 a TO T0).
+apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold YD in*;lia].
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals(strlit "bal_accounts")ltac:(cbn;tauto))(Globals(Yag false)ltac:(cbn;tauto))Dom Byte).
intros b len a[(-> & ->)|[(-> & ->)|[(r&I&Seg)|[Piece|Ix]]]]Wd.
+exact(Out bs 80 a BO Wd).
+exact(Out tx 72 a TO Wd).
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg))))Wd).
+exact(Keep b len a(or_intror(or_introl Piece))Wd).
+exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold Yl;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(YeFY s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End Qc4K.
Module Qc4L.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qat Qau QfS Qae QaJ QaT Qa9 QU QQ QT Qaf QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QU QiN QQ Qab QJ QaJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 QlO QfA Qag Q2U QJq Qawp QGd.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Definition YhSh {F}(s:state 64 F)hp regions:=exists target source,Ya s(strlit "dst")(Yo target) /\Ya s(strlit "src")(Yo source) /\ Yaw source=Yaw target/\Yo target<>Yo source/\YaB s hp target/\ Ydn s hp regions[target;source].
Lemma YhSi {F}(initial s t:state 64 F)hp regions rv:mapped initial ->reached QG.entry_call initial body s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->YhSh s hp regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ memaddrs t=memaddrs s/\be t=be s/\forall b len a,regions b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M At H A Fit Bounds(dst&src&D&S&Width&Ne&Ready&Group)Run.
destruct(YeGR initial s hp regions dst[src]src M At S D(or_introl eq_refl)Width ltac:(intros r[<-|[]];exact Ne)Bounds t rv H A Fit Ready Group Run)as(top&arrays&P&Al&Span&_&_&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;refine(conj P(conj Al(conj Span(conj _(conj Dom(conj Byte _)))))).
- intros k InK;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+exact(YeGJ s t rv C Run _(or_introl eq_refl)).
+exact(YeGJ s t rv C Run _(or_intror(or_introl eq_refl))).
+exact(Yao _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run).
+exact(Yao _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_introl Reg)Cell).
Qed.
End Qc4L.
Module Qc4M.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJ QlO Qab QQ QG QT QN QJ QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qas.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QKz QaJ Qef Qe0.
Import Qax5 Qax6 Qax7 QoC Qawr Q86 QaDz QbX QsX QKz.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Qax8 Qax7.
Theorem YhSj {F}(s t:state 64 F)hp r site args:mapped s ->Ybl s hp r ->Ya s(strlit "outer")(Yo r) ->lreach YS6 s site t ->YJ site(strlit "htab_set")args ->exists en key value,Yj en=Yj s/\FLOOKUP(locals en)(strlit "bouter")=FLOOKUP(locals s)(strlit "bouter") /\ FLOOKUP(locals en)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\ YiB s(Yo r)key/\lreach YHK en site t.
Proof.
intros M R Outer At Call;unfold YS6 in At.
destruct(lreach_first _ _ _ _ At)as[(EQ&_)|(q&u&E&Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(YeH0 s _ _ _(proj1 M)A)as(-> &tab&i&Bind&T&I)end.
unfold Ya in Outer,Bind;rewrite Outer in Bind;injection Bind as<-.
destruct(YeH1 _ _ _ _ Tail Call)as((w&Guard&NZ) &Reach).
match goal with B:evaluate(item_body,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;pose proof(YFJ item_body eq_refl en fin _(proj1 M)B)as Frame;pose proof(YeGv s en hp r eq_refl R)as Ready;pose proof(YeGO en hp r Ready en eq_refl(fun _ _ _ _ _=>eq_refl))as Rows;destruct(Yblf en fin _ i _ rv T I(YeGx en _ _ Rows)B)as[Empty|(key&value&Full&Row)]end.
- subst;cbn[YeGy eval set_var set_locals locals empty_item]in Guard;rewrite FLOOKUP_UPDATE in Guard.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Guard;injection Guard as<-;contradiction.
- lazymatch type of Full with ?v=_=>subst v end.
lazymatch type of Reach with lreach _ ?u _ _=>exists u,key,value end.
split;[exact Frame|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Row Reach)]]].
Qed.
End Qc4M.
Module Qc4N.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaJ Qae QlO Qab QQ QT QN QJ QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qas.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QKz QaJ Qad Qe0 QZ Qc4M Qax8 Qax6.
Theorem YhSk {F}(s t:state 64 F)hp r bs tx dst site args:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ybl s hp r ->w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yl s bs 32=Word dst ->Yl s tx 32=Word(Yo r) ->Ya s(strlit "bouter")dst ->Ya s(strlit "outer")(Yo r) ->lreach YS6 s site t ->YJ site(strlit "htab_set")args ->exists key value,Ya t(strlit "bouter")dst/\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\ Yl t bs 32=Word dst/\Yl t tx 32=Word(Yo r) /\YiB t(Yo r)key.
Proof.
intros M H Fit R B T D S Bind Outer At Call.
destruct(YhSj s t hp r site args M R Outer At Call)as(mid&key&val&Frame&Loc&Item&Key&Reach).
exists key,val.
assert(Mm:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact M).
assert(Hm:Yn mid hp)by(change(Yn(Yj mid)hp);rewrite Frame;exact H).
assert(Dm:Yl mid bs 32=Word dst)by(change(Yl(Yj mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:Yl mid tx 32=Word(Yo r))by(change(Yl(Yj mid)tx 32=Word(Yo r));rewrite Frame;exact S).
assert(Row:YiB mid(Yo r)key)by(change(YiB(Yj mid)(Yo r)key);rewrite Frame;exact Key).
exact(YeGw mid t hp r key val bs tx dst site args Mm Hm Fit(YeGv s mid hp r Frame R)B T Dm Sm(eq_trans Loc Bind)Item Row Reach Call).
Qed.
End Qc4N.
Module Qc4O.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qawm QaR Qae QlO Qab QQ QT QN QJ QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qas.
Import SiteTracker Qaq.
Import extra.
Import panLang.
Import QKz Qe0 QZ Qax8 Qc4N Qawm.
Definition YhSl {F}(s:state 64 F)bs tx dst src:=Yl s bs 32=Word dst/\Yl s tx 32=Word src/\Ya s(strlit "bouter")dst/\Ya s(strlit "outer")src.
Theorem YhSm {F}(s t:state 64 F)bs tx msg fence first owns dst src site args target key:mapped s ->Y7 s bs tx msg fence first owns ->YhSl s bs tx dst src ->lreach YS6 s site t ->YJ site(strlit "htab_set")args ->eval t(Var Local(strlit "bouter"))=Some(ValWord target) ->eval t(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->Yl t bs 32=Word target/\Yl t tx 32=Word src/\YiB t src key.
Proof.
intros M Groups(D&S&Bind&Outer)At Call Target K.
pose proof Groups as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&_).
destruct(YeGD s bs tx msg fence first owns Groups)as(h&a&r&ac&sc&H' &_&_& (_&Slot) &_&Ready&_).
unfold Yn in H,H';rewrite H in H';injection H' as<-;rewrite S in Slot;injection Slot as ->.
destruct(YhSk s t hp r bs tx dst site args M H Fit Ready ltac:(lia)ltac:(lia)D S Bind Outer At Call)as(k&val&B&Item&Record&Source&Q).
change(Ya t(strlit "bouter")target)in Target;unfold Ya in Target,B;rewrite B in Target;injection Target as<-.
cbn[eval]in K;rewrite Item in K;injection K as<-;auto.
Qed.
End Qc4O.
Module Qc4P.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEH QlO QfA Qab QQ QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qawn QKV Qb3 Qas QaD.
Import Qaww SiteTracker Qki.
Import extra.
Import panLang.
Import Qawx Qawy QeS Qac.
Import Qax0 Qc4I Qkl Qef.
Local Abbreviation destination:=(Var Local(strlit "bouter"):exp 64).
Local Abbreviation addr_key:=(RField 1(Var Local(strlit "s")):exp 64).
Local Abbreviation inner:=(Var Local(strlit "binner"):exp 64).
Import Qc4O Qc4J Qax8 Qawx.
Theorem YhSn {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in let Stable:=fun st=>Inv st/\YhSc st bs tx dst src in mapped s ->w2n msg+176<=w2n packet ->Inv s ->YhSl s bs tx dst src ->YeGf YS6 s Stable pl bo[strlit "htab_union_into"] ->YeGf YS6 s Stable pl bo YeGa.
Proof.
intros bytes owns Inv Stable Map Gap Begin Binds Union site caller f args body ls rt z v Here Call Allowed Entry Run[Before Cells].
change((bool_decide(f=strlit "htab_new") || (bool_decide(f=strlit "htab_set") ||Ysy[strlit "htab_union_into"]f))%bool=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[New|Old].
- apply bool_decide_spec in New;subst f.
pose proof(Ygi _ _ _ _ _ _ Here Call)as Args.
change(List.In args[[panLang.Const(n2w 32);panLang.Const(n2w 8)]])in Args;destruct Args as[<-|[]].
pose proof(path_mapped _ _ _ _ Map(Y8 _ _ _ _ Here))as Mc.
destruct Entry as(vs&E&Lookup&Tick);cbn[extra.OPT_MMAP eval]in E;injection E as<-.
rewrite(proj1 Mc)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeGk _ _ _ _ _ _ D Lookup)as(-> &K&C).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
assert(EI:Inv entry)by(exact(Y7J caller entry bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes eq_refl Before)).
destruct(YeGe entry z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v Mc Gap EI K C Run)as(N&Fields).
exact(conj(conj N(YhSe entry z bs tx msg fence first owns dst src v Mc(proj1 EI)Cells Run))Fields).
- apply Bool.orb_true_iff in Old as[Setter|U];[apply bool_decide_spec in Setter;subst f|exact(Union site caller f args body ls rt z v Here Call U Entry Run(conj Before Cells))].
pose proof(Ygi _ _ _ _ _ _ Here Call)as Args.
change(List.In args[[destination;addr_key;inner]])in Args;destruct Args as[<-|[]].
pose proof(path_mapped _ _ _ _ Map(Y8 _ _ _ _ Here))as Mc.
destruct Entry as(vs&E&Lookup&Tick);rewrite(proj1 Mc)in Lookup.
pose proof(YbgF _ _ _ _ _ _ _ _ setter_decl Lookup)as ->.
destruct(Y2u _ _ _ Lookup)as(target&key&val& -> &T&K&V).
cbn[extra.OPT_MMAP]in E.
destruct(eval caller destination)as[x|]eqn:D;[|discriminate E].
destruct(eval caller addr_key)as[y|]eqn:Read;[|discriminate E].
destruct(eval caller inner)as[u|]eqn:Value;[|discriminate E];injection E as -> -> ->.
destruct(YhSm s caller bs tx msg fence first owns dst src site _ target key Map(proj1 Begin)Binds Here Call D Read)as(B&S&Row).
assert(Id:target=dst)by(destruct Cells as(C0&_);congruence);subst target.
set(en:=set_locals ls(dec_clock caller)).
assert(EI:Inv en)by(exact(Y7J caller en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes eq_refl Before)).
destruct(YhSb en z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key val v Mc EI B S Row T K V Run)as(N&Fields).
exact(conj(conj N(YhSd en z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key val v Mc EI Cells Row T K V Run))Fields).
Qed.
End Qc4P.
Module Qc4Q.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlO QaL Qab QT QN QJ QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QKV Qas.
Import SiteTracker.
Import extra.
Import panLang.
Import QeS Qe0 QaL Qax8 QarJ.
Lemma YhSo {F}(s t:state 64 F)bs tx dst src:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yan s bs 32 dst ->Yan s tx 32 src ->lreach YTb s YS6 t ->Ya t(strlit "bouter")dst/\Ya t(strlit "outer")src.
Proof.
intros Bs Ts D S At;unfold YTb in At.
destruct(lreach_first _ _ _ _ At)as[(Bad&_)|(q&u&E&Tail)];[discriminate Bad|inversion E;subst].
match goal with Eq:eval s(field_load "ts" 32)=Some _|-_=>rewrite(Ye4c s "ts" tx 32 src Ts S)in Eq;injection Eq as<- end.
destruct(lreach_first _ _ _ _ Tail)as[(Bad&_)|(q1&u1&E1&Path)];[discriminate Bad|inversion E1;subst].
match goal with Eq:eval ?en(field_load "bs" 32)=Some _|-_=>rewrite(Ye4c en "bs" bs 32 dst Bs D)in Eq;injection Eq as<- end.
unfold Ya;split;[rewrite(YjI(strlit "bouter")Ye02 _ _ _ eq_refl Path)|rewrite(YjI(strlit "outer")Ye02 _ _ _ eq_refl Path)];cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qc4Q.
Module Qc4R.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEH QlO QfA Qab QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QKV Qas.
Import SiteTracker QdG.
Import extra.
Import panLang.
Import Qe0 Qax8 QarJ Qfc.
Definition YhSp(p:prog 64):=bool_decide(p=YS6).
Example outer_iteration_check:checked_frame_control YhSp(fun _=>false)YTb=true.
Proof.
set(test:=checked_frame_control YhSp(fun _=>false)).
assert(D:forall k sh e b,test b=true ->test(Dec k sh e b)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(YhSp _);auto).
assert(W:forall g b,test b=true ->test(While g b)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(YhSp _);auto).
assert(S:forall a b,test a=true ->test b=true ->test(Seq a b)=true)by(intros a b A B;unfold test in*;cbn[checked_frame_control];destruct(YhSp _);[reflexivity|now rewrite A,B]).
assert(R:forall e,test(panLang.Return e)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(YhSp _);reflexivity).
do 4 apply D;apply S;[apply W|apply R].
change(test YS6=true).
assert(Y:YhSp YS6=true)by(apply bool_decide_spec;reflexivity).
unfold test;change((if YhSp YS6 then true else false)=true);now rewrite Y.
Qed.
Lemma YhSq {F}(s t:state 64 F)P rv:code s=Yi ->Ydrt YTb s P YS6 ->evaluate(YTb,s)=(Some(panSem.Return rv),t) ->P(Yj s) ->P(Yj t).
Proof.
intros C Step Run Seed.
refine(Y2S YTb s P C YhSp(fun _=>false)_ _ _ outer_iteration_check s t _(lr0 _ _)Run Logic.I Seed).
- intros site caller f args body ls rt Here Call Bad;discriminate Bad.
- intros p E;apply bool_decide_spec in E;subst;exact Step.
Qed.
End Qc4R.
Module Qc4S.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlO QaL QfA Qab QQ QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qawn QKV Qb3 Qas QaD.
Import Qaww SiteTracker QdG.
Import extra.
Import panLang.
Import Qawy Qac.
Import Qef.
Local Abbreviation destination:=(Var Local(strlit "bouter"):exp 64).
Local Abbreviation addr_key:=(RField 1(Var Local(strlit "s")):exp 64).
Local Abbreviation inner:=(Var Local(strlit "binner"):exp 64).
Import Qc4O Qc4J Qax8 Qc4P Qc4Q Qc4R Qfc Qawl QaT Qbm Qa0.
Definition YhSr {F}(s:state 64 F) (Inv:state 64 F->Prop)bs tx pl bo:=forall dst src,Yan s bs 32 dst ->Yan s tx 32 src ->forall e,lreach YTb s YS6 e ->YeGf YS6 e(fun st=>Inv st/\YhSc st bs tx dst src)pl bo[strlit "htab_union_into"].
Example merge_iteration_effects:checked_frame_control(fun _=>false)(YeGb YeGa)YS6=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhSs {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped s ->w2n msg+176<=w2n packet ->Inv s ->YhSr s Inv bs tx pl bo ->evaluate(YTb,s)=(Some(panSem.Return rv),t) ->Inv t/\forall a,Yf6 pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv Map Gap Init Union Run.
pose proof(proj1 Init)as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&_).
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaL]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(YeGA s bs _ _ br Block B)as(dst&_&D&_).
destruct(YeGA s tx _ _ tr Tx Tr)as(src&_&S&_).
set(Stable:=fun st=>Inv st/\YhSc st bs tx(Yo dst)(Yo src)).
set(P:=fun st=>Stable st/\forall a,Yf6 pl bo a ->memory st a=memory s a).
assert(Fr:forall x y,Yj y=Yj x ->Stable x ->Stable y).
{ intros x y Frame(I&R);split;[exact(Y7J x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes Frame I)|].
change(YhSc(Yj y)bs tx(Yo dst)(Yo src));rewrite Frame;exact R. }
assert(Seed:P(Yj s))by(split;[apply(Fr s(Yj s)eq_refl);exact(conj Init(conj(proj2 D)(proj2 S)))|intros;reflexivity]).
assert(Step:Ydrt YTb s P YS6).
{ intros x y res At Ev Good[Layout Old].
destruct(Fr(Yj x)x eq_refl Layout)as(Ix&Rec).
destruct(YhSo s x bs tx _ _ Bs Ts D S At)as(Bd&Sr).
pose proof(path_mapped _ _ _ _ Map(Y8 _ _ _ _ At))as Mx.
assert(Binds:YhSl x bs tx(Yo dst)(Yo src))by(exact(conj(proj1 Rec)(conj(proj2 Rec)(conj Bd Sr)))).
pose proof(YhSn x bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ _ Mx Gap Ix Binds(Union _ _ D S x At))as Writes.
pose proof(YeGg YS6 x s Stable pl bo YeGa Fr Writes)as Leaf.
pose proof(YeGc YS6 x P YeGa(proj1 Mx)Leaf)as Env.
exact(Y2S YS6 x P(proj1 Mx)(fun _=>false)(YeGb YeGa)Env ltac:(intros q X;discriminate X)YS6 merge_iteration_effects x y res(lr0 _ _)Ev Good(conj Layout Old)). }
destruct(YhSq s t P rv(proj1 Map)Step Run Seed)as(L&Keep).
exact(conj(proj1(Fr(Yj t)t eq_refl L))Keep).
Qed.
End Qc4S.
Module Qc4T.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat Qbi Qp9 Qa0 Qfi QfS Qae QaJ QaD QaT QWh Qa9 QY QQ QT Qaf QJ QaQ Qcq Qb5 QiN QdO Qbm Qdq Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN QQ Qac Qab QJ QaJ Qae.
Open Scope N_scope.
Import Qbi Qbm Qdq Qa0 Qa9 QlO Qc4J Qawn Qb3 QfA.
Import Qc4K Qc4L Qc4S QKV Qok Qef Qh0 SiteTracker.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Definition YhSt {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:=let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in(forall u,reached YTb s union_body u ->Inv u ->forall hp old fresh warm parts records zones ix,Yn u hp ->YcW u hp dir parts records zones ->List.Forall2(YaU u bs)(block_rows++[YaL])old ->List.Forall2(YaU u tx)tx_rows fresh ->List.Forall2(YaU u msg)message_access_rows warm ->Ydn u hp owns((old++fresh)++warm) ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->YhSh u hp(YhSf u hp owns((old++fresh)++warm)dir parts records zones ix)).
Theorem YhSu {F}(initial s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped initial ->reached QG.entry_call initial YTb s ->YhSt s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ->YhSr s Inv bs tx pl bo.
Proof.
intros bytes owns Inv Map Root Pairs dst src D S e At site caller f args body ls rt z v Here Call One Entry Run[I Rec].
change((bool_decide(f=strlit "htab_union_into") ||false)%bool=true)in One.
rewrite Bool.orb_false_r in One;apply bool_decide_spec in One;subst f.
pose proof(Y8 _ _ _ _ At)as A.
pose proof(reached_trans _ _ _ _ _ _ A(Y8 _ _ _ _ Here))as C.
pose proof(YeF _ _ _ _ _ _ _ _ _ C Call Entry)as U.
pose proof(YN _ _(proj1 Map)_ _(reached_trans _ _ _ _ _ _ Root C))as Code.
destruct Entry as(vs&E&Lookup&Tick);rewrite Code in Lookup.
pose proof(YbgF _ _ _ _ _ _ _ _ union_decl Lookup)as ->.
set(en:=set_locals ls(dec_clock caller))in*.
pose proof(reached_trans _ _ _ _ _ _ Root U)as Site.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(EI:Inv en)by(exact(Y7J caller en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)).
destruct(YhSg en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src M EI Rec)as(hp&old&fresh&warm&parts&records&zones&ix&H&Al&Fit&Dir&B&T&W&Group&Name&Ready&Bounds&Restore).
destruct(YhSi initial en z hp _ v Map Site H Al Fit Bounds(Pairs en U EI hp old fresh warm parts records zones ix H Dir B T W Group Name Ready)Run)as(top&Last&Align&Span&Names&Dom&Byte&Read).
exact(Restore z top Last Align Span Names Dom Byte Read).
Qed.
End Qc4T.
Module Qc4U.
Import Qac Qbw Qb3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlO QfA QY Qab QQ QG QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import panLang.
Import Qawn QV6 QKV.
Import QpZ QaX Qwm Qawv Qc4T Qc4S QaD Qas.
  Theorem YhSv {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->w2n msg+176<=w2n packet ->Inv x -> (Ypx y \/YhSt y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->Inv z/\forall a,Yf6 pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 Inner.
pose proof(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Route))as Site.
rewrite installed_union_order in At,Route;cbn[fold_right YT1]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YOo initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(YeGZ initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1)as(G1&K1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YOo initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(YeGZ initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2)as(G2&K2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YOo initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(YeGZ initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3)as(G3&K3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YOo initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(YeGZ initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4)as(G4&K4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YOo initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(YeGZ initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5)as(G5&K5).
assert(Tail:Inv z/\forall a,Yf6 pl bo a ->memory z a=memory u5 a).
{ destruct Inner as[Empty|Pairs].
- pose proof(Ye4g u5 z ret Empty Run)as Eq.
split;[exact(Y7J u5 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq G5)|].
intros a _;exact(f_equal(fun st=>memory st a)Eq).
- exact(YhSs u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret(path_mapped _ _ _ _ M Site)Room G5(YhSu initial u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop M Site Pairs)Run). }
destruct Tail as(Final&K);split;[exact Final|].
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.
End Qc4U.
Module Qc4V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb3k QfO Q5t Q7I QQ Qab Qac QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD Qdt QhA Qau Qat Qa0 QZ Qa9 QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qauj QeO Qazf Qio.
Lemma scan_words_same_memory {F}(s t:state 64 F)tx:memory t=memory s ->YnD s t tx.
Proof. unfold YnD,Yl;intros E;rewrite E;auto. Qed.
Lemma scan_words_trans {F}(s u t:state 64 F)tx:YnD s u tx ->YnD u t tx ->YnD s t tx.
Proof.
intros(A&Fields)(B&Next);split;[exact(eq_trans B A)|intros aw H off I;exact(eq_trans(Next aw(eq_trans A H)off I)(Fields aw H off I))].
Qed.
Theorem YhSw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YnD s t tx/\forall b len a,owns b len ->YD b len a -> (w2n a+8<=w2n key \/w2n key+52<=w2n a) ->memory t a=memory s a.
Proof.
intros base owns key M Sk(Before&After)Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&_)|(u&mid&At&K&G&D&B&Write&Mark&Final&_)].
- pose proof(f_equal fst Same:memory t=memory s)as E;split;[now apply scan_words_same_memory|intros;now rewrite E].
- pose proof(YeZX s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(YenA s u bs tx msg fence first owns key 52(proj1 Inv)Own ltac:(lia)ltac:(lia)Write)as Prefix.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj u mid 40 "k" tx(Yo q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrY u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Fields:YF7 en transaction_code tx(Yo q)key).
{ split;[change(FLOOKUP(globals(Yj en))(strlit "ts")=Some(ValWord tx));now rewrite Entry|].
split;[change(memaddrs(Yj en)(tx+n2w 40)%w);rewrite Entry;exact(proj1 Slot)|].
split;[change(Yl(Yj en)tx 40=Word(Yo q));rewrite Entry;exact(proj2 Slot)|auto]. }
destruct(YeyR en fin bs pl rows n bo arr tx log buf msg fence first packet stop r(ex_intro _ tx(ex_intro _(Yo q)(ex_intro _ key Fields)))Me(proj1 Ie)Ev)as(Head&Keep).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
split.
+eapply scan_words_trans;[exact Prefix|];eapply scan_words_trans;[exact(scan_words_same_memory u en tx A)|].
eapply scan_words_trans;[exact Head|apply scan_words_same_memory;exact(eq_trans E Z)].
+intros b len a O Cell Away;rewrite E,Z,(Keep b len a O Cell),A;exact(Write a Away).
Qed.
End Qc4V.
Module Qc4W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO Q7I QQ QG QY Qab Qac QT QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qa9 QaT Qb3 QaQ.
Import lemmas.
Import Qb7j Qc4V QfA QawJ QbO.
Theorem YhSx input ctxt s0 k out s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body s ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YnD s t tx/\forall a, ((88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->memory t a=memory s a.
Proof.
intros owns D start Root Site Ord Low PL BO BOend Init Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
destruct(Yo3 input ctxt s0 k out _ s D Root Site)as(owner&B&Key).
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
destruct(YhSw s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Ms Key Ord Low Init Run)as(Header&Keep).
split;[exact Header|intros a[Older|Field]];destruct Ord as(Before&After).
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;unfold YbE;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
+left;lia.
- destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(w2n_lt bs);lia)BOend Field)as(b&len&R&W).
exact(Keep b len a(or_introl(or_introl(or_introl R)))W(proj2(YeFZ pl bs(YE bs)bo PL ltac:(lia)BO BOend a Field))).
Qed.
End Qc4W.
Module Qc4X.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU QbLV QHT Qbok Qb83 QavK Q3o Qev QeN.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qht Qb6r Qb84 Qbol QzC Qbom.
Theorem YhSy input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x index_body en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->aligned 3 buf ->YbA en msg ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->(Tables t/\YbA t msg) /\Ymf en t tx(Yew owns lo bs arr buf).
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(wanted:=Yew owns lo bs arr buf).
set(Inv:=fun u=>(Tables u/\YbA u msg) /\Ymf en u tx wanted).
assert(Transfer:forall u v,Yj v=Yj u ->Inv u ->Inv v)by(intros u v E((Tu&Su) &O);exact(conj(conj(Frame u v E Tu)(YmU u v msg E Su))(YtY en u v tx wanted O(YDd u v tx wanted E)))).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
apply(Transfer(Yj t)t(eq_sym(Id t))).
refine(YeDF en buf Inv Me _ _ t ret KB(Transfer en _(Id en) (conj(conj Init Stable)(YDd en en tx wanted eq_refl)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as((Ta' &Sa) &O).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb&Fd&Words).
split;[exact(conj Tb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|].
apply(YtY en a b tx wanted O);split;[exact Fd|intros w(_&_&_&Away&_);exact(Words w Away)].
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out a _ D Root OA), <-(YiY input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yq7 false)a)in Reach.
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as((Ta' &Sa) &O).
split;[exact(Yh0G input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))|].
exact(YtY en a b tx wanted O(Yh0H input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
Qed.
End Qc4X.
Module Qc4Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qab QN QT Qaf QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k Qas QeN QfA Qaf SiteTracker QJ.
Import alignment.
Import Qc4X Qboj QTG Qaua QauY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Lemma YhSz {F}(initial x en:state 64 F):code initial=Yi ->reached QG.entry_call initial YbX x ->reached YbX x index_body en ->Yj en=Yj x.
Proof.
intros C Start At.
destruct(YeBG YbX initial x en eq_refl eq_refl C Start At)as(caller&addr&Call&In&Arg&Entry).
destruct(YeBU YbX initial x caller addr iteration_index_scope C Start Call In)as(b&item&finish&aw&i&value&Iter&Aw&T&I&Item&Origin&Exit).
pose proof(YeBa x b(YN _ _ C _ _ Start)Iter)as ->;congruence.
Qed.
End Qc4Y.
Module Qc4Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO Q5t QQ Qab Qac QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qa0 QZ Qa9 QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qauj Qazf Q5u Qio QbO Qc2 QcH Qas QeO.
Import alignment.
Import Qht Qb6r QbKt Qb45.
Theorem YhT0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YbA t msg.
Proof.
intros base owns key M Sk(Before&After)Early Inv Stable Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA u msg ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->YbA v msg).
{ intros u v Tu Su Mem G D B;apply(Yeoj u v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Tu Su(conj Before After)Early G D B);intros;now rewrite Mem. }
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- exact(Frame s t Inv Stable(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YeZX s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(Yeoj s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Inv Stable(conj Before After)Early G D B Write)as Su.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj u mid 40 "k" tx(Yo q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrY u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Bound:Yl en tx(record_offset spec)=Word(Yo q)).
{ change(Yl(Yj en)tx 40=Word(Yo q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,YcI key(record_key_size spec)a ->exists b len,YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(Yepo en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yo q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val Ev)as Done.
pose proof(YrY fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
pose proof(YfoF en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec(Yo q)key(n2w 1)r Ie(YmU u en msg Entry Su)Member Bound Me Tab Key Val Ev)as Sf.
exact(Frame mid t End(YmU fin mid msg Exit Sf) (f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End Qc4Z.
Module Qc4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k Qas QeN Qcv QfA SiteTracker QJ.
Import alignment.
Import Qc4X Qboj QTG QauY Qev.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z QcL Qf0 Qag.
Example account_scan_normal_fallthrough:falls_through YbX=true.
Proof. reflexivity. Qed.
Example account_scan_key_scope:keeps_key Ybm Yht Ybb=true.
Proof. reflexivity. Qed.
End Qc4a.
Module Qc4b.
Import Qdq.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ Qab QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD Qbh QhA Qau Qat Qa0 QZ Qa9 Qaa QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qio Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l.
Import Qb7s Qb80 QzS QaQ Qas Qaa QdO QAW.
Local Abbreviation allocation:=(YhT false).
Import Qb83 Qb84 ProtectedGlobal QaD Qbh Qbm QbE QaT.
Import QVC QSw Q0l QMF Qb7w.
Theorem YhT1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->Y7 s bs tx msg fence first owns ->Yj7 s bs tx msg owns X -> (forall b len,X b len ->Y b len) ->Yeym t bs tx Y ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yj7 t bs tx msg owns Y.
Proof.
intros owns key M Sk(Before&After) (hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&B&T&W&Gr&ND&Bounds)Cov Ext Mark Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec T Member)as(xs&r&ys&Eq&Slot&Wd&Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R&Apart).
assert(KeyReg:owns key 64)by(left;left;apply Qio.active_key_region).
assert(Safe:forall p size,YV r p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size KeyReg S);unfold YU in*;lia. }
destruct(YeyT s t hp tx key r rv M H A Max Sk ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Ts Slot R Safe Run)as(_&_&Keep).
assert(KeptWord:forall p size off,owns p size ->YU p size key 52 ->off+8<=size ->Yl t p off=Yl s p off).
{ intros p size off Own Gap Off;destruct(Bounds p size Own)as(L&Size&End).
unfold Yl;apply(Keep p size);try assumption;[intros c k S;exact(Apart p size c k Own S)|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(TxReg:owns tx 72)by(left;left;right;auto).
assert(TxWord:forall off,off+8<=72 ->Yl t tx off=Yl s tx off)by(intros;apply(KeptWord tx 72);[exact TxReg|unfold YU;lia|assumption]).
refine(Yez3 s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply(KeptWord bs 80);[left;left;left;left;auto|unfold YU;lia|].
apply in_app_or in J as[J|[<-|[]]];[exact(YjB _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;apply TxWord;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate||reflexivity.
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Own)as(L&Size&End).
unfold Yl;apply(Keep fence(w2n first-w2n fence));try assumption;[unfold YU;lia|intros c k S;exact(Apart _ _ c k Own S)|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(Yo p=Yo r))as[Same|Different].
+right;apply(proj2 Mark top q Pt Q);rewrite TxWord by lia;pose proof(proj2 Slot)as S;change(Yl s tx 40=Word(Yo r))in S;congruence.
+left;apply(YIe s t hp top p q(proj1(proj1 Gr p Ip))Q Addr).
intros a Cell;assert(Header:YV p(Yo p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base&Width&Stride&Live).
destruct(YcE s hp _ _ _ _ Live Base Stride _ _ Header)as(L&Size&End).
apply(Keep(Yo p)88);try assumption.
*pose proof(proj2(proj1 Gr p Ip)key 64 _ _ KeyReg Header);unfold YU in*;lia.
*intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence)_ _ c k Header S).
Qed.
End Qc4b.
Module Qc4c.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO QQ Qab QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qa0 QbV QcF Qae QZ Qa9 Qaa QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qio QbO Qc2 Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qag Qb7k Qb7l.
Import Qb7s Qb80 QzS QaQ Qas Qaa QcC QdO QAW Qb5.
Local Abbreviation allocation:=(YhT false).
Import Qb83 Qb84 ProtectedGlobal QaD Qbm QbO QbE QaT.
Import QVC QcF QcC QSw Ql1.
Local Definition YhT2:=Eval vm_compute in grow_preparation 12[strlit "get_code"].
Local Definition YhT3 f:=existsb(fun g=>bool_decide(f=g))YhT2.
Local Example code_preserves_index:forallb(Qag.entry_ok(Yag false)YhT3)(functions guestAst)=true/\ keeps_key(Yag false)YhT3 body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhT4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YBC s bs X ->YBC t bs X.
Proof.
intros owns key M Sk(Before&After)Early Initial Run Cover.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec T Member)as(xs&r&ys&Eq&Slot&W&Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(R:YaB s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(MemberB:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B MemberB)as(xs0&q&ys0&EQ&QB&QW&QS).
assert(Old:List.In q old)by(rewrite EQ;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
pose proof(Strong q InQ(or_introl Old))as Q.
destruct Runtime as(heap&old0&fresh0&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,YV r p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qio.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(YeyT s t hp tx key r rv M H A Max Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot(YaQ s hp r R)Safe Run)as(_&_&Keep).
assert(Ne:Yo r<>Yo q).
{ intros E;pose proof(Yba s hp hp r q(proj1(proj1 G r InR))(proj1(proj1 G q InQ))E)as Id.
change(Yaw r=52)in W;change(Yaw q=20)in QW;congruence. }
assert(QH:YV q(Yo q)88)by(left;auto).
assert(IH:YV ix(Yo ix)88)by(left;auto).
eapply(Yez0 s t hp bs q ix X);[exact H|exact Q|exact Ready|exact(proj2 QB)|exact Name| |exact(Yao _ _(proj1 code_preserves_index)(_,s)(proj1 M)(proj2 code_preserves_index)_ _ Run)| | |exact Cover].
- assert(Reg:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx bs 80)by(left;left;auto).
pose proof(Bounds bs 80(or_introl(or_introl Reg)))as Low.
unfold Yl;apply(Keep bs 80);try lia;[unfold YU;lia|intros c k S;exact(Apart bs 80 c k Reg S)|unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
- intros a InA;pose proof(Ydw s hp q _ _ Q QH)as Span;pose proof(proj1 Q)as Low.
pose proof(proj2(proj1 G q InQ)key 64 _ _ ltac:(apply Qio.active_key_region)QH)as Gap.
apply(Keep(Yo q)88);[change sourceBase with 2701131776 in Low;lia|lia|lia|unfold YU in*;lia|intros c k S;exact(proj2 G r q InR InQ Ne _ _ c k QH S)|exact InA].
- intros a InA;pose proof(Ydw s hp ix _ _ Ready IH)as Span;pose proof(proj1 Ready)as Low.
apply(Keep(Yo ix)88);[change sourceBase with 2701131776 in Low;lia|lia|lia|unfold YU;lia| |exact InA].
intros c k S;pose proof(IXapart c k _ _(or_intror(or_intror(ex_intro _ r(conj InR S))))IH);unfold YU in*;lia.
Qed.
End Qc4c.
Module Qc4d.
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
Import Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qas QcF QZ QeN QaT QbE QaR Qb7w Qazg.
Lemma YhT5 {F}(s t:state 64 F)bs tx msg fence first owns X:Y7 s bs tx msg fence first owns ->YeZY s t tx(Build_record_table 40 52 56 8) ->Yeym s bs tx X ->Yeym t bs tx X.
Proof.
intros(hp&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&Tr&_&G&_)(Slot&Fields)(Key&Cover).
split;[exact Key|];intros top q Qt Rq Fq b len Piece.
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec Tr Member)as(xs&r&ys&Eq&Bind&_).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R;pose proof(proj2 Bind)as Fr.
change(Yl s tx 40=Word(Yo r))in Fr;change(Yl t tx 40=Yl s tx 40)in Slot.
assert(Addr:Yo q=Yo r)by congruence.
assert(D:YEc t(Yo r)=YEc s(Yo r)).
{ unfold YEc,YQU;repeat rewrite(Fields _ Fr)by(cbn;tauto);reflexivity. }
assert(Q:q=r)by(rewrite<-(YrX t top q Rq),Addr,D;exact(YrX s hp r R)).
subst q;exact(Cover hp r H R Fr b len Piece).
Qed.
End Qc4d.
Module Qc4e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD Qbh QhA Qs2 Qau Qat Qa0 QZ Qa9 Qaa QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qbm Qazg QaT Qa0.
Theorem YhT6 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv peer:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in List.In peer tx_rows ->List.In spec(block_rows++[YaL]) ->Yl s bs(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->mapped s ->Y7 s bs tx msg fence first owns ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YeZY s t tx peer/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros base owns InP;pose proof(YMI peer InP)as Fit;intros InSpec Field T K V M Tables Run.
pose proof(YpV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp&os&fs&ws&H&Al&Max&Bl&Tr&Fence&After&Top&Bs&Ts&Old&Fresh&Warm&Group&Unique&Bounds).
destruct(Ybv s bs _ _ spec Old InSpec)as(pre&q&post&Eq& (_&Slot) &Size&Str).
rewrite Slot in Field;injection Field as<-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready&Sep).
assert(Keep:forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L&W&Hi).
exact(Ylk s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(YfV _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yl;apply(Keep tx 72);[left;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff.
destruct(Ybv s tx _ _ peer Fresh InP)as(xs&r&ys&Er& (_&Other) &Width&Stride).
change(Yl s tx(record_offset peer)=Word(Yo r))in Other;rewrite Other in Aw;injection Aw as<-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:Yo q<>Yo r).
{ intro E;rewrite Eq in Unique;repeat rewrite<-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fs++ws))(Yo q)Unique).
rewrite<-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L&W&Wide&Live);assert(Seg:YV r(Yo r)88)by(left;auto).
destruct(YcE s hp _ _ _ _ Live L Wide _ _ Seg)as(Low&Len&Hi).
unfold Yl;eapply(Ylk s t hp q key val rv Ready H Max M T K V Run(Yo r)88 _ Low Len Hi(proj1(YfV _ _)Apart _ _ Seg)).
unfold YD;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc4e.
Module Qc4f.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t Qrz QKz Qab QU Qazg QaT Qa0 Qc4e.
Theorem YhT7 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in List.In peer tx_rows ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YeZY s t tx peer/\forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros owns InPeer M Inv Addr Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
destruct(YhT6 en fin bs pl rows n bo arr tx log buf msg fence first packet stop YaL _ addr(n2w 1)rv peer InPeer Member D T K V Me(proj1 Ie)Body)as((Aw&Fields) &Kept).
split.
- split.
+change(Yl(Yj t)tx(record_offset peer)=Yl(Yj s)tx(record_offset peer));rewrite Exit,<-Entry;exact Aw.
+intros aw AwSlot off I;change(Yl(Yj t)aw off=Yl(Yj s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(Yl(Yj en)tx(record_offset peer)=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End Qc4f.
Module Qc4g.
Import Qas Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa QhI Qan QbY Qab Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import QbO QbE QhW Qh9 Qc1 Qc7.
Import alignment.
Import QfO QaD Qas Qb3 Qbh QZ Qaa QbE Qazg QaT Qa0.
Theorem YhT8 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YeZY en last tx peer/\forall b len a,owns b len ->YD b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns InP;pose proof(YMI peer InP)as Fit;intros D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
split.
- split.
+unfold Yl;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros aw Slot off InOff.
destruct(Ybv en tx _ _ peer Tr InP)as(xs&q&ys&Eq& (_&Field) &W&Stride).
change(Yl en tx(record_offset peer)=Word(Yo q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V&Wd&Wide&Live) &Apart).
assert(Seg:YV q(Yo q)88)by(left;auto).
destruct(YcE en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold Yl;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B[L0 E]Lo;destruct(Bounds b len B)as(_&_&End);apply Old;lia.
Qed.
End Qc4g.
Module Qc4h.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU Qb8B Qb88 Q5t Qkt Qb8D Qazg QaT Qa0 Qc4f Qc4g.
Theorem YhT9 input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YeZY s t tx peer/\forall b len a,owns b len ->YD b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns InPeer D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[split|].
+exact(f_equal(fun z=>Yl z tx(record_offset peer))Eq).
+intros q Sq off O;exact(f_equal(fun z=>Yl z q off)Eq).
+intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(YhT7 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv peer InPeer Me Te In Exec)as((Aw&Fields) &MarkW).
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
destruct(Yez7 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root To),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(YhT8 input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret peer InPeer D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)RunW ltac:(lia))as((Bw&Later) &WitW).
assert(Bf:Yl before tx(record_offset peer)=Yl fin tx(record_offset peer))by(exact(f_equal(fun z=>Yl z tx(record_offset peer))Next)).
split;[split|].
+change(Yl(Yj t)tx(record_offset peer)=Yl(Yj s)tx(record_offset peer));rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+intros q Sq off O;change(Yl(Yj t)q off=Yl(Yj s)q off);rewrite Exit,<-Entry.
assert(Se:Yl en tx(record_offset peer)=Word q)by(change(Yl(Yj en)tx(record_offset peer)=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>Yl z q off)Next)(Fields q Se off O))).
+intros b len a Own Cell Lo;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End Qc4h.
Module Qc4i.
Import Qas Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI QbY Qab Qat QfS Qfi QbV Qa0 Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE.
Import alignment.
Import Qnr QfO Qas Qbh QbE Qaup QzS QG Qaa Qab Qazg QaT Qa0.
Theorem YhTA {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv spec:List.In spec tx_rows ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT false)s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(YhT false,s)=(Some(panSem.Return rv),t) ->YeZY s t tx spec/\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128/\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros Member;pose proof(YMI spec Member)as Fit;intros M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Run.
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YPu bs tx(old++fresh)b k \/(b=n2w 88/\k=prefix)).
assert(IdxEnd:w2n(Yo index)+88<=w2n hp)by(exact(proj2(Ydw s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,YuR pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L&W&Wide&Live);exact(YcE s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yau(YuR pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Ydw s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(YeBx initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&_&_&_&_&_&_&Words).
split.
- split.
+unfold Yl;apply(Words tx 72);[left;right;left;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+intros aw Slot off In.
destruct(Ybv s tx _ _ spec Tr Member)as(xs&q&ys&Eq& (_&Field) &W&Str).
change(Yl s tx(record_offset spec)=Word(Yo q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:YV q(Yo q)88)by(left;auto).
assert(Pin:pinned(Yo q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_&_&End).
assert(Own:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
unfold Yl;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
*unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q)_ _ _ _ Own Seg);[right|left];lia.
- intros a Lo[End|(End&Outside)].
+apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+apply(Words(n2w 88)prefix);[right;auto|unfold YD,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End Qc4i.
Module Qc4j.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QG QJ Qaf QY Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 Qb9 Qc1 Qan Qah Qai QbLV QHT.
Import alignment.
Import QbLX Qaw QzC QbLY Qazg QaT Qa0 Qc4h Qc4i.
Theorem YhTB input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YeZY s t tx peer.
Proof.
intros owns Tables InPeer D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfph input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
destruct(YhT9 input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v peer InPeer D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as(Rd&Rw).
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
destruct(YhTA start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret peer InPeer M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)Alloc)as(Ad&Aw).
exact(YeZa s g t tx peer(YeZZ s g tx peer En)(YeZa g m t tx peer Rd(YeZa m a t tx peer(YeZZ m a tx peer After)(YeZa a z t tx peer Ad(YeZZ z t tx peer Exit))))).
Qed.
End Qc4j.
Module Qc4k.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qaa QbO Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU QbLV QHT Qbok Qb83 QavK Q3o Qev QeN.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qht Qb6r Qb84 Qbol QzC Qbom QaT Qa0 Qazg Qc4j QbO Qas Qaa.
Theorem YhTC input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret peer:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x index_body en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->aligned 3 buf ->YbA en msg ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->(Tables t/\YbA t msg) /\YeZY en t tx peer.
Proof.
intros owns Tables InPeer D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(Inv:=fun u=>(Tables u/\YbA u msg) /\YeZY en u tx peer).
assert(Transfer:forall u v,Yj v=Yj u ->Inv u ->Inv v)by(intros u v E((Tu&Su) &O);exact(conj(conj(Frame u v E Tu)(YmU u v msg E Su))(YeZa en u v tx peer O(YeZZ u v tx peer E)))).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
apply(Transfer(Yj t)t(eq_sym(Id t))).
refine(YeDF en buf Inv Me _ _ t ret KB(Transfer en _(Id en) (conj(conj Init Stable)(YeZZ en en tx peer eq_refl)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as((Ta' &Sa) &O).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb&Fd&Words).
split;[exact(conj Tb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|].
apply(YeZa en a b tx peer O).
assert(Own:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
exact(YeZb a b bs tx msg fence first owns buf 64 peer InPeer(proj1 Ta')Own ltac:(lia)Hi Words).
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out a _ D Root OA), <-(YiY input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yq7 false)a)in Reach.
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as((Ta' &Sa) &O).
split;[exact(Yh0G input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))|].
exact(YeZa en a b tx peer O(YhTB input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v peer InPeer D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
Qed.
End Qc4k.
Module Qc4l.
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
Import QN QT QU Qa1 QaB Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcL Qf0 Qab QaQ QQ Qbg Qfv QJ Qaf Q3o Qev Qef Qasc Qasd QHT Qvg QaM.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P Q:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition YhTD p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->P(Yj s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Q(Yj t).
Hypothesis Hit:forall u,P u ->Q u.
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YvZ p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t).
Hypothesis Miss:YhTD(Yq7 storage).
Lemma YhTE p q:YvZ p ->falls_through p=true ->YhTD q ->YhTD(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(YaG _ _ _ _ _ Fall Run)as(mid&Put&Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L&G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma YhTF retshape args g e:YhTD(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq7 storage))).
Proof.
intros s t rv At K Live Run;destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YN _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Ysl _ mid val(YN _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yj pre=Yj s)by(exact Frame);rewrite Exit.
destruct(Ye5d _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit&Body)].
- rewrite H,Fr;now apply Hit.
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.
Theorem YhTG {F}storage(start:state 64 F)(buf:word 64)(P Q:state 64 F->Prop): (forall u,P u ->Q u) ->mapped start -> (forall p s t,YvZ p ->reached(builder_index_body storage)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t)) ->YhTD storage start buf P Q(Yq7 storage) ->forall t rv,FLOOKUP(globals start)Ybm=Some(ValWord buf) ->P(Yj start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->Q(Yj t).
Proof.
intros Hit M Key Miss t rv B Live Run.
assert(At:reached(builder_index_body storage)start(builder_index_body storage)start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
all:rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
all:change(FLOOKUP(globals start)Ybm=Some x)in Read;rewrite B in Read;injection Read as<-.
all:rewrite Final;change(Q(Yj last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>lazymatch type of Miss with YhTD ?mode _ _ _ _ _=>assert(Prefix:YhTD mode start buf P Q q); [|exact(Prefix en last rv Visit(YaS _ _ _)Live Tail)]end end.
all:repeat first[solve[eapply YhTF;[exact Hit|exact M|exact Miss]]|eapply YhTE;[exact Key|unfold YvZ;auto 6|reflexivity|]].
Qed.
End Qc4l.
Module Qc4m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat QbV QcF QZ Qa9 Qaa QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qb7j QbO Qc2 Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l.
Import Qb7s Qb80 QzS QaQ Qas Qaa QcC QdO QAW Qb5.
Local Abbreviation allocation:=(YhT false).
Import Qb83 Q3o Qb84 ProtectedGlobal QaD QcF Qbm QbO QbE QaT.
Import QVC.
Theorem YhTH {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->forall X,YBC s bs X ->YBC t bs X.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov.
destruct(Yeyw s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Rest).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
assert(Own:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaB s hp r ->(forall b len,YV r b len ->YU buf 64 b len) ->YEc t(Yo r)=YEc s(Yo r)).
{ intros r Rdy A;assert(S:YV r(Yo r)88)by(left;auto).
pose proof(Ydw s hp r _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yl t(Yo r)off=Yl s(Yo r)off).
{ intros off O;unfold Yl;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YU in A;lia. }
unfold YEc,YQU;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,YaB s hp q/\Yo q=Yo r/\(Yl s bs 72=Word(Yo q) \/FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo q))) /\(forall b len,YV q b len ->YU buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yl s bs 72=Word(Yo q))in S.
assert(Kept:Yl t bs 72=Yl s bs 72)by(unfold Yl;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ(or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q&Q&Id&Old&Away).
assert(E:r=q)by(rewrite<-(YrX t h r(YaQ t h r Rt)),<-Id,(Same q Q Away);exact(YrX s hp q(YaQ s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End Qc4m.
Module Qc4n.
Import QBD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qae Qa9 Qaa QaT QU Qb3 QaQ.
Import lemmas.
Import Qb7j Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l QsF.
Import Qb7s Qb80 QzS QaQ Qas Qaa QdO Qb7o QAW Qlq.
Local Abbreviation allocation:=(YhT false).
Import Qb83 Q3o Qb84 ProtectedGlobal QaD QaT.
Import QVC QB5 QMP Qb8S Qbv Qld.
Theorem YhTI {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->X buf 64 ->YBC s bs X ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YPR s dir buf ->evaluate(p,s)=(None,t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X t dir packet) /\YrP s t/\ YPR t dir buf/\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yeyz s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yeyw s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
assert(Ret:YaB t hp item).
{ destruct Ready60 as(Base&WidthI&Wide&Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes item)_ Live(N.le_refl _)WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named(conj Base(conj WidthI(conj Wide Live)))b len Seg);unfold YD in C;lia. }
split;[|split;[exact(Yezb s t hp hp item H Named Ready60 ltac:(now rewrite Gl)Ret)|split]].
- refine(Yeze t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60(conj Ret Guard));[|now rewrite Gl].
refine(YqC s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)_).
intros b len Part a C;apply Words.
pose proof(YWw X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_intror Part))as Away.
unfold YD,YU in*;lia.
- apply(YezS t dir buf hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold load_table;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&Tx&_).
rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qc4n.
Module Qc4o.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU QbLV QHT Qbok QavK Q3o Qev QeN.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qht Qb6r Qb84 Qbol QzC Qbom QaT Qa0 Qc4j Qas QVC Qc4l Qlq Qb86 Qb8L QMF Qb8a QMP QB5 Qb8Q Qb8V QOH QBD Qbv QbLd Qc4m Qc4n.
Theorem YhTJ input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y u dir packet) /\ YPR u dir buf/\Yru u bs/\load_table(memory u)tx 40=load_table(memory en)tx 40/\YrP en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x index_body en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj7 en bs tx msg owns X ->Yj7 t bs tx msg owns Y) /\YBC t bs Y/\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
set(Post:=fun a=>exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns Y) /\YBC a bs Y/\Reg a Y).
assert(RegFrame:forall u v Y,Yj v=Yj u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Yezj u v dir buf E Span)(conj(YJu u v bs E S)(conj(eq_trans(f_equal(fun z=>load_table(memory z)tx 40)E)W)(YFU en u v OrU(YCR u v E))))). }
assert(Fr:forall a b,Yj b=Yj a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YUu a b bs tx msg owns X E(Cx Ce))(conj(Yeyy a b bs X E Mk)(YmU a b msg E A)))). }
assert(After:forall a b,Yj b=Yj a ->Post a ->Post b).
{ intros a b E(Y&Ext&Cx&C&T);exists Y;exact(conj Ext(conj(fun Ce=>YUu a b bs tx msg owns Y E(Cx Ce))(conj(Yeyy a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
apply(After(Yj t)t(eq_sym(Id t))).
refine(YhTG false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))Run).
- intros a(T&Trk&I0&_);exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YhTI a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhTH a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Yru b bs).
{ apply(Yezw a b bs Origin);[|exact(Y67 b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YezN a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(YiY input ctxt s0 k out a _ D Root OA),<-(YiY input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yq7 false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(Yfpp input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(Origin&SpanB&SepB&WB&Y&Ext&Step&Covered&Done).
exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered(conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))))).
Qed.
End Qc4o.
Module Qc4p.
Import QBD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ QhA Qau Qat Qa0 Qae QZ Qa9 Qaa QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qio Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l Qb7n Qb7o Qb7m Qlq QsF Qb7p QMP Qb7r QQf Qb8S QB5 Qld Qbv.
Theorem YhTK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yn s hp ->Ybl s hp r ->Yl s tx 40=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YPR s dir buf ->w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n buf<=w2n(load_table(memory s)tx 40) ->evaluate(body,s)=(Some(panSem.Return rv),t) -> (forall hp top,Yn s hp ->Yn t top ->YeyW hp top X Y) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet) /\ YrP s t/\ YPR t dir buf/\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(YeyZ s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct(Yfuv s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp item rv M Sk Plain H Named Ready60(Span hp item H Named Ready60)KeyFloor DirBuf BufTx RowFloor Run)as(top&Pt&Al&Grow&NamedT&Live&Words).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&FM&MF&FP&_&Ts&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qio.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(YeyT s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Accounts as(_&Base&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
split;cycle 1.
{ split;[exact(Yezb s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(YezS t dir buf top item NamedT Live(Span hp item H Named Ready60))|].
unfold load_table;rewrite(Keep tx 72(tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq&_)&_);destruct Dir as(_&_&LD&_);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k(or_intror(conj eq_refl eq_refl))S).
- unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
refine(Yeze t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Live Guard)).
refine(YqC s t hp top dir parts parts records zones Dir M Dom Byte Pt(proj1 Grow)(or_introl eq_refl)KeptName _).
intros p len Piece a Cell;assert(Phys:Y6G s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(YeyU X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qc4p.
Module Qc4q.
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
Import Qasg Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QdO QGx QavI Qki Qef.
Open Scope N_scope.
Import QaT Qas QaJ QZ Q7I QOQ QeN Qb5.
Import QfO Qb6o Qaww Qh0 QdG SiteTracker.
Import Qb6p Qb6q Qht Qb6r Qlq Qb7w QVC Qb85 Qb86 Qb87 QvS Qb8a Qb8V QOH Qbv Qb8c Qb8b.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=forall hp st,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s hp st ->forall b len,YV st b len ->X b len.
Import QCP.
  Theorem YhTL {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->YbA x msg -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->YlE YbX x Inv2(Ysy YexG) ->evaluate(YbX,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&T) &Su) & (Slot&Fields) &Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(Yf02 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(Yvh u v bs tx buf arr msg owns X E Mk)]|exact(YmU u v msg E Su)]|].
split;[split|];[change(Yl(Yj v)tx 16=Yl x tx 16);now rewrite E|intros aw H off I;change(Yl(Yj v)aw off=Yl x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yj v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yj v=Yj u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlE YbX x Inv2 account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeF YbX x site caller f args body ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
unfold Ysy in Vec;apply existsb_exists in Vec as(name&Ns&Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Yqi).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in*.
destruct(Frame(Yj caller)u eq_refl Pre)as((Avail&Su) &Ret&Early).
destruct Avail as(X&Inc&Facts).
destruct(proj1 Facts)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(YZg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group&Cat).
pose proof(Yezy start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(Yezz start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin&SpanT&Word).
pose proof(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:Yru last bs).
{ apply(Yezw u last bs Origin);[|exact(Y67 last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n buf<=w2n(load_table(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(Yf00 u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(YexF start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep&Slot&Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yj last)eq_refl Old)|exact(CF last(Yj last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yj caller)u eq_refl Pre)Old(CF(Yj caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk&Buf&Prefix&Index&LC);split;[exact(Yeyo start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yez6 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(YexH start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L&U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlE YbX x Inv2(fun f=>Ysy scan_readers f||account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(YeGc YbX x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2(Yj z)z eq_refl).
apply(Y2S YbX x Inv2 C(fun _=>false)_ Calls ltac:(intros p Bad;discriminate Bad)_ checked_account_scan_writers _ _ _(lr0 _ _)Run Logic.I).
apply(Frame2 x(Yj x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.
End Qc4q.
Module Qc4r.
Import Qbv QBD Qc4b Qc4c QVC QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q5t Q7I QaR QQ QG QY Qab Qac QN QT Qaf QJ Qr5 Qb9 Qaz Qef Qki Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD QZ Qas Qb3 QU QbU QeN Qh0 Qcv QfA Qaf SiteTracker Q5t QJ.
Import alignment.
Import Qc4X QzC Qht Qb6r Qboj QTG QauY Qev Qc1 Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z QvS Qb7r Qlq QOQ Qat Qb7w Qb7s Qc4d Qc4k QCP Qc4o Qc4p QB5 QOH Qb8a Qc4q.
  Theorem YhTM input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA x msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yj caller) ->Inv(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yj caller) ->Inv(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) ->Carry x ->evaluate(YbX,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YN _ _(proj1 M)_ _ Sx)as C.
refine(YhTL start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Scan Range Msg(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||Ysy[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeF YbX x site caller _ args cmd ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(YhSz start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj u))Ybm=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YhSy input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YmU x u msg Fr Stable)Ev ltac:(lia))as((Tf&Sf) &Obs).
destruct(Yf02 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(Yvh x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(YhTJ input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YCR u u eq_refl)))))Align(YmU x u msg Fr Stable)Ev ltac:(lia))as(Y&Ext&LookupAfter&NewIndexes&Got&NewSpan&NewSep&Eq40&EndOrigin).
assert(FloorT:w2n buf<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:Yeym u bs tx Y)by(destruct MkX as(Key0&Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YhTC input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YmU x u msg Fr Stable)Ev ltac:(lia))as(_&Peer).
pose proof(YhT5 u fin bs tx msg fence first owns Y(proj1(YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yj fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(Yvh fin(Yj fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(Yf02 fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(Yf00 u fin X0 Y EndOrigin Ext CovIx))))))|exact(YmU fin(Yj fin)msg eq_refl Sf)]|].
pose proof(YtY x u fin tx(Yew owns lo bs arr buf) (YDd x u tx _ Fr)Obs)as(Dsc&W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold Ysy in Code;apply existsb_exists in Code as(nm& [<-|[]] &E);apply bool_decide_spec in E;subst f.
pose proof(YeF YbX x site caller _ args cmd ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X&Inc&T&Mk) &Sc) & (Slot&Fields) &Early).
destruct(Yf02(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover&Xb&Xp&Cov&LC).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(Yeyp u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_&Mf).
destruct(YhTK u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yeya u fin hp top X H T))as(Done&Origin&NewSpan&Eq40).
assert(FloorT:w2n buf<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:Yru fin bs).
{ apply(Yezw u fin bs Origin);[|exact(Y67 fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(YhT4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(YhT4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YBC fin bs(Ygb u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YhT1 u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YhT0 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YmU(Yj caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YhSx input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv D Root To Ord Low PL BO BOend Tu Ev)as((Slot' &Fields') &W).
enough(Old:Inv(Yj fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(Ygb u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(Yf02 fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(Yf00 u fin X(Ygb u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(Yvh fin(Yj fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(YmU fin(Yj fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;exact(eq_trans(W a(Selected a A))(Early a A)).
Qed.
End Qc4r.
Module Qc4s.
Import QvS QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7I QQ QG QY Qab QN QT Qaf QJ Qr5 Qb9 Qaz Qfc Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaf SiteTracker Qfc QJ.
Import alignment.
Import Qc4X QzC Qht Qb6r Qboj QTG QauY Qev Qc1 Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a QTW QcL Qf0 Qag QSq QzC Qat QaT QbE Qa0.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import Qlq QOQ Qat QCP Qc4r.
  Theorem YhTN input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let Inv2:=fun u=>Inv u/\Carry u in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b scan_loop first_head ->Yj first_head=Yj b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) ->Carry b ->evaluate(scan_loop,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0&Inc0&Strong&Mark0);pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Row&_).
destruct(Ybv b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))as(pre&item&post&_& (Cell&_)).
assert(Frame:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&Tu&Mk) &Su) &Dsc&W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(Yvh u v bs tx buf arr msg owns X E Mk)];exact(Yf02 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(YmU u v msg E Su)]|].
exact(YtY b u v tx wanted(conj Dsc W)(YDd u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yj v=Yj u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yj first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YDd b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yj first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:YHg scan_loop first_head Inv2 YbX).
{ intros x u r It Ev Normal[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(YiM YbX account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(YeBY b x tx(Yo item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(YiY input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(YaP _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YhTM input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End&Du&Wu) &Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(YtY b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z(eq_sym(Id z))).
exact(Ybl8 scan_loop first_head Inv2 outer_guard YbX Step first_head z None(reached_root _ _)Run Logic.I Start2).
Qed.
End Qc4s.
Module Qc4t.
Import QvS QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7I QQ QG QY Qab QN QT Qaf QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaf SiteTracker QJ.
Import alignment.
Import Qc4X QzC Qht Qboj QTG QauY Qev Qc1 Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a Qf0 QzC QaT.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QBZ QKV QOQ Qat QCP Qc4s.
  Theorem YhTO input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) ->Carry b ->evaluate(Ybb,b)=(None,final) ->exists mid,reached Ybb b Ybf mid/\(Inv mid/\Carry mid) /\ (Ypx mid ->Yj final=Yj mid) /\exists last ret,evaluate(Ybf,mid)=(Some(panSem.Return ret),last) /\Yj final=Yj last/\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as C.
destruct(YeAw b final C Run)as(first_head&mid&Visit&Entry&Loop&Tail&Empty&Last).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(YhTN input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia)CF LV LI LC Cb0 Loop).
Qed.
End Qc4t.
Module Qc4u.
Import ProtectedGlobal.
Import Qfi Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qaa QbO Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO Qb5 QcC QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD QcF QcC Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU QbLV QHT Qbok QavK Q3o Qev QeN.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qht Qb6r Qb84 Qbol QzC Qbom QaT Qa0 Qc4j QbO Qas Qaa QVC Qc4l Qlq Qb86 Qb8L QMF Qb8a QMP QB5 Qb8Q Qb8V QOH QBD Qbv QbLd Qc4m Qc4n QRV QlC Qpl Qa9.
  Theorem YhTP input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y u dir packet) /\ YPR u dir buf/\Yru u bs/\load_table(memory u)tx 40=load_table(memory en)tx 40/\YrP en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x index_body en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->(forall h b len,Yn en h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) -> (forall b len,K b len ->YU b len buf 64) -> (forall h r,Yn en h ->Ybl en h r ->Yl en bs 72=Word(Yo r) ->Yau K r) -> (forall h r,Yn en h ->YaB en h r ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycf K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en/\be a=be en/\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,Yj v=Yj u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Yezj u v dir buf E Span)(conj(YJu u v bs E S)(conj(eq_trans(f_equal(fun z=>load_table(memory z)tx 40)E)W)(YFU en u v OrU(YCR u v E))))). }
assert(Fr:forall a b,Yj b=Yj a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YUu a b bs tx msg owns X E(Cx Ce))(conj(Yeyy a b bs X E Mk)(YmU a b msg E A)))). }
assert(SameFr:forall a b,Yj b=Yj a ->Same a ->Same b).
{ intros a b E(G&Dm&Bm&Mm);split;[intro gk;change(FLOOKUP(globals(Yj b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(Yj b)=memaddrs en);rewrite E;exact Dm|split;[change(be(Yj b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(Yj b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
  pose proof Initial as(Ren&SpanEn&SepEn&_&_).
pose proof(proj1 Ren)as(hen&os&fs&ws&Hen&_&Mx&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&_).
destruct(Ybv en bs _ _ YaL Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,YV q c w ->YU c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold YU in*;lia. }
destruct(proj2 Ren)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&_&ReadyAI&_&BufAI&_).
assert(hc=hen)by(unfold Yn in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a -> (forall h b len,Yn a h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) /\ (forall h r,Yn a h ->Ybl a h r ->Yl a bs 72=Word(Yo r) ->Yau K r) /\ (forall h r,Yn a h ->YaB a h r ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r)).
{ intros a(Ga&Da&Ba&Ma).
assert(HA:forall h,Yn a h ->h=hen)by(intros h H;unfold Yn in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq&Wq&Wideq&Cq).
assert(Rqa:Ybl a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(Ymt en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:Yl a bs 72=Yl en bs 72).
{ unfold Yl;apply Ma;rewrite Yq by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(Yba a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(Yl en bs 72=Word(Yo q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La&Wa&Widea&Ca).
assert(Raa:YaB a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(Ygu en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold YU in A;destruct C;lia. }
assert(r=ai).
{ apply(Yba a hen hen r ai(YaQ a hen r R)(YaQ a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }
cut(Ycf K en(Yj t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(YhTG false en buf(fun a=>Pre a/\Same a)(fun a=>Ycf K en a)_ Me _ _ t ret KB(conj(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _(Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a(_& (_&_&_&Ma))b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
- intros p a b Piece Reach Key Ev(Ta&Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _(Id b));destruct(SameFr(Yj a)a(eq_sym(Id a))Sa0)as(Ga&Da&Ba&Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db&_&Bb&_).
split;[intro gk;rewrite<-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _(Yuj gk 5)p _ a b _(proj1 Ma)Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _(Id b));destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YhTI a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhTH a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Yru b bs).
{ apply(Yezw a b bs Origin);[|exact(Y67 b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YezN a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key(Ta&Sa0)Ev.
pose proof(SameFr(Yj a)a(eq_sym(Id a))Sa0)as Sa.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(YiY input ctxt s0 k out a _ D Root OA),<-(YiY input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yq7 false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa1).
pose proof(Moved a Sa)as(MB&M72&MAI).
pose proof(Yfpq input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
Qed.
End Qc4u.
Module Qc4v.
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
Import Qr5 Qbv Qae Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaT QbE Qas Qbm QaJ QcF QZ QcC Qav8 QeN Qb5 Qag Qlq Qa9.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeCq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qlq QbE.
  Lemma YhTQ {F}(v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:Yd2 v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->forall h r,Yn v h ->Ybl v h r ->Yo r=load_table(memory v)bs 72 ->YaB v h r.
Proof.
intros(_&hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&_)h r H R E.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybv v bs _ old YaL B ltac:(apply List.in_or_app;right;now left))as(pre&q&post&Eq& ((_&Gq) &_)).
assert(Iq:List.In q old)by(rewrite Eq;apply List.in_elt).
assert(O:record_offset YaL=72)by(vm_compute;reflexivity).
rewrite O in Gq.
pose proof(Strong q(List.in_or_app _ _ _(or_introl Iq))(or_introl Iq))as Rq.
assert(r=q).
{ apply(Yba v hp hp r q R(YaQ v hp q Rq)).
rewrite E;change(theWord(Yl v bs 72)=Yo q);rewrite Gq;reflexivity. }
subst r;exact Rq.
Qed.
  Import SourceSemantics.
    End Qc4v.
Module Qc4w.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QasG QaQ QB8 Q0l Qae Qb5 QcC QZ Qat Qau.
Open Scope N_scope.
Lemma YhTR {F}(s t:state 64 F)bs bo buf X hp r ix:Yll s bs bo buf X ->Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix ->Yl t bs 72=Yl s bs 72 ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall a,YD(Yo r)88 a ->memory t a=memory s a) -> (forall a,YD(Yo ix)88 a ->memory t a=memory s a) -> (forall h,Yn t h ->forall b len,X b len ->w2n b+len<=w2n h) ->Yll t bs bo buf X.
Proof.
intros Geometry H Ret Name W R Field Index Hr Hi Bound.
destruct(Geometry hp r ix H Ret Name W R)as(Old&Buf&AR&AI).
pose proof Ret as(_&Slot&_&_&_&Rr&_).
intros top q ni Pt Read N _ Rt.
destruct Read as(_&TSlot&_&_&_&Rq&_).
assert(A:Yo q=Yo r).
{ pose proof(proj2 TSlot)as T;rewrite Field,(proj2 Slot)in T;now injection T. }
assert(B:Yo ni=Yo ix)by(rewrite Index,Name in N;now injection N).
pose proof(YIe s t hp top r q Rr Rq A Hr)as ->.
pose proof(YIe s t hp top ix ni(YaQ s hp ix R)(YaQ t top ni Rt)B Hi)as ->.
split;[|exact(conj Buf(conj AR AI))].
intros b len Part;specialize(Old b len Part);specialize(Bound top Pt b len Part);lia.
Qed.
Import Qab QasX QayT QT QJ.
Lemma YWN {F}(s t:state 64 F)bs bo buf X:Yj t=Yj s ->Yll s bs bo buf X ->Yll t bs bo buf X.
Proof.
intros Frame Facts hp r ix Heap Read Name Width Ready.
apply(Facts hp r ix).
- change(Yn(Yj s)hp);rewrite<-Frame;exact Heap.
- exact(Ye5X t s hp bo bo bs r(eq_sym Frame)Read).
- change(FLOOKUP(globals(Yj s))(Yag true)=Some(ValWord(Yo ix)));rewrite<-Frame;exact Name.
- exact Width.
- exact(ready_frame t s hp ix(eq_sym Frame)Ready).
Qed.
End Qc4w.
Module Qc4x.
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
Import Qau Qae Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaT Qas QZ QeN Qb5.
Import SiteTracker.
Import Qlq Qb86 QvS Q0l QCP Qb8i QlC QbpE Qc4w QB8 QB5.
Theorem YhTS {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X(Extra:word 64->N->Prop):let Reg:=fun u=>Yd2 u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X u dir packet)in Reg s ->Reg t ->Yc3 s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->named_storage_index_covered s X ->(forall b len,Extra b len ->X b len) ->Yll s bs bo buf Extra ->Ycf X s t ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->Yll t bs bo buf Extra.
Proof.
intros Reg Rs Rt Work Order Floor L Before Fit Named Cover Peers Kept Name.
destruct(YVS s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X Rs Work Order Floor L Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Ni&Size& (Ri&_) &H&_&_&_&_&_&Bind&Ready&_&_&_&_&_&Ret&_).
pose proof Work as(_&_&_&Index&Lookup).
pose proof(proj1 Rs)as(h&os&fs&ws&Hh&_&_&_&Tx&_&_&_&_&_&B&T&W&Group&_).
specialize(Lookup h os fs ws Hh B T W Group).
apply(YhTR s t bs bo buf Extra hp r ix Peers H Ret Ni Size Ri);[|exact Name| | |].
- unfold Yl;destruct(Lookup(bs+n2w 72)%w ltac:(left;unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia))as(b&len&O&C);exact(Kept b len _ O C).
- intros a C;apply(Kept(Yo r)88 a);[exact(Index hp r H Ready(or_introl(proj2 Bind))_ _(or_introl(conj eq_refl eq_refl)))|exact C].
- intros a C;apply(Kept(Yo ix)88 a);[exact(Named hp ix H Ni Ri _ _(or_introl(conj eq_refl eq_refl)))|exact C].
- intros ht Pt b len Part.
destruct Rt as(_&h0&pts&recs&zs&old&fresh&idx&P&Dir0&B0&T0&G0&Strong0&Sep0&Name0&Width0&Start0&Ready0&IXapart&Scratch&SI&Floor0&Limit&Regions& (Heat& (origin0&registry0&reg0& ((St&XS&Frozen) &_) &_) &index0&_) &IX).
unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-.
exact(proj1(proj2(proj2(XS b len(Cover b len Part))))).
Qed.
End Qc4x.
Module Qc4y.
Import QWs QeR.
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
Import Qau Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qbi QaT QbE Qas Qbm QaJ QZ QeN Qb5 QaD.
Import QfO SiteTracker.
Import Qb7w Qb86 QvS Qb5w Q0l QSw.
Theorem YhTT {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yc3 s bs tx buf arr msg owns X ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len a,X b len ->YD b len a ->memory t a=memory s a) ->Yc3 t bs tx buf arr msg owns X.
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Rest) ((Key&Mark) &Buf&Prefix&Index&Cover)Dom Byte NameEq Keep.
assert(Frame:forall os fs ws,List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws ->Ydn s hp owns((os++fs)++ws) ->forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros os fs ws Bl Tr Warm Gr a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p&k&A&S);exact(Keep p k a A S). }
pose proof(YeuO s t bs tx msg fence first hp hp owns X Runtime H(N.le_refl _)Dom Byte Cover Frame)as Cf.
destruct(YBr s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Warm&Gr&Recover).
pose proof(Frame os fs ws Bl Tr Warm Gr)as Words.
pose proof Runtime as(h&oo&ff&ww&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
set(spec:=Build_record_table 40 52 56 8);assert(Mem:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec T Mem)as(xs&r&ys&Eq&Slot&W&Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj2 Slot)as Field;change(Yl s tx 40=Word(Yo r))in Field.
assert(F40:Yl t tx 40=Yl s tx 40).
{ unfold Yl;apply Words;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(Mk:Yeym t bs tx X).
{ split;[exact Key|];intros top q Pt Q SlotT;assert(E:Yo q=Yo r)by congruence.
assert(Same:q=r)by(apply(YIe s t hp top r q R Q E);intros a C;exact(Keep _ _ a(Mark hp r H R Field _ _(or_introl(conj eq_refl eq_refl)))C)).
subst q;exact(Mark hp r H R Field). }
refine(conj Mk(conj Buf(conj Prefix(conj _ Cf)))).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs0&row&ys0&Er&Bound&_).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:YaB s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
eapply(Yez0 s t hp bs row ix X);[exact H|exact Rdy|exact Ready|exact(proj2 Bound)|exact Name| |exact NameEq| | |exact Index].
- unfold Yl;apply Words;left;unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _(or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _(or_introl(conj eq_refl eq_refl)))C).
Qed.
End Qc4y.
Module Qc4z.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QU QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QU Qaa QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qaa Qb6u.
Import panLang.
Import QaQ Qas0 Qb6v Q0p QCf.
Lemma YhTU {F}(s:state 64 F)hp R out l(frame:heap_assertion):Y8X s hp R out ->R l 24 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) -> (forall a,cells frame a ->forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->Ye3r s frame.
Proof.
intros(Below&Data&Disj&Formed&Ro&H&Al&Limit)Rl L W Apart.
destruct(Formed l Rl)as(data&used&slots&Sl).
pose proof Sl as((L0&L8&L16) &UsedLe&Slots&_&Before&SepL& (_&DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1&L2&L3);destruct(Below data(slots*40)Rd)as(D1&D2&D3).
pose proof(w2n_lt hp)as Top.
exists l,data,used,40;split;[exact L|split;[exact W|split;[exact L0|split;[exact L8|]]]].
split;[lia|split;[change(72<18446744073709551616);lia|split;[nia|]]].
intros a Cell;pose proof(Apart a Cell l 24 Rl)as Header;pose proof(Apart a Cell data(slots*40)Rd)as Array.
split;[intros ->;rewrite Yq in Header by lia;lia|nia].
Qed.
End Qc4z.
Module Qc50.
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
Import Parameters.
Import QN QT QU QaB Qvb Qbe Qf0 Q1d QaQ QZ7.
Import alignment.
Import Qat Qm5 Qa9.
Import Qks.
Import QN QT QU QQ Qab Qax QaB QgM Qjy QJ QaQ Qvg QZU QFU Qvb QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qks QFU Qjy QaB Qvb QZU Qvg.
Import QaxO.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqU Qc4z Qm5 QaQ.
Theorem YhTV {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx ret a:let tab:=Yo r in Yd6 X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) -> (forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->~YE8 r a ->evaluate(YeIK,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I Avoid Apart Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yd6 X s0 en heap rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _<-.
assert(Fu:Yj u1=Yj s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _<-;reflexivity).
destruct(negb _);[exact(YeIM _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _<-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeIL _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(YaG YeIJ _ _ _ _ eq_refl Tail)as(u2&Cl&Rest).
destruct(call_none _ _ _ _ Cl)as(b2&ls2&rt2&v2&z2&Entry&Body& ->).
pose proof Entry as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:YmE en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(YXk en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YJ0 en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in*end.
assert(Ie2:Yd6 X s0 en2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
pose proof(YeLg X s0 en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
assert(Kept:memory z2 a=memory s a).
{ pose proof(YhTU en2 heap R out x(Yjx a(memory s a))(proj2 Ie2)Rx eq_refl eq_refl(fun p Eq=>ltac:(change(p=a)in Eq;subst p;exact Avoid)))as(l0&data&n&width&Ll&Ww&L0&L8&Pos&Small&Fit&Ex).
destruct(Ex a eq_refl)as(Hd&Ar).
pose proof(Ye0E en2 z2 l0 data n width v2(proj1 M1)Ll Ww L0 L8 Pos Small Fit Body a Hd Ar)as E.
exact(eq_trans E(f_equal(fun z=>memory z a)F1)). }
destruct(evaluate_invariants _ _ _ _ Body)as(_&_&_&_&_&_&C2&_).
set(w2:=set_locals(locals s1)z2)in*.
assert(Iw:Yd6 X s0 w2 heap rows R out)by(apply(Yl0 X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=Yi)by(change(code z2=Yi);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
assert(W2Kept:memory w2 a=memory s a)by exact Kept. clearbody w2.
destruct(YaG YeII _ _ _ _ eq_refl Rest)as(u3&Dr&Rt).
rewrite(return_state _ _ _ _ Rt);change(memory u3 a=memory s a).
unfold YeII in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3&ls3&rt3&v3&z3&Entry3&Body3& ->).
pose proof Entry3 as(vs3&Args3&Look3&_).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as<-.
destruct del_decl as(ps&Dd& ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in*end.
assert(Ie3:Yd6 X s0 en3 heap rows R out)by(apply(Yl0 X s0 w2);[reflexivity|exact Iw]).
pose proof Ie3 as(((Gr&_) &_) &_);destruct(Gr rec0 r H0)as(_&_& (_&Ready&_) &_).
exact(eq_trans(Ywu en3 z3 r heap v3(proj1 Ready)Cw eq_refl Body3 a Apart)W2Kept).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as<-;exact W2Kept.
Qed.
End Qc50.
Module Qc51.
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
Import Parameters.
Import QN QT QU Qa1 Qbe Qf0 QaQ QZ7.
Import alignment.
Import Qat Qm5 Qa9.
Import QN QT QU QQ Qab Qa1 Qax QgM Qjy QJ QaQ Qvg QZU QFU QZ7 QVI.
Import SourceSemantics.
Import extra.
Import QFU Qjy QZU Qvg.
Import QaxO.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP QR8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqU Qc50 Qm5.
Theorem YhTW {F} X(s0 s z:state 64 F)rows heap R out acc addr key idx ret a:Yd6 X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->YmE s acc(fun rec=>exists r,rows rec r) ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) -> (forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->(forall rec r,rows rec r ->~YE8 r a) ->evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros Inv M Acc Outer A K I Avoid Apart Run.
rewrite remove_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")addr)by reflexivity.
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _<-.
assert(Fu:Yj u1=Yj s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _<-;reflexivity).
destruct(negb _);[exact(YeIM _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _<-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeIL _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv&last&Read&Rest& ->).
change(memory last a=memory s a).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(YJ0 en z1 acc addr rec _ Cen Te Ke Outer Get)as(r&Hr).
pose proof I1 as(((Rows&_) &_) &_);destruct(Rows rec r Hr)as(Gr&Mr&_).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as<-.
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1)in*.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
exact(eq_trans(YhTV X s0 s2 _ rows rec r heap R out key idx ret a I2 Hr M1 T2 K2 I2' Avoid(Apart rec r Hr)Rest)(f_equal(fun st=>memory st a)F1)).
Qed.
End Qc51.
Module Qc52.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QE0 QAW QeB QCf QdO QtM QqU QsF Qc51 QQ QT QU Qat Qau Qld QJ.
Open Scope N_scope.
Theorem YhTX {F} X(origin s t:state 64 F)hp rows R out dir parts records zones key slot idx ret:Yd6 X origin s hp rows R out ->YgV s hp dir rows R X ->YlM rows R records zones ->YcW s hp dir parts records zones ->mapped s ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),t) ->YcW t hp dir parts records zones/\Yd6 X origin t hp rows R out/\YgV t hp dir rows R X.
Proof.
intros Group Accounts Apart Dir M A K I Name Run.
destruct(YeMB X origin s t hp rows R out dir key slot idx ret Group Accounts M A K I Run)as(Final&Out).
split;[|exact(conj Final Out)].
pose proof(proj2 Final)as(_&_&_&_&_&H&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
apply(YqC s t hp hp dir parts parts records zones Dir M D Be H(N.le_refl _) (or_introl eq_refl)Name).
intros b n Piece a W.
destruct Accounts as(Acc&_&Owner).
assert(Away:forall c k,(R c k \/exists p q,rows p q/\YV q c k) ->YU b n c k).
{ intros c k Src;destruct Piece as[Tab|[(Known& ->)|(ad&kind&Known&Off& ->)]].
- apply(YLT s hp dir(YtK rows R X)(YAc rows)parts b n c k Owner Tab).
destruct Src as[L|(p&q&O&Sg)];[left;exact L|right;right;exists p,q;auto].
- exact(proj1(Apart c k Src)b Known).
- destruct(YeA0 s hp parts records zones ad kind b(proj2(proj2(proj2(proj2(proj2 Dir)))))Known Off)as(v&len&Z&Start&End).
destruct(proj2(Apart c k Src)v len(ex_intro _ ad(ex_intro _ kind(conj Known Z))));unfold YU;lia. }
refine(YhTW X origin s t rows hp R out dir key slot idx ret a Group M Acc(YeM2 s hp dir rows R X Owner)A K I _ _ Run).
- intros c k S;pose proof(Away c k(or_introl S));unfold YU,YD in*;lia.
- intros p q Member(c&k&Seg&Cell);pose proof(Away c k(or_intror(ex_intro _ p(ex_intro _ q(conj Member Seg)))));unfold YU,YD in*;lia.
Qed.
End Qc52.
Module Qc53.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Ql1 Qb6v.
Local Abbreviation YZj:= (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:forallb(fun k=>forallb(Qag.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YZj) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qa9.
End Qc53.
Module Qc54.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Ql1 Qb6v.
Local Abbreviation YZj:= (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:forallb(fun k=>forallb(Qag.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YZj) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QEZ Qc53 QAW QeN.
End Qc54.
Module Qc55.
Import QeN.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat Qau QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ Qau.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal QzC Qb6u.
Import panLang.
Import QaQ Qb6v QvS QEZ Qc54.
Lemma YhTY {F}(s:state 64 F)bs tx buf arr msg owns X lo a:Yc3 s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->Yew owns lo bs arr buf a ->exists b n,X b n/\YD b n a.
Proof.
intros(_&_&Prefix&_)Order(Low&Start&End&_).
exists(n2w 88),(w2n arr+128-88);split;[exact Prefix|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qc55.
Module Qc56.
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
Import Qat QaQ QT QJ Qab QeX QdO QavI Qef.
Open Scope N_scope.
Import QaT Qas QeX QiL Qat QbV Qa9 QFn QlC.
Lemma YhTZ {F}(s t:state 64 F)hp top parts records zones more rs zs ix(X:word 64->N->Prop):Yry s hp parts records zones ix ->(forall b n,YV ix b n ->X b n) ->YpJ hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->Yry t top more rs zs ix.
Proof.
intros(R&Prot)Cov Growth Hi Dom Byte Keep;split.
- destruct R as(Base&Width&Wide&Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes ix)_ Live Hi Width eq_refl Dom Byte).
intros b n a P C;exact(Keep b n a(Cov b n P)C).
- intros b n P;exact(Y1i hp parts records zones more rs zs b n(Prot b n P)(proj2(Ydw s hp ix b n R P))Growth).
Qed.
End Qc56.
Module Qc57.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qkv Qat Qau QfS Qae QaD QaT Qa9 QU QQ QT QJ QZ QaQ Qb5 QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU QiN QQ Qac Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import QbE Qa9 Qa6 Qayi Qy0 Qag QMF QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import Qb3 QaD QMF ProtectedGlobal Qac Qb6s QzC Qht Qb6u.
Import panLang.
Import QaQ Ql1 Qb6v QKz Qb6w Qb71 Qb70 QVI QayQ Qek QcH Qb6s QG.
Local Abbreviation Yyc:= (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure:= (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QVI.loc "ad";Const(n2w 0)]))YU6).
Local Definition add_names:=Eval vm_compute in grow_preparation 18[strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:forallb(fun k=>forallb(Qag.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member Yyc) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb77 Qb6w Qb7E QAW Qlq Qb7F Qb7S Qc56 QB5 QCP.
Local Example storage_add_keeps_true_index:forallb(Qag.entry_ok(Yag true)add_member)(functions guestAst)=true/\keeps_key(Yag true)add_member Yyc=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhTa {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X u dir packet)in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yyc s ->Tables s ->named_storage_index_covered s X ->YbA s msg ->Yj7 s bs tx msg owns X -> (forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YD b n a) ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->Ycg 20 X key ->Ycg 32 X slot -> (exists outer,Yl s tx 32=Word outer/\YiB s outer key) ->evaluate(Yyc,s)=(Some(panSem.Return ret),t) -> (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables M Base At EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape(Fit&Q) (_&Qs)KeyOwned Run.
pose proof(YdV s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&src&R&Before&AI&_) &_) &_).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeMK X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)as(top&rows' &R' &Grow&_&_&After&_).
assert(Words:forall b n a,X b n ->YD b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof add_keys as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Yyc,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_add_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split;[split|split].
- refine(Yexg s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI)Dir B T Group Sep.
destruct KeyOwned as(outer&SlotField&Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybv s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs&peer&ys&Eq& (_&Field) &Width&Stride).
change(Yl s tx 32=Word(Yo peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _(or_intror Member))))as Ready.
destruct(YeGh s hp peer key Ready Indexed)as(_&Read).
change(Yaw peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,YcI key 20 a ->exists b n,parts b n/\YD b n a).
{ intros a A;destruct(Read a A)as(b&k&Seg&Cell);destruct(Sep peer(in_or_app _ _ _(or_intror Member))b k Seg)as((p&len&Known&Low&High) &_).
exists p,len;split;[exact Known|unfold YD in*;lia]. }
destruct(Yey0 X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs Sites Run)as(h&more&rs&zs&reg' &owners' &Le&Step&End&Sep' &Live&Owner).
pose proof(proj1 End)as Ph;unfold Yn in Ph,P;rewrite P in Ph;injection Ph as<-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhTZ s t hp top parts records zones more rs zs st X CI(Coverage hp st H Named(proj1 CI))Step(proj1 Span)D Byte Words)]]]]].
- exact(YexM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YexL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
End Qc57.
Module Qc58.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat Qau QfS Qae QaD QaT Qa9 QY QQ QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN QQ Qac Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QMF QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import Qb3 QaD QMF ProtectedGlobal Qac Qb6s QzC Qht Qb6u.
Import panLang.
Import QaQ Ql1 Qb6v QsF Qb6s QG QiL.
Local Abbreviation YZj:= (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:forallb(fun k=>forallb(Qag.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YZj) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QEZ Qlq Qb7F Qc52 Qc53 QsF QAW QeN QiL Qc56 QB5 QCP.
Local Example storage_remove_keeps_true_index:forallb(Qag.entry_ok(Yag true)removal_member)(functions guestAst)=true/\keeps_key(Yag true)removal_member YZj=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhTb {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X(wanted:word 64->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X u dir packet)in mapped initial ->reached QG.entry_call initial Ybf scan ->reached Ybf scan YZj s ->Tables s ->named_storage_index_covered s X ->YbA s msg ->Yj7 s bs tx msg owns X -> (forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b n,YV ix b n ->X b n) -> (forall a,wanted a ->exists b n,X b n/\YD b n a) ->evaluate(YZj,s)=(Some(panSem.Return ret),t) -> (Tables t/\YbA t msg) /\Ymf s t tx wanted.
Proof.
intros owns Tables M Root At EntryTables Coverage Stable Cover Ic Wc Run.
destruct(YeNW initial scan s(proj1 M)Root At)as(caller&key&slot&idx&_&_&_&Ad&Sl&Id&_).
pose proof(YdV s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_&hp&parts0&records0&zones0&old0&fresh0&index0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&src&R&Before&AI&_) &_) &_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
destruct(YeMB X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After&_).
assert(Words:forall b n a,X b n ->YD b n a ->memory t a=memory s a)by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_&_&_&_&_&H&_);pose proof(proj2 After)as(_&_&_&_&_&P&Al&Lim).
assert(Span:w2n hp<=w2n hp<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof removal_keys as All;apply List.forallb_forall with(x:=k)in All;[|cbn[List.In]in In|- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(YZj,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_remove_keeps_true_index as(Checked&AtTrue).
assert(TrueName:=Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split;[split|split].
- refine(Yexg s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh((other&registry&regions&Before2&AI2&Sites) &st&Named&Width60&CI)Dir B T Group Sep.
destruct(YhTX X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id(Names(strlit "bal_accounts")ltac:(cbn;tauto))Run)as(End&Live&Owner).
exists parts,records,zones;split;[apply Y7t|split;[exact End|split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(YhTZ s t hp hp parts records zones parts records zones st X CI(Coverage hp st H Named(proj1 CI)) (Y7t _ _ _ _) (N.le_refl _)D Byte Words)]]]]].
- exact(YexM s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names(Yag false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YexL s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b&n' &O&W);exact(Words b n' a O W).
Qed.
End Qc58.
Module Qc59.
Import Qbog QeN.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qkv Qat Qau QfS QaD QaT Qa9 QU QY QQ QT QJ QZ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU QiN QQ Qac Qab QJ Qau.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QlC QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import Qb3 QaD ProtectedGlobal Qac QzC Qht Qb6u.
Import panLang.
Import QaQ Qb6v QKz Qek QG QvS Qc4y QEZ Qc54 Qlq Qc55 Qya Qc57 Qc58.
Theorem YhTc {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yh guestFn_add_storage_write)s ->Tables s ->YbA s msg ->Yc3 s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->Ycg 20 X key ->Ycg 32 X slot -> (exists outer,Yl s tx 32=Word outer/\YiB s outer key) ->evaluate((Yh guestFn_add_storage_write),s)=(Some(panSem.Return ret),t) -> (Tables t/\YbA t msg) /\Yc3 t bs tx buf arr msg owns X/\(Ymf s t tx(Yew owns lo bs arr buf) /\YPh s t tx/\Ycf X s t).
Proof.
intros owns Tables M Base At Ts Sep Work Order Ad Sl Id Value Shape Q S Key Run.
pose proof Work as(_&_&_&Index&Cover).
set(all_words:=fun a=>exists b n,X b n/\YD b n a).
destruct(YhTa initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X all_words M Base At(proj1 Ts) (proj1(proj2 Ts))Sep Cover(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W)Ad Sl Id Value Shape Q S Key Run)as(End&Desc&Words).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof ProofBatch0079.QEZ.add_keys as All.
apply List.forallb_forall with(x:=Yag false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey).
pose proof(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct End as(Post&Stable).
destruct Qc57.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run)as TrueName.
assert(Keep:Ycf X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(Yf0F s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep)Stable)|split].
- eapply(YhTT s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(Yh08 s t bs tx msg fence first owns X(proj1(proj1 Ts))Cover Keep)Keep)].
split;[exact Desc|];intros a W;apply Words;exact(YhTY s bs tx buf arr msg owns X lo a Work Order W).
Qed.
Theorem YhTd {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in mapped initial ->reached QG.entry_call initial Ybf scan ->reached Ybf scan(Yh guestFn_remove_storage_write)s ->Tables s ->YbA s msg ->Yc3 s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->evaluate((Yh guestFn_remove_storage_write),s)=(Some(panSem.Return ret),t) -> (Tables t/\YbA t msg) /\Yc3 t bs tx buf arr msg owns X/\(Ymf s t tx(Yew owns lo bs arr buf) /\YPh s t tx/\Ycf X s t).
Proof.
intros owns Tables M Root At Ts Sep Work Order Run.
pose proof Work as(_&_&_&Index&Cover).
set(all_words:=fun a=>exists b n,X b n/\YD b n a).
destruct(YhTb initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X all_words M Root At(proj1 Ts) (proj1(proj2 Ts))Sep Cover(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W)Run)as(End&Desc&Words).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Ms.
pose proof Qc54.removal_keys as All.
apply List.forallb_forall with(x:=Yag false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey).
pose proof(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct End as(Post&Stable).
destruct Qc58.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run)as TrueName.
assert(Keep:Ycf X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(Yf0F s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep)Stable)|split].
- eapply(YhTT s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(Yh08 s t bs tx msg fence first owns X(proj1(proj1 Ts))Cover Keep)Keep)].
split;[exact Desc|];intros a W;apply Words;exact(YhTY s bs tx buf arr msg owns X lo a Work Order W).
Qed.
End Qc59.
Module Qc5A.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QT QJ QZ QaQ QaR QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ.
Open Scope N_scope.
Import QbE Qa9 QaR Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Qb6v QKz Qek QvS QEZ Qc54 QWs.
Lemma YhTe {F}(s:state 64 F)bs tx buf arr msg fence first owns X addr outer:Y7 s bs tx msg fence first owns ->Yc3 s bs tx buf arr msg owns X ->Yl s tx 32=Word outer ->YiB s outer addr ->Ycg 20 X addr.
Proof.
intros Runtime(_&_&_&_&Cover)Slot Key.
pose proof Runtime as(hp&os0&fs0&ws0&H&_).
destruct(YBr s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&B&T&W&Group&_).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybv s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs&r&ys&Eq& (_&Field) &Width&_).
change(Yl s tx 32=Word(Yo r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(YeGh s hp r addr(proj1(proj1 Group r Member))Key)as(Fit&Words).
change(Yaw r=20)in Width;rewrite Width in Fit,Words;split;[exact Fit|].
intros a Q;apply(Cover hp os fs ws H B T W Group a);right;right;right.
destruct(Words a Q)as(b&len&Seg&Cell);exists r,b,len;auto.
Qed.
End Qc5A.
Module Qc5B.
Import Qgc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeN Qki QsX Qef Qab Qfc Qaf QN QT QJ QY.
Import QayN Qayd QRC.
Example checked_storage_scan_scopes:checked_frame_control YeN8(Ysy YeMD)Ybf=true/\ checked_frame_control(fun _=>false)YeME YgN=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhTf {F}(initial s:state 64 F)P:code initial=Yi ->reached QG.entry_call initial Ybf s -> (forall inner,reached Ybf s YgN inner ->P(Yj inner) ->YHg YgN inner P YgN) ->YHg Ybf s P Ybf.
Proof.
intros Code Root Inner;pose proof(YN _ _ Code _ _ Root)as C.
assert(Read:Yyp Ybf s P(Ysy YeMD)).
{ intros f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold Ysy in IsCall;apply existsb_exists in IsCall as(name&Listed&Name).
apply bool_decide_spec in Name;subst name.
change(List.In f[strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:Yj off=Yj on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item). exact(YFJ(Yh guestFn_htab_item)eq_refl on off _(YN _ _ C _ _ At)Exec).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq). exact(YFJ(Yh guestFn_u256_eq)eq_refl on off _(YN _ _ C _ _ At)Exec). }
refine(YNH Ybf s P C YeN8(Ysy YeMD)Read _ Ybf(proj1 checked_storage_scan_scopes)).
intros p Mark inner t r At Run Normal Pin.
pose proof(YeNG initial inner p Code(reached_trans _ _ _ _ _ _ Root At)Mark)as Eq;subst p.
exact(Inner inner At Pin inner t r(reached_root _ _)Run Normal Pin).
Qed.
End Qc5B.
Module Qc5C.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qayb QeN Qdk Qd7 QaW QcT Qav Qaq Qab QbX QU QG QN QT Qaf QJ QY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Qayc Qayb Qask QaX Qgc.
Import Qayi Qayd QJQ QTW.
Local Opaque evaluate Yi guestAst.
Local Example inner_storage_index_caller_checks:excludes_site(Yiw YeN0 Ymx)(fun _=>true)YgN=true/\YeN0 YgN=false/\forallb(YaD YeMu YRm)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhTg {F}(initial s en:state 64 F)addr:code initial=Yi ->reached QG.entry_call initial YgN s ->reached YgN s index_body en ->Ya en(strlit "addr")addr ->eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct storage_index_caller_checked as((Decl&Parents) &_&_&Mark&Only&Fn).
destruct inner_storage_index_caller_checks as(Allowed&Off&Closed).
pose proof(YN _ _ Code _ _ Root)as C.
destruct(Ygm _ _ _ Decl Parents YgN s en index_body C Allowed Off At Mark)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc7 _ _ _ _ _ Code(reached_trans _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YUT(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\ [RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_<-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(YblA YeMu YRm(strlit "s2")YgN s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite<-Same.
Qed.
Local Example inner_add_entry_caller_checks:excludes_site(Yiw Ye5w Ymx)(fun _=>true)YgN=true/\Ye5w YgN=false/\forallb(YaD add_mark YRm)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhTh {F}(initial s en:state 64 F)addr:code initial=Yi ->reached QG.entry_call initial YgN s ->reached YgN s Yyc en ->Ya en(strlit "addr")addr ->eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct add_site_checked as((Decl&Parents) &_&_&Mark&Only&Fn).
destruct inner_add_entry_caller_checks as(Allowed&Off&Closed).
pose proof(YN _ _ Code _ _ Root)as C.
destruct(Ygm _ _ _ Decl Parents YgN s en Yyc C Allowed Off At Mark)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(Yc7 _ _ _ _ _ Code(reached_trans _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YUT(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\ [RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_<-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(YblA add_mark YRm(strlit "s2")YgN s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite<-Same.
Qed.
End Qc5C.
Module Qc5D.
Import Base.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgc Qki QayN Qfc Qab Qaf QN QT QJ.
Local Lemma YhTi {F} root(start:state 64 F)P key sh exp body:YHg root start P body ->YHg root start P(Dec key sh exp body).
Proof.
intros Body s t r At Run Good Inv;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s exp)as[v|]eqn:V;[|injection Run as<- <-;exact Inv].
destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H|injection Run as<- <-;exact Inv].
destruct(evaluate(body,_))as[o u]eqn:E;injection Run as<- <-.
exact(Body _ _ _(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V H))E Good Inv).
Qed.
Theorem YhTj {F}(inner:state 64 F)P:code inner=Yi -> (forall x,reached YgN inner Yg6 x ->P(Yj x) ->Yyp Yg6 x P(Ysy YeMC)) ->YHg YgN inner P YgN.
Proof.
intros Code Writes;rewrite storage_scan_shape at 2.
apply YhTi,YhTi,Ybl8.
intros x t r At Run Good Inv;pose proof(YN _ _ Code _ _ At)as C.
refine(YNH Yg6 x P C(fun _=>false)YeME(YeMF Yg6 x P C(Writes x At Inv))_ Yg6 _ x t r(reached_root _ _)Run Good Inv).
- intros p Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
End Qc5D.
Module Qc5E.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qayb Qayd Qayi QaDy Qav QcT Qgc QeN Qdk QaX QTW Qbs QJ QN QT Qaf QG Qab QU QKz Qa9 Qat QaJ QalV Qask Qayg.
Open Scope N_scope.
Import QbqI.
Local Example storage_iteration_checks:excludes_site(Yiw Ye5w Ymx)(fun _=>true)Yg6=true/\ Ye5w Yg6=false/\scope_route YeNR add_mark Yg6/\ scope_route YeMv YeMu Yg6/\ excludes_site YeNF YRm YeMo=true/\ YRm(strlit "htab_item")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YhTk {F}(x y:state 64 F):code x=Yi ->reached Yg6 x Yg6 y ->y=x.
Proof.
intros C At;destruct(Ya3 _ _ _ _ At)as[(_& <-)|(p&u&Edge&Tail)];[reflexivity|].
destruct storage_iteration_checks as(_&_&_&_&Seq&Fn).
pose proof(proj1 storage_inner_bindings_checked)as Closed.
assert(E:excludes_site YeNF YRm p=true).
{ rewrite YeMw in Edge;inversion Edge;subst.
- eapply YeI;[exact Closed|exact C|eassumption|exact Fn].
- exact Seq. }
pose proof(YaR _ _ Closed p u Yg6 y(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))E Tail)as Bad;discriminate Bad.
Qed.
Theorem YhTl {F}(initial x en:state 64 F)slot:code initial=Yi ->reached QG.entry_call initial Yg6 x ->reached Yg6 x Yyc en ->Ya en(strlit "slot")slot ->exists ptr j ls finish v,Ya x(strlit "inner")ptr/\ Ya(set_locals ls(dec_clock x))(strlit "t")ptr/\ Ya(set_locals ls(dec_clock x))(strlit "ordinal")j/\ evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock x))= (Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord slot;v])),finish).
Proof.
intros Code Root At Arg.
destruct storage_iteration_checks as(Allowed&Off&Route&IndexRoute&_).
destruct(YeNP Yg6 initial x en Allowed Off Code Root At)as(c&addr&sl&idx&nv&C&Key&Ref&Ad&Sl&_).
unfold Ya in Arg,Sl;rewrite Arg in Sl;injection Sl as<-.
destruct(YeNT Yg6 initial x c Route Code Root C)as(site&I&S2&E).
assert(K:eval site(RField 1(Var Local(strlit "e")))=Some(ValWord slot))by(cbn[eval]in Ref|-*;rewrite<-E;exact Ref).
destruct(YeMz Yg6 initial x site IndexRoute Code Root I)as(y&item_en&finish&k&v&AtItem& (ls&rt&Call& ->) &Item&KeyRead&_).
rewrite K in KeyRead;injection KeyRead as<-.
pose proof(YN _ _ Code _ _ Root)as Cx.
pose proof(YhTk x y Cx AtItem)as ->.
destruct(YeNM x(strlit "inner")(strlit "j")ls rt Cx Call)as(ptr&j&ArgPtr&T&Ord).
exists ptr,j,ls,finish,v;exact(conj ArgPtr(conj T(conj Ord Item))).
Qed.
Theorem YhTm {F}(initial x en:state 64 F)hp row slot:code initial=Yi ->reached QG.entry_call initial Yg6 x ->reached Yg6 x Yyc en ->Ya en(strlit "slot")slot ->Ya x(strlit "inner")(Yo row) ->Ybl x hp row ->YiB x(Yo row)slot.
Proof.
intros Code Root At Arg Inner Ready.
destruct(YhTl initial x en slot Code Root At Arg)as(ptr&j&ls&finish&v&ArgPtr&T&Ord&Item).
unfold Ya in Inner,ArgPtr;rewrite Inner in ArgPtr;injection ArgPtr as<-.
assert(View:Ybl(set_locals ls(dec_clock x))hp row)by exact(Ydgd x(set_locals ls(dec_clock x))hp row Ready eq_refl eq_refl eq_refl).
destruct(reusable_item_returns_indexed_address _ _ hp row j(ValWord slot)v View T Ord Item)as(actual&Eq&Indexed).
injection Eq as<-;exact Indexed.
Qed.
End Qc5E.
Module Qc5F.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qek QaJ Qc5E Qtz Qayd QuN QJQ QTW QaR QKz Qat Qau Qgc QeN QG QJ Qaf QN QT Qayi QY Qab QU.
Open Scope N_scope.
Theorem YhTn {F}(initial scan inner x en:state 64 F)bs tx msg fence first owns hp outer sources X slot:code initial=Yi ->reached QG.entry_call initial Ybf scan ->reached Ybf scan YgN inner ->reached YgN inner Yg6 x ->reached Yg6 x Yyc en ->Ya en(strlit "slot")slot ->Y7 scan bs tx msg fence first owns ->Yhu scan tx hp outer sources ->YjN scan inner tx -> (forall row,List.In row sources ->Yaw row=32 ->Ya x(strlit "inner")(Yo row) ->Ybl x hp row) -> (forall row,List.In row sources ->Yaw row=32 ->forall b len a,YV row b len ->YD b len a ->exists pp k,X pp k/\ YD pp k a) ->Ycg 32 X slot.
Proof.
intros Code Root Inner Item At Arg Runtime Dir Snapshot Ready Coverage.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as Enter.
pose proof(reached_trans _ _ _ _ _ _ Enter Item)as EnterItem.
destruct(YhTl initial x en slot Code EnterItem At Arg)as(ptr&j&ls&ret&v&Local&_).
destruct storage_inner_bindings_checked as(Closed&_&_&_&Fixed&_&_&Mark&_).
pose proof(YblA YeNF YRm(strlit "inner")YgN inner Closed(YN _ _ Code _ _ Enter)Fixed Yg6 x Item Mark)as Eq.
assert(AtInner:Ya inner(strlit "inner")ptr)by(unfold Ya;rewrite<-Eq;exact Local).
destruct(Yh3O initial scan inner bs tx msg fence first owns hp outer sources ptr Code Root Inner Runtime Dir Snapshot AtInner)as(row&In&Place&Width).
rewrite<-Place in Local.
pose proof(Ready row In Width Local)as Live.
pose proof(YhTm initial x en hp row slot Code EnterItem At Arg Local Live)as Indexed.
destruct(YeGh x hp row slot Live Indexed)as(Fit&Words).
rewrite Width in Fit,Words;split;[exact Fit|intros a W;destruct(Words a W)as(b&len&R&CW);exact(Coverage row In Width b len a R CW)].
Qed.
End Qc5F.
Module Qc5G.
Import Qya Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaD QaT Qa9 QU QY QQ QN QT Qaf QJ QZ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU QiN QQ Qab QJ QN.
Open Scope N_scope.
Import Qa9 Qa6 Qayi Qy0 Qag QlC QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import Qb3 QaD ProtectedGlobal Qb6r QzC Qht Qb6u.
Import panLang.
Import QaQ Qb6v QKz Qek QG QEZ Qc54 QayO QayN Qki Qfc Qb6r QzC Qht QeN Qas Qc55 QvS Qc5A QuN Qc5B QbqJ Qc5C Qboq Qgc Qc5D Qc57 Qc58.
Theorem YhTo {F}(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in(forall X u v,Yj v=Yj u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycf X u v ->Tables X u ->Tables X v ->Yc3 u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yew owns lo bs arr buf a) -> (forall inner x s X key slot,reached Ybf scan YgN inner ->Inv inner ->reached YgN inner Yg6 x ->Inv x ->reached Yg6 x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Yc3 s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ycg 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(YYZ u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yvh u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YmU u v msg E Sep).
- exact(conj(YtY baseline u v tx wanted Obs(YDd u v tx wanted E))(YER scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yj(Yj u)=Yj u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached Ybf scan YgN inner ->Inv(Yj inner) ->YHg YgN inner Inv YgN).
{ intros inner Inner StartInner.
destruct(Frames(Yj inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh3M initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YhTj inner Inv(YN _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yj s)s(eq_sym(Id s))Pin)as Live.
unfold Ysy,YeMC in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh3L scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qayc.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhTg initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct QayO.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeNQ initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhTh initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhTe s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yl s tx 32=Word outer/\YiB s outer key)by(exists outer;auto).
destruct(YhTc initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct Qc57.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhTd initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct Qc58.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yj last)last(eq_sym(Id last))).
exact(YhTf initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.
End Qc5G.
Module Qc5H.
Import Qt5 Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Qb6v QEZ Qc54 QeN Qas Qc55 Qc5A Qc5G QbpG.
End Qc5H.
Module Qc5I.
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
Import Qasg Qae Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaT Qe2 Qas QeN Qb5.
Import SiteTracker.
Import QVC Qb86 Qb8V.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=forall hp st,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo st)) ->YaB s hp st ->forall b len,YV st b len ->X b len.
Import QCP.
  Import QbaI Qc4q Qc4r.
Import Qc4b Qc4c QVC QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k Qas QeN QfA SiteTracker QJ.
Import alignment.
Import Qc4X Qboj QTG QauY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z Qb7r Qat Qae Qb7s Qc4k QCP Qc4o Qc4p Qc4q.
End Qc5I.
Module Qc5J.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv Qmu Q78 QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD QLc Qb3 QJq QlO QqA QeX Qe2 QKz Q0I Qb4T.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcH Q8w QfO Qb4U Qb43 Qk3.
Import Q5u Qbpq QuJ Qaz.
  Theorem YhTp(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->YenK s spec dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ye3 s bs arr ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yo row=dst/\YaB t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\Ye3 t bs arr.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value R0 Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply YeZP;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YenL s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaB s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcI key(Yaw item)x ->exists b len,Yop extended peers b len/\YD b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yaw item<=dimword 64)by congruence.
destruct(Yepi s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t top r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&Wd&Wide&Live).
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;refine(Keep b len a(or_intror(ex_intro _ r(conj _ Seg)))C).
unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact I. }
pose proof(rows_transfer_same_old s t hp top bs arr old Block BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split.
{ exists top,new;split;[exact P|split;[change(Yo item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact(conj Protected RowsT)].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YYc t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcP parts records zones packet(w2n stop-w2n packet) ->YcP more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet&Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Yepj s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YD in*;lia].
Qed.
End Qc5J.
Module Qc5K.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qat QbV Qbi Qa0 QeX Qau QfS Qae QaT Qa9 QQ QT QJ QZ QaQ Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QQ Qab QJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QaR QqA QlO QCf QfO Qw6 QWs Qpl.
Import Qbpq QuJ Qaz.
  Theorem YhTq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (p=buf/\len=64 \/p=YE bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->Ye3 s bs arr ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\Ye3 t bs arr.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX)Choice Before After Own G Dom Byte Write R0.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YD b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YD b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcP parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcW t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(YqC s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YDN s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydw s hp index b k Ready S);lia. }
assert(HeatT:YC0 t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeZQ s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t hp r).
{ intros r I;apply(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
exact(RowWords r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))). }
pose proof(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YlZ;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End Qc5K.
Module Qc5L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO Q5t QQ Qab Qac QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qa0 QZ Qa9 QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qauj Qazf Qio QbO Qc2 QcH Qas QeO.
Import alignment.
Import Qb7k Qc5J Qc5K QFm QuJ Qaz.
  Theorem YhTr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,regular b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ye3 s bs arr ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\Ye3 t bs arr.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V R0 Run.
assert(Q2:forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x).
{ intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
destruct(YhTp true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin(or_introl Supported)Slot Fit Q2 D K V R0 Run)as(_&Tt&_&Rt).
exact(conj Tt Rt).
Qed.
Theorem YhTs {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ye3 s bs arr ->evaluate(body,s)=(Some(panSem.Return rv),t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\Ye3 t bs arr.
Proof.
intros base owns key M Sk(Before&After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(YeZX u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B);intros a _;now rewrite Mem. }
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- split;[exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
exact(Yewp s t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Same))R0).
- destruct(YhTq s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write R0)as(Iu&Ru).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj u mid 40 "k" tx(Yo q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrY u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Bound:Yl en tx(record_offset spec)=Word(Yo q)).
{ change(Yl(Yj en)tx 40=Word(Yo q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,YcI key(record_key_size spec)a ->exists b len,YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
destruct(YhTr en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yo q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val(YqR u en bs _ Entry Ru)Ev)as(Done&Rfin).
pose proof(YrY fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
exact(Yewp mid t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Final))(YqR fin mid bs _ Exit Rfin)).
Qed.
End Qc5L.
Module Qc5M.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import Qat QaJ Qae Qa9 Qau QhA QT QU QJ Qs2 QQ QaT Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QU QhI QbY Qab QfS Qas Qat QaJ Qau Qad.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qs2 QaJ.
  Theorem YhTt {F}(s t:state 64 F)hp r key value ret(x:word 64):Ybl s hp r ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->88<=w2n x ->w2n x+24<=w2n(Yo r) ->memory t x=memory s x.
Proof.
intros Ready H Hi M T K V Run Lo Below.
pose proof Ready as Ready0.
destruct Ready0 as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&_).
destruct Lay as((Rn&Ro&_) &Rk&_).
apply(Ylk s t hp r key value ret Ready H Hi M T K V Run x 24 x Lo(N.le_refl _)).
- unfold Yde in*;lia.
- unfold YoY,YU;lia.
- unfold YD;lia.
Qed.
End Qc5M.
Module Qc5N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb3k QfO Q5t Q7I QQ Qab Qac QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ Qdt QhA Qat Qa0 Qae QZ Qa9 Qaa QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qauj QeO Qazf Qio.
Lemma scan_words_same_memory {F}(s t:state 64 F)tx:memory t=memory s ->YnD s t tx.
Proof. unfold YnD,Yl;intros E;rewrite E;auto. Qed.
Lemma scan_words_trans {F}(s u t:state 64 F)tx:YnD s u tx ->YnD u t tx ->YnD s t tx.
Proof.
intros(A&Fields)(B&Next);split;[exact(eq_trans B A)|intros aw H off I;exact(eq_trans(Next aw(eq_trans A H)off I)(Fields aw H off I))].
Qed.
Import Qc5M Qb6i Qc4V Qbv Qpl QaJ.
  Theorem YhTu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YewI buf tx s ->forall x:word 64,88<=w2n x ->w2n x+24<=w2n buf ->w2n key+52<=w2n x ->memory t x=memory s x.
Proof.
intros base owns key M Sk(Before&After)Early Inv Run Floor x X88 XBuf XKey.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&_)|(u&mid&At&K&G&D&B&Write&Mark&Final&_)].
- pose proof(f_equal fst Same:memory t=memory s)as E;now rewrite E.
- pose proof(YeZX s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(YenA s u bs tx msg fence first owns key 52(proj1 Inv)Own ltac:(lia)ltac:(lia)Write)as Prefix.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h&os&fs&ws&Hu&_&Hlim&_&T72&_&_&_&_&Ts&_&Rows&_&Grp&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj u mid 40 "k" tx(Yo q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(YrY u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Fields:YF7 en transaction_code tx(Yo q)key).
{ split;[change(FLOOKUP(globals(Yj en))(strlit "ts")=Some(ValWord tx));now rewrite Entry|].
split;[change(memaddrs(Yj en)(tx+n2w 40)%w);rewrite Entry;exact(proj1 Slot)|].
split;[change(Yl(Yj en)tx 40=Word(Yo q));rewrite Entry;exact(proj2 Slot)|auto]. }
destruct(YeyR en fin bs pl rows n bo arr tx log buf msg fence first packet stop r(ex_intro _ tx(ex_intro _(Yo q)(ex_intro _ key Fields)))Me(proj1 Ie)Ev)as(Head&Keep).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Inq:List.In q((os++fs)++ws))by(rewrite Eq;apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity).
assert(Ready:Ybl en h q).
{ destruct(proj1(Grp)q Inq)as((LowQ&WidthQ&WideQ&ContentQ) &_).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Ymt u en h h(Yo q)(Yaw q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(Yj en)cellQ=memory u cellQ);now rewrite Entry. }
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Hu).
assert(T40:memory s(tx+n2w 40)%w=Word(Yo q)).
{ rewrite<-(Write(tx+n2w 40)%w ltac:(right;rewrite Yq by(pose proof(w2n_lt fence);lia);lia));exact(proj2 Slot). }
assert(Below:w2n x+24<=w2n(Yo q)).
{ unfold YewI,load_table in Floor;rewrite T40 in Floor;cbn in Floor;lia. }
rewrite E,Z,(YhTt en fin h q key(n2w 1)r x Ready He Hlim Me Tab Key Val Ev X88 Below),A.
exact(Write x(or_intror XKey)).
Qed.
End Qc5N.
Module Qc5O.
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
Import Qau Qae Qaa Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QeX QdO QavI Qef.
Open Scope N_scope.
Import QaR Qa0 Qbi QaT QbE Qe2 Qas QeX Qbm QaJ Qek QZ QbO QOQ QiL Qk3 QY3 Qazc Qav8 QeN Qb5 Qag QeH Qw6 Qmu.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=Y7 s bs tx msg fence first owns/\YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcP parts records zones packet bytes/\YC0 s hp parts records zones msg).
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qe2 Qat Qbi QbO Qa0 QeX Qc2 Qau QfS Qae QaJ QaT Qa9 QU QY QQ QN QT Qaf QJ QZ QaQ Qb5 Qbh QaR QiN QdO Qbm QbE Qdq QeH Qas.
Import Base.
Import words alignment.
Import QZ QT QU Qaa QiN QQ QbO Qab QJ QaJ QN Qau Qae Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QaR Qmu QlO QY3 QiL QCf QfO Qk3 Qbpq QuJ.
  Theorem YhTv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAR ->Prop):YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall hp parts records zones old fresh,YcW s hp dir parts records zones ->YU5 parts records zones bs tx buf cell ->List.Forall2(YaU s tx)tx_rows fresh ->Ydn s hp(YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) -> (forall r,List.In r(old++fresh) ->YvK parts records zones r) ->extra hp parts records zones ->exists top more rs zs,w2n hp<=w2n top/\ YpJ hp parts records zones more rs zs/\ YcW t top dir more rs zs/\ (forall base len a,YcP parts records zones base len ->YD base len a ->memory t a=memory s a) /\ ending top more rs zs) ->Ye3 s bs arr ->YXx t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending/\Ye3 t bs arr.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance R0.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,YcP parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcP parts records zones b len ->YcP more rs zs b len).
{ intros b len R;exact(Y1i hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaB s hp r ->YvK parts records zones r ->YaB t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(S b len Seg)Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t top r).
{ intros r I;exact(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))(Sep r(in_or_app _ _ _(or_introl I)))). }
pose proof(rows_transfer_same_old s t hp top bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply YlZ;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(Sep r I b len Seg)).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold YD;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(YeA1 hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
  Theorem YhTw {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)) ->Ye3 u bs arr ->registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns/\Ye3 z bs arr.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index R0.
split;[exact(YeZV start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build At Run Low Inv Index)|].
destruct Inv as(Tables&Cat).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>YeZU u tx hp old fresh reg parts records zones Rows Group Sep Index).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yag false)YeCq cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
refine(proj2(YhTv u z bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcP parts records zones packet bytes/\YC0 u hp parts records zones msg) (fun hp parts records zones=>YcP parts records zones packet bytes/\YC0 z hp parts records zones msg)Cat Dom Byte(Yao _ _ vector_index_closed(cmd,u)Code Key _ _ Run)_ R0)).
intros hp parts records zones old fresh Dir Regions T G Sep(Packet&Heat).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+exact(proj1(YeZN u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+exact(YeZR u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
End Qc5O.
Module Qc5P.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qa0 Qdq QaT Qbm QZ QQ QG QJ Qaf QY Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 Qb9 Qc1 Qan Qah Qai QbLV QHT.
Import alignment.
Import Qht Qb6r QbLW QbLX Qaw.
Import Qbol Qbpp Qbpq Qb81 QuJ Qaz.
  Theorem YhTx input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA s msg ->Ye3 s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\YbA t msg/\ Ye3 t bs arr/\forall x:word 64,YD(YE bs)(w2n bo-w2n(YE bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfph input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(Yfpj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YmU s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YmU m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(Yh2S input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YqR s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
destruct(Yh2T start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yaa _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa(YqR m a bs _ After RowsM)Alloc)as(TabZ&RowsZ).
destruct(Yeyu start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yaa _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Alloc)as(_&KeepA).
split;[exact(Frame z t Exit TabZ)|split;[|split;[exact(YqR z t bs _ Exit RowsZ)|]]].
- exact(YmU z t msg Exit(Yfpi start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yaa _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
- intros x XGap Lo.
assert(X88:88<=w2n x)by(unfold YD in XGap;lia).
assert(XBo:w2n x+8<=w2n bo)by(unfold YD in XGap;lia).
change(memory(Yj t)x=memory s x);rewrite Exit;change(memory z x=memory s x).
rewrite(KeepA x X88 ltac:(right;split;[lia|left;lia])).
change(memory(Yj a)x=memory s x);rewrite After;change(memory m x=memory s x).
rewrite(XM x XGap Lo).
change(memory(Yj g)x=memory s x);now rewrite En.
Qed.
End Qc5P.
Module Qc5Q.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qaa QbO Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU QbLV QHT Qbok QavK Q3o Qev QeN.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qht Qb6r Qb84 Qbol QzC Qbom.
Import Qb3k QfO Q5t Q7I QQ QG QY Qab Qac QT QJ Qr5 Qb9 Qef Qah Qas QaD QaJ Qasf QhA Qau Qat Qa0 QZ Qa9 Qaa QaT QU Qb3 Qcq QaQ QeO QKI.
Import Q3o QbO ProtectedGlobal.
Import Qc4X Qc5K Qc5P QuJ Qaz.
  Theorem YhTy {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ye3 s bs arr ->evaluate(p,s)=(None,t) ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YnD s t tx/\(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) /\Ye3 t bs arr.
Proof.
intros base owns Piece M K Low Hi Inv R0 Run.
destruct(YKo s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YhTq s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv(or_introl(conj eq_refl eq_refl))Low Hi Own G D Byte Words R0)as(Tb&Rb).
split;[exact Tb|split;[exact(YenA s t bs tx msg fence first owns buf 64(proj1 Inv)Own ltac:(lia)Hi Words)|split;[exact Words|exact Rb]]].
Qed.
  Theorem YhTz input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x index_body en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->aligned 3 buf ->YbA en msg ->Ye3 en bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->((Tables t/\YbA t msg) /\Ymf en t tx(Yew owns lo bs arr buf)) /\ Ye3 t bs arr/\forall x:word 64,YD(YE bs)(w2n bo-w2n(YE bs))x ->lo<=w2n x ->memory t x=memory en x.
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable R0 K88 KBo BoArr ArrBuf Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(wanted:=Yew owns lo bs arr buf).
set(Gap:=fun x:word 64=>YD(YE bs)(w2n bo-w2n(YE bs))x).
set(Inv:=fun u=>((Tables u/\YbA u msg) /\Ymf en u tx wanted) /\ Ye3 u bs arr/\forall x,Gap x ->lo<=w2n x ->memory u x=memory en x).
assert(Transfer:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((Tu&Su) &O) &Ru&Xu).
split;[exact(conj(conj(Frame u v E Tu)(YmU u v msg E Su))(YtY en u v tx wanted O(YDd u v tx wanted E)))|].
split;[exact(YqR u v bs _ E Ru)|].
intros y G Ly;rewrite<-(Xu y G Ly);exact(f_equal(fun z=>memory z y)E). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
apply(Transfer(Yj t)t(eq_sym(Id t))).
refine(YeDF en buf Inv Me _ _ t ret KB(Transfer en _(Id en) (conj(conj(conj Init Stable)(YDd en en tx wanted eq_refl))(conj R0(fun y _ _=>eq_refl))))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as(((Ta' &Sa) &O) &Ra&Xa).
destruct(YhTy a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ra Ev)as(Tb&Fd&Words&Rb).
split;[split;[exact(conj Tb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|]|split;[exact Rb|]].
+apply(YtY en a b tx wanted O);split;[exact Fd|intros w(_&_&_&Away&_);exact(Words w Away)].
+intros y G Ly;rewrite(Words y ltac:(left;unfold Gap,YD in G;lia));exact(Xa y G Ly).
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out a _ D Root OA), <-(YiY input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yq7 false)a)in Reach.
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as(((Ta' &Sa) &O) &Ra&Xa).
destruct(YhTx input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ra K88 KBo BoArr ArrBuf Ev ltac:(lia))as(Tb&Sb&Rb&Xb).
split;[split;[exact(conj Tb Sb)|]|split;[exact Rb|]].
+exact(YtY en a b tx wanted O(Yh0H input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
+intros y G Ly;rewrite(Xb y G Ly);exact(Xa y G Ly).
Qed.
End Qc5Q.
Module Qc5R.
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
Import Qau Qaa Qat QaQ QbU Qcv QG QQ QT QN QJ QY Qab Qac QU QdO QavI Qef.
Open Scope N_scope.
Import QaR Qas QaJ Qek QZ QbO Q7I QOQ QeN Qaza QaD.
Import QfO Q5t Qb6o SiteTracker.
Import Qht Qb6r Qlq Qb86 QvS QCP QbaI QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO Q7I QaR QQ QG QY Qab Qac QN QT Qr5 Qb9 Qaz Qef Qba Qah.
Import QaJ QaD QZ Qas Qb3 QU QbU QeN Qcv SiteTracker Qaa Qb6o Q5t QJ.
Import alignment.
Import Qb6r Qc4Y QvS QOQ QaJ Qat Qau QuJ Qht Qai Qan Qc1 Qev Qr5 Qah Qaz Qb9 Qb3.
Import QfO Qa9 QCP Qlq QaR Qc5L Qc5N Qc5O Qb6o Qc5Q QcM QhJ QaD QbO.
  Theorem YhU0 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(YE bs)+52<=w2n bo ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yj caller) ->Inv(Yj fin) ->Ye3(Yj caller)bs arr ->Ye3((Yj fin))bs arr/\(forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yj fin)y=memory(Yj caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yj fin)(bo+n2w off)%w=memory(Yj caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X&Inc&T&Mk) &Sc) &_&_).
destruct(Yf02(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
pose proof(YqR(Yj caller)u bs _ eq_refl Rc)as Ru.
destruct(YhTs u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_&Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
split;[exact(YqR fin(Yj fin)bs _(Id fin)Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yj caller)(bo+n2w off)%w).
rewrite(YhTu u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ReadFloor(bo+n2w off)%w ltac:(lia)ltac:(lia)ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold YD in G;destruct Ord as(Ob&_);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold YD in G;lia).
change(memory fin y=memory(Yj caller)y).
rewrite(YhTu u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ReadFloor y Y88 YBuf Ky).
reflexivity.
Qed.
Theorem YhU1(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Ye3 u bs arr ->Ye3(z)bs arr/\(forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off/\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_)_ Ru.
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
destruct(YhTw start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_&Rz).
destruct(YZg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group&Cat).
destruct(YexF start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep&_).
split;[exact Rz|split].
- intros y G Ly Ky;unfold YD in G;exact(Keep y ltac:(lia)ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia)ltac:(lia)).
Qed.
Theorem YhU2 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->aligned 3 buf ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yj caller) ->Inv(Yj fin) ->Ye3(Yj caller)bs arr ->Ye3((Yj fin))bs arr/\(forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yj fin)y=memory(Yj caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yj fin)(bo+n2w off)%w=memory(Yj caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_&Sc) &_)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhSz start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj u))Ybm=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(YqR(Yj caller)u bs _ eq_refl Rc)as Ru.
destruct(YhTz input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YmU(Yj caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)as((_&Obs) &Rf&Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
split;[exact(YqR fin(Yj fin)bs _(Id fin)Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(Yj caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yj caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in*;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold YbE,journal_output_regions,YLt;right;right;right;left;left;right;left;split;reflexivity|unfold YD;lia].
Qed.
End Qc5R.
Module QH9.
Import QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ Qr5 Qaz Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k Qas QeN QfA SiteTracker QJ.
Import alignment.
Import Qc4X Qboj QTG QauY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a Qf0 QaT.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QBZ QKV Qat Qau.
Import Qc4s Qc4t Qyq.
  Import QuJ Qaz.
  Definition YnK(b:state 64 HostMemory.HostMemory)(bs bo arr tx buf:word 64)(lo:N)(u:state 64 HostMemory.HostMemory):Prop:=Yjp u bs tx buf arr/\Ye3 u bs arr/\ (forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory u y=memory b y) /\ forall off,16<=off/\off+8<=72 ->memory u(bo+n2w off)%w=memory b(bo+n2w off)%w.
End QH9.
Module Qc5S.
Import Qt5 Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QN QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ QN.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Qb6v QEZ Qc54 QeN Qas Qc55 Qc5A Qc5G QbpG.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc5H QbpC.
    End Qc5S.
Module Qc5T.
Import QWs QeR.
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
Import Qae Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import Qbi QaT QbE Qas Qbm QeN.
Import QfO SiteTracker.
Import Qb86 QvS Q0l.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qat Qbi QfS Qae QaT Qa9 QT QJ QaQ QiN QdO Qbm QbE Qdq Qas.
Import Base.
Import words alignment.
Import QT QiN Qab QJ Qae Qbi Qbm QbE Qdq Qa9 QlO QCf QfO QWs QeR Qbpq QuJ QlC QqA.
  Theorem YhU3 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yc3 s bs tx buf arr msg owns X ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->Ye3 s bs arr ->Ye3 t bs arr.
Proof.
intros(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)(_&_&_&_&Cover)Dom Byte Keep R0.
pose proof Runtime as(h&oo&ff&ww&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YBr s bs tx msg fence first hp owns Runtime H)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
assert(Frame:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p&k&A&S);exact(Keep p k a A S). }
assert(BoEq:old=os).
{ apply(Yif s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
End Qc5T.
Module Qc5U.
Import Qt5 Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QN QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ QN.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Qb6v QEZ Qc54 QeN Qas Qc55 Qc5A Qc5G QbpG.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc5H QbpC.
  Import Qc5S.
  End Qc5U.
Module Qc5V.
Import Qt5 Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QN QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ QN.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Qb6v QEZ Qc54 QeN Qas Qc55 Qc5A Qc5G QbpG.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc5H.
  Import Qc5S Qc5U QbpE QbpC.
  End Qc5V.
Module Qc5W.
Import Qt5 Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat Qau QfS QaT Qa9 QN QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ QN Qau.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QlC QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal QfO Qb6u.
Import panLang.
Import QaQ Qb6v QEZ Qc54 QeN Qas QfO Qc55 QvS Qc5A Qc5G QbpG.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc5H QbpC.
  Import Qc5S Qc5U QlC QWs QvS.
  Lemma YhU4 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yc3 s bs tx buf arr msg owns X ->Ycf X s t ->forall a,YD tx 72 a ->memory t a=memory s a.
Proof.
intros(Runtime&_)(_&_&_&_&Cover)Keep a C.
pose proof Runtime as(h&oo&ff&ww&Ptr&_).
destruct(YBr s bs tx msg fence first h owns Runtime Ptr)as(os&fs&ws&Bl&Tr&Warm&Gr&_).
destruct(Cover h os fs ws Ptr Bl Tr Warm Gr a(or_intror(or_introl C)))as(p&k&A&S);exact(Keep p k a A S).
Qed.
  End Qc5W.
Module Qc5X.
Import Qt5 Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat QfS QaT Qa9 QN QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ QN.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Qb6v QEZ Qc54 QeN Qas Qc55 Qc5A Qc5G QbpG.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qc5H.
  Import Qc5S Qc5U Qc5W Qc5V QbpE QbpC.
  End Qc5X.
Module Qc5Y.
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
Import Qc4u QVC Qaza QaD Qio Qb9 Qbm Qb5 Qfi Qev Qas QeN Qr5 QZ QT Qag Qc4p Qb7l Qb7s QU Qb3 Qan Qah Qht QCP Qav8 QQ Qba QnJ QB0 Qc1 QMP Qac Qai Qek QJ QcF Qbv QB5 QfO Qlq QY QaJ QayF QN QOH Q7I Qau Qat QG Qaz QvS QBD QaT Qcv QbU Qae QbE Qa0 QcC Qazc QOQ.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeCq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Import SourceSemantics.
  Theorem YhU5 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X Y:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YNV u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YNV z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->forall(stop:word 64)len0(sources:word 64->N->Prop)b0,w2n msg+176<=w2n fence+len0 ->Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->YbF u msg ->YbF z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit((Runtime&Cat) &_).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions& (_&Slab) &_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YeZU u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
apply(Ysb u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold YD in*;lia].
Qed.
Theorem YhU6 input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 u bs tx buf arr msg owns X ->YNV fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YbF u msg ->YbF fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YhTK u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yeya u fin hp top X H T))as(_&Origin&_&_).
set(key:=YE bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybl u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(YeyT u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
apply(Ysb u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia.
Qed.
Theorem YhU7 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x(Yh guestFn_idx_start_account)u ->FLOOKUP(globals u)Ybm=Some(ValWord buf) ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC u bs X ->YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbA u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YNV fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->YbF u msg ->YbF fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
assert(Initial:Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X u dir packet) /\ YPR u dir buf/\Yru u bs/\load_table(memory u)tx 40=load_table(memory u)tx 40/\YrP u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YCR u u eq_refl))))).
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
set(K:=fun(b:word 64)(len:N)=>b=msg/\len=176).
assert(KBd:forall h b len,Yn u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh(-> & ->);assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in*;change(w2n YG)with 2701132496 in*. lia. }
assert(KBf:forall b len,K b len ->YU b len buf 64)by(intros b len(-> & ->);right;lia).
assert(K72:forall h r,Yn u h ->Ybl u h r ->Yl u bs 72=Word(Yo r) ->Yau K r).
{ intros h r Hh R Gr72.
destruct(YFv _ _ _ 6%nat YaL Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yl u bs 72=Word(Yo q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(Yba u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w(-> & ->)Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia. }
assert(KAI:forall h r,Yn u h ->YaB u h r ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r).
{ intros h r Hh R N b len c w[(-> & ->)|(-> & ->)]Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold YU in*;lia.
- destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(r=ai).
{ apply(Yba u h hc r ai(YaQ u h r R)(YaQ u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(YhTP input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(Ysb u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End Qc5Y.
Module Qc5Z.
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
Import QBD QOH QMP Qht Qai Qan Qc1 Qev Qb7s Qr5 Qah Qaz Qb9 Qb3 QlC Qbv Qau Qae Qaa Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab Qac QU QdO QavI Qef.
Open Scope N_scope.
Import Qa0 Qbi QaT QbE Qas Qbm QaJ Qek QcF QZ QcC QbO Q7I QOQ Qazc Qav8 QeN Qb5 Qaza Qag QaD QfO Qlq Qa9 QB5.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeCq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QCP QVy Qyq Qb8c Qlq QbE.
  Import SourceSemantics.
Import Qc4p Qb7l Qio Qba QvS Qbh QVC Qc4o Qc4u Qcw Qfi Qc4v.
Import Qc40 Qbog QazI.
  Lemma YhU8 {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s hp r) ->List.NoDup(map Yo((os++fs)++ws)) ->w2n tx+72<dimword 64 ->Ycf(scan_kept s bs tx(os++fs))s t ->YPh s t tx.
Proof.
intros Bl Tl Rd ND Fit Keep.
split;[exact(YhSB s t _ tx 72 32 Keep(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(lia)Fit)|].
intros h src Live Slot.
destruct(Ybv s tx _ fs(Build_record_table 32 20 24 8)Tl ltac:(cbn;tauto))as(xs&q&ys&Eq& (_&Stamp) &Width&_).
assert(Q:List.In q fs)by(rewrite Eq;apply List.in_elt).
assert(Qi:List.In q(os++fs))by(apply List.in_or_app;now right).
change(Yl s tx 32=Word(Yo q))in Stamp.
assert(src=q)by(apply(Yba s h hp src q Live(Rd q Qi));congruence);subst src.
destruct(Ybv s bs _ os YaL Bl ltac:(apply List.in_or_app;right;now left))as(us&mark&vs&B& (_&M) &_).
change(Yl s bs 72=Word(Yo mark))in M.
assert(NeB:Yo q<>load_table(memory s)bs 72).
{ change(Yo q<>theWord(Yl s bs 72));rewrite M.
rewrite<-List.app_assoc in ND.
intros E;apply(YeXB os(fs++ws)mark q ND);[rewrite B;apply List.in_elt|apply List.in_or_app;now left|symmetry;exact E]. }
destruct(Ybv s tx _ fs(Build_record_table 40 52 56 8)Tl ltac:(cbn;tauto))as(us1&codeRow&vs1&C& (_&Code) &W&_).
change(Yl s tx 40=Word(Yo codeRow))in Code.
assert(NeT:Yo q<>load_table(memory s)tx 40).
{ change(Yo q<>theWord(Yl s tx 40));rewrite Code;intro E.
assert(I:List.In codeRow(os++fs))by(apply List.in_or_app;right;rewrite C;apply List.in_elt).
pose proof(Yba s hp hp q codeRow(Rd q Qi)(Rd codeRow I)E)as Same.
change(Yaw q=20)in Width;change(Yaw codeRow=52)in W;congruence. }
intros p n a S A;apply(Keep p n a);[right;right;exists q;auto|exact A].
Qed.
Theorem YhU9 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X Y:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YNV u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YNV z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yjp u bs tx buf arr ->(YPh u z tx/\(YvI u bs ->YvI z bs)) /\Yjp z bs tx buf arr/\(forall a,YD tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rz as(InputZ&SpanZ&SepZ&FloorZ&_).
destruct(Yezz start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin&_&_).
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions&_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YeZU u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
assert(Rd:forall r,List.In r(os++fs) ->Ybl u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(YtW u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(YtW u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs&Trr&_).
assert(Kept:Ycf(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',Yn z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold Yn in Pt,P';rewrite Pt in P';injection P' as<-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[split;[exact(YhU8 u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(YhSG u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YhSD u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanZ FloorZ(YhTQ z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ)SepZ P).
Qed.
Theorem YhUA input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 u bs tx buf arr msg owns X ->YNV fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yjp u bs tx buf arr ->(YPh u fin tx/\(YvI u bs ->YvI fin bs)) /\Yjp fin bs tx buf arr/\(forall a,YD tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YhTK u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yeya u fin hp top X H T))as(_&Origin&_&_).
set(key:=YE bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybl u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(YeyT u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
assert(Q40:Yo q=load_table(memory u)tx 40).
{ destruct Slot as(_&G40);change(Yl u tx 40=Word(Yo q))in G40;change(Yo q=theWord(Yl u tx 40));rewrite G40;reflexivity. }
assert(Kept:Ycf(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&N72&N40&S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(YcE u hu _ _ _ _ Live Lr Wide b0 len S)as(B1&B2&B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold YU in*;lia.
+refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',Yn fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yn in Pt,P';rewrite Pt in P';injection P' as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
split;[split;[exact(YhU8 u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(YhSG u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YhSD u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhTQ fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF)SepF P).
Qed.
Theorem YhUB input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x(Yh guestFn_idx_start_account)u ->FLOOKUP(globals u)Ybm=Some(ValWord buf) ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC u bs X ->YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbA u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YNV fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->Yjp u bs tx buf arr ->(YPh u fin tx/\(YvI u bs ->YvI fin bs)) /\Yjp fin bs tx buf arr/\(forall a,YD tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rf as(InputF&SpanF&SepF&FloorF&_).
assert(Initial:Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X u dir packet) /\ YPR u dir buf/\Yru u bs/\load_table(memory u)tx 40=load_table(memory u)tx 40/\YrP u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YCR u u eq_refl))))).
destruct(YhTJ input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)as(Y' &_&_&_& (_&_&_&_&Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(hc=hu)by(unfold Yn in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->Ybl u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(YtW u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(YtW u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(Ybv u bs _ _ YaL Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:Yo q=load_table(memory u)bs 72).
{ destruct Slot72 as(_&G72);change(Yl u bs 72=Word(Yo q))in G72;change(Yo q=theWord(Yl u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold YbE;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr&Wr&Wide' &Live).
destruct(YcE u hu _ _ _ _ Live Lr Wide' b len S)as(B1&B2&B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold YU in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,Yn u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n YG)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->YU b len buf 64).
{ intros b len[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];unfold YU;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold YU in Ap;lia. }
assert(K72:forall h r,Yn u h ->Ybl u h r ->Yl u bs 72=Word(Yo r) ->Yau K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(Yba u hu hu r q R(Rd q Iq));rewrite Q72;change(Yo r=theWord(Yl u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq&_).
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&N72&_&S)]].
- unfold YU;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,Yn u h ->YaB u h r ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(Yba u hu hu r ai(YaQ u hu r R)(YaQ u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w[Kb|Bf]Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold YU in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n YG)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(YhTP input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(Yie(Yh guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top&Pt&GrowT).
assert(Grows:forall h',Yn fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yn in P';rewrite Pt in P';injection P' as<-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(w2n_lt fence).
split;[split;[exact(YhU8 u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(YhSG u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YhSD u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhTQ fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF)SepF Prot).
Qed.
End Qc5Z.
Module QVd.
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
Import Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QeX QdO QavI Qef.
Open Scope N_scope.
Import QaR QaT Qas QeX QaJ Qek QZ QOQ Qk3 QY3 Qazc Qav8 QeN Qb5 Qag Qw6.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=Y7 s bs tx msg fence first owns/\YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcP parts records zones packet bytes/\YC0 s hp parts records zones msg).
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qat QeX QfS Qae QaJ QaT Qa9 QU QY QQ QN QT Qaf QJ QZ QaQ Qb5 QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import QZ QT QU QiN QQ Qab QJ QaJ QN Qae Qa9 QaR QlO QCf QfO.
  Import Qc5O Qk3 Qlq QY3.
  Theorem YhUC {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv(fence0:word 64)(len0:N):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) -> (forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)) ->Yd2 z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0).
Proof.
intros M Base Root Target Look Build At Run Low Inv Index.
pose proof(YdV u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ Inv)as InvT.
split;[exact(proj1(YeZV start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build At Run Low InvT Index))|].
destruct Inv as(Tables&Cat).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>YeZU u tx hp old fresh reg parts records zones Rows Group Sep Index).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yag false)YeCq cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
refine(YeZO u z bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>(YcP parts records zones packet bytes/\YC0 u hp parts records zones msg) /\YcP parts records zones fence0 len0) (fun hp parts records zones=>(YcP parts records zones packet bytes/\YC0 z hp parts records zones msg) /\YcP parts records zones fence0 len0)Cat Dom Byte(Yao _ _ vector_index_closed(cmd,u)Code Key _ _ Run)_).
intros hp parts records zones old fresh Dir Regions T G Sep((Packet&Heat) &Slab0).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))as(top&more&rs&zs&Grow&Step&End&Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split;[split|exact(proj1(YeZN u z h top dir parts records zones more rs zs fence0 len0 Dir Slab0 Step End))]]]]].
+exact(proj1(YeZN u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+exact(YeZR u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
End QVd.
Module Qc5a.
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
Import Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qab QU QeX QdO QavI Qef.
Open Scope N_scope.
Import QaR QaT Qas QeX QaJ Qek QZ QOQ Qk3 Qazc QeN Qw6.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:=Y7 s bs tx msg fence first owns/\YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcP parts records zones packet bytes/\YC0 s hp parts records zones msg).
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qat QeX QfS Qae QaJ QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import QZ QT QU QiN QQ Qab QJ QaJ QN Qae Qa9 QaR QlO QCf QfO.
  Import Qc5O Qk3 Qlq.
Import QVd Qazc QH0 QlC.
  Theorem YhUD {F}(start en b u z b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) -> (forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)) -> (forall b1 len,sources b1 len ->w2n fence0<=w2n b1/\w2n b1+len<=w2n fence0+len0) ->Ycf(sources)b0 u ->Ycf(sources)b0 z.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index Inside Kb.
destruct Inv as(Tables&Cat).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&CatBound&Regions& ((Packet&Heat) &Slab0) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (YeZU u tx h old fresh _ parts records zones T Group Sep Index))as(top&more&rs&zs&Grow&Step&End&Keep).
intros b1 len a S C;destruct(Inside b1 len S)as(Lo&Hi).
rewrite(Keep b1 len a(YenX parts records zones fence0 len0 b1 len Slab0 Lo Hi)C);exact(Kb b1 len a S C).
Qed.
End Qc5a.
Module Qc5b.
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
Import Qae Qat QaQ QbU Qcv QG QQ QT QN QJ Qaf QY Qab QU QdO QavI Qef.
Open Scope N_scope.
Import Qas QaJ Qek QZ QcC Q7I QOQ Qazc Qav8 QeN Qb5 Qaza Qag QaD.
Import QfO SiteTracker.
Import Qht Qb86 QvS QCP QbaI QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO Q7I QQ QG QY Qab QN QT Qr5 Qaz Qef.
Import QaJ QaD QZ Qas Qb3 QU QbU QeN Qcv Qaf SiteTracker QJ.
Import alignment.
Import QvS QOQ QaJ Qat Qae Qht Qan Qr5 Qaz Qb3.
Import Qa9 QCP QaD.
  Import QVd Qc5a.
Import QB0 Q0l QcC Qav8 Qazc QfO Qag.
  Theorem YhUE(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z -> (forall b1 len,sources b1 len ->w2n fence0<=w2n b1/\w2n b1+len<=w2n fence0+len0) ->Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->Yjo b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_) (((Y&_&Rz&_) &_) &_)Inside(SlabU&Ex&Kb&Kai).
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/sources p k).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct(YhUC start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0 M Base Root Target Look Build Here Run Low(conj Ex(proj2 SlabU))Key)as(Next&CatZ).
refine(conj(conj(proj1(proj1 Rz))CatZ) (conj Next(conj _ _))).
- exact(YhUD start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt&Cat).
pose proof Rt as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&StrongU&Sep&Name&Width&Start&Ready&Away&Scratch&Safe&Floor&CatBound&Regions& ((Packet&Heat) &Slab0) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (YeZU u tx h old fresh _ parts records zones T Group Sep Key))as(top&more&rs&zs&Grow&Step&End&Keep).
assert(Closed:keeps_key(Yag false)YeCq cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans(Yao _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(YIe u z h hz index q(YaQ u h index Ready) (YaQ z hz q ReadyQ)ltac:(congruence)_).
intros a W;exact(Keep(Yo index)88 a(Safe _ _(or_introl(conj eq_refl eq_refl)))W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End Qc5b.
Module Qc5c.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qat QbV Qbi Qa0 QeX Qau QfS Qae QaT Qa9 QQ QT QJ QZ QaQ Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QQ Qab QJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QaR QqA QlO QCf Qw6 QWs Qpl.
Import Qbpq QuJ Qaz.
  Import Qlq.
  Import Qbq3 QZv.
Theorem YhUF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len(fence0:word 64)(len0:N):mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) -> (p=buf/\len=64 \/p=YE bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->Ye3 s bs arr ->YOA s t/\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\Ye3 t bs arr.
Proof.
intros M(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Heat) &SlabE) &IX)Choice Before After Own G Dom Byte Write R0.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tr&Fence&Msg&Top&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Stop:Yn t hp)by(unfold Yn;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[->_]]];lia).
assert(WordFrame:forall b n a,YU b n p len ->YD b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YU;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs/\n=80 \/b=tx/\n=72 \/b=msg/\ n=176) ->YD b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:Y7 t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r&base&k&I&S&C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs&TxR&Pivot&Buf&Key).
assert(Protected:YcP parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> &_)];assumption).
assert(Dt:YcW t hp dir parts records zones).
{ destruct Protected as(Cover&Rows&Zones);pose proof Dir as(_&_&_&_&_&C).
eapply(YqC s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YDN s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,YaB s hp r ->(forall b k a,YV r b k ->YD b k a ->memory t a=memory s a) ->YaB t hp r).
{ intros r(Base&W&Wide&Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:YaB t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> &E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Ydw s hp index b k Ready S);lia. }
assert(HeatT:YC0 t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YeZQ s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t hp r).
{ intros r I;apply(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
exact(RowWords r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))). }
pose proof(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[exact(Yh2k s t hp hp index H Ready Name Stop Ix ltac:(now rewrite G))|].
split;[|exact RowsT].
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
- eapply YlZ;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj(conj Packet HeatT)SlabE).
Qed.
End Qc5c.
Module Qc5d.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG QhP Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv Qmu Q78 QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD QLc Qb3 QJq QlO QqA QeX Qe2 QKz Q0I Qb4T.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcH Q8w QfO Qb4U.
Import Q5u Qbpq QuJ Qaz.
  Import Qc5J Qlq.
  Import Qbq3 QZv.
Theorem YhUG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop)(fence0:word 64)(len0:N):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) ->List.In spec tx_rows ->YenK s spec dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ye3 s bs arr ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YOA s t/\ (exists hp row,Yn t hp/\Yo row=dst/\YaB t hp row) /\ Yd2 t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns(fun _ parts records zones=>YcP parts records zones fence0 len0) /\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\Ye3 t bs arr.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value R0 Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YenL s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaB s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcI key(Yaw item)x ->exists b len,Yop extended peers b len/\YD b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yaw item<=dimword 64)by congruence.
destruct(Yepi s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YxX parts hp top)in*.
set(new:=Yd7 item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YDc t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:Ypp s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Ypp s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaB t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t top r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&Wd&Wide&Live).
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;refine(Keep b len a(or_intror(ex_intro _ r(conj _ Seg)))C).
unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact I. }
pose proof(rows_transfer_same_old s t hp top bs arr old Block BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[exact(Yh2k s t hp top index H IndexReady IndexName P Ix ltac:(rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName))|].
split.
{ exists top,new;split;[exact P|split;[change(Yo item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact(conj Protected RowsT)].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YYc t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YEl s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y2R s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcP parts records zones b len ->YcP more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcP parts records zones packet(w2n stop-w2n packet) ->YcP more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
apply(Yepj s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YD in*;lia].
Qed.
End Qc5d.
Module Qc5e.
Import Base.
Import words.
Import panSem.
Import Qat QlC Qab QT QJ.
Open Scope N_scope.
Import QlC.
  Lemma YhUH {F}(s t b0:state 64 F)(sources:word 64->N->Prop)(p:word 64)(len:N): (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) -> (forall b n,sources b n ->w2n p+len<=w2n b) ->Ycf(sources)b0 s ->Ycf(sources)b0 t.
Proof.
intros W Above Kb b n a S(Lo&Hi);pose proof(Above b n S)as Ab.
rewrite(W a ltac:(right;lia));exact(Kb b n a S(conj Lo Hi)).
Qed.
End Qc5e.
Module Qc5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ Qab QT QJ Qr5 Qaz Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qa0 QZ Qa9 QaT QU Qb3 QaQ.
Import lemmas.
Import Qb7j QbO Qc2 QcH Qas.
Import alignment.
Import Qb7k QuJ Qaz.
  Import Qc5L Qc5c Qc5d.
Import QB0 Qbq3 Qc5e QaR.
Lemma YhUI {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n) ->Y7 s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(or_introl O)P)].
Qed.
Lemma YhUJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p len fence0 len0(sources:word 64->N->Prop)(b0:state 64 F):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Carry:=fun u=>Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in mapped s ->Carry s -> (p=buf/\len=64 \/p=YE bs/\len=52/\w2n p+52<=w2n arr+128) ->w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->Ye3 s bs arr -> (forall b k,sources b k ->w2n p+len<=w2n b) ->Carry t/\Ye3 t bs arr.
Proof.
intros owns Carry M(Sl&Ex&Kb&Kai)Choice Before After Own G Dom Byte Write Rows Above.
set(ext:=fun b k=>owns b k \/sources b k).
destruct(YhUF s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first ext p len fence0 len0 M(conj Ex(proj2 Sl))Choice Before After(or_introl Own)G Dom Byte Write Rows)as(O& (Et&Cat) &Rt).
refine(conj(conj(conj(YhUI t bs tx msg fence first owns _ Et)Cat) (conj Et(conj _(Yh2j _ _ _ _ O Kai))))Rt).
refine(YhUH s t b0 sources p len Write Above Kb).
Qed.
Theorem YhUK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Carry:=fun u=>Yjo b0 u bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence first fence0 len0 sources in mapped s ->Carry s ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,regular b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ye3 s bs arr ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Carry t/\Ye3 t bs arr.
Proof.
intros regular owns Carry M(Sl&Ex&Kb&Kai)Tin Supported Slot Fit Q D K V R0 Run.
set(ext:=fun b k=>owns b k \/sources b k).
assert(Q2:forall x,YcI key(record_key_size spec)x ->exists b len,ext b len/\YD b len x).
{ intros a W;destruct(Q a W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl(or_introl R)))C). }
destruct(YhUG s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret ext fence0 len0(fun _ _ H=>or_introl H)M(conj Ex(proj2 Sl))Tin(or_introl Supported)Slot Fit Q2 D K V R0 Run)as(O&_& (Et&Cat) &Words&Rt).
refine(conj(conj(conj(YhUI t bs tx msg fence first owns _ Et)Cat) (conj Et(conj _(Yh2j _ _ _ _ O Kai))))Rt).
intros b l a S W;rewrite(Words b l a(or_intror S)W);exact(Kb b l a S W).
Qed.
End Qc5f.
Module Qc5g.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qaa QbO Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU QbLV QHT Qbok QavK Q3o Qev QeN.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qht Qb6r Qb84 Qbol QzC Qbom QaT Qa0 Qc4j QbO Qas Qaa QVC Qc4l Qlq Qb86 Qb8L QMF Qb8a QMP QB5 Qb8Q Qb8V QOH QBD Qbv QbLd Qc4m Qc4n Qc4X Qc5P.
Import ProtectedGlobal QB0 Qc5f QuJ Qaz Qc5Q.
Theorem YhUL input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix fence0 len0 sources(b0:state 64 HostMemory.HostMemory):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y u dir packet) /\ YPR u dir buf/\Yru u bs/\load_table(memory u)tx 40=load_table(memory en)tx 40/\YrP en u in let Carry:=fun u=>Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x index_body en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->Ye3 en bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
assert(RegFrame:forall u v Y,Yj v=Yj u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Yezj u v dir buf E Span)(conj(YJu u v bs E S)(conj(eq_trans(f_equal(fun z=>load_table(memory z)tx 40)E)W)(YFU en u v OrU(YCR u v E))))). }
assert(Fr:forall a b,Yj b=Yj a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YUu a b bs tx msg owns X E(Cx Ce))(conj(Yeyy a b bs X E Mk)(YmU a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Move:forall a b,Yj b=Yj a ->Carry a ->Carry b).
{ intros a b E;exact(Yh2n a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u/\Ye3 u bs arr/\Carry u).
assert(Transfer:forall a b,Yj b=Yj a ->Full a ->Full b).
{ intros a b E(T&R&C);exact(conj(Fr a b E T)(conj(YqR a b bs _ E R)(Move a b E C))). }
apply(Move(Yj t)t(eq_sym(Id t))).
refine(YhTG false en buf Full Carry _ Me _ _ t ret KB(Transfer en _(Id en)(conj(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen)))Run).
- intros a(_&_&Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
split;[exact Loc|apply(Transfer b _(Id b))].
destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _(Yuj g 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YhUJ a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA(or_introl(conj eq_refl eq_refl))Low Hi Own G Dom Byte Words RowsA Above)as(CarryB&RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(YhTI a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhTH a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Yru b bs).
{ apply(Yezw a b bs Origin);[|exact(Y67 b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YezN a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(YiY input ctxt s0 k out a _ D Root OA),<-(YiY input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yq7 false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
exact(Yh2o input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End Qc5g.
Module Qc5h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab Qac QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qa0 QZ Qa9 QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qauj Qio QbO Qc2 QcH Qas QeO.
Import alignment.
Import Qb7k QFm QuJ Qaz.
  Import Qc5L.
Import QB0 Qc5f.
Theorem YhUM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YE bs in let Carry:=fun u=>Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in(forall b k,sources b k ->w2n key+52<=w2n b) ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->Carry s ->Ye3 s bs arr ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Carry t/\Ye3 t bs arr.
Proof.
intros base owns key Carry Above M Sk(Before&After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->Carry u ->Ye3 u bs arr ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->Carry v).
{ intros u v Mu T Ru Mem G D B;refine(proj1(YhUJ u v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key 52 fence0 len0 sources b0 Mu T(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B _ Ru Above));intros a _;now rewrite Mem. }
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- split;[exact(Frame s t M Inv R0(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
exact(Yewp s t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Same))R0).
- destruct(YhUJ s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key 52 fence0 len0 sources b0 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write R0 Above)as(Iu&Ru).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj u mid 40 "k" tx(Yo q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yh2n u en b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Bound:Yl en tx(record_offset spec)=Word(Yo q)).
{ change(Yl(Yj en)tx 40=Word(Yo q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,YcI key(record_key_size spec)a ->exists b len,YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
destruct(YhUK en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yo q)key(n2w 1)r fence0 len0 sources b0 Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val(YqR u en bs _ Entry Ru)Ev)as(Done&Rfin).
pose proof(Yh2n fin mid b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(YqR fin mid bs _ Exit Rfin)(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
exact(Yewp mid t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Final))(YqR fin mid bs _ Exit Rfin)).
Qed.
End Qc5h.
Module Qc5i.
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
Import Qbm QeX QZ QlN QU Qaa Qgo QQ Qbi Qek QJ QcF QfO QaJ QN Qau Qat QG QaT Qcv QbU Qae QbE Qfu Qazc QOQ QVd.
Open Scope N_scope.
Import list.
Lemma YhUN {F}(s t:state 64 F)bs hp top os rest owns(cover:word 64->N->Prop):Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->List.Forall2(YaU s bs)(block_rows++[YaL])os ->Ydn s hp owns(os++rest) ->cover bs 80 ->(forall r,List.In r os ->forall b len,YV r b len ->cover b len) -> (forall b len x,cover b len ->YD b len x ->memory t x=memory s x) ->YcB s bs ->YcB t bs.
Proof.
intros H Top Grow Limit Dom Byte Block Group Base Rows Keep R.
destruct R as(h&item&P0& (D&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q(os++rest))by(apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Yba s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaL record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold Yl in*;rewrite(Keep bs 80 _ Base);[exact Cell|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YrR t hp top q Grow);apply(Yfc s t hp q R Dom Byte).
intros b len x Seg;exact(Keep b len x(Rows q Member b len Seg)).
Qed.
Theorem YhUO {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)) ->YcB u bs ->YcB z bs.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index.
destruct Inv as(Tables&Cat).
pose proof Tables as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&CatBound&Regions& (Packet&Heat) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (YeZU u tx h old fresh _ parts records zones T Group Sep Index))as(top&more&rs&zs&Grow&Step&End&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhUN u z bs h top old fresh _(YcP parts records zones)H(proj1 End) (proj1 Grow)ltac:(lia)Dom Byte B Group(proj1 Regions)_ Keep).
intros r I;apply Sep;apply in_or_app;auto.
Qed.
End Qc5i.
Module Qc5j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qio Qas Qauj QZ QT Qb3 Qgo QQ Qba Qac Qaj Qazf QfO QaR Qau Qaz QaT Qae Q4W Qfu Qc5i.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Import alignment.
  Lemma YhUP {F}(s t:state 64 F)bs:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YcB s bs ->YcB t bs.
Proof.
intros Same Dom Byte(hp&r&H& (D&Cell) &R&W).
assert(M:memory t=memory s)by exact(f_equal fst Same).
assert(G:globals t=globals s)by exact(f_equal snd Same).
exists hp,r;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yl;now rewrite M]|].
split;[apply(Yfc s t hp r R Dom Byte);intros;now rewrite M|exact W].
Qed.
Theorem YhUQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YcB s bs ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YcB t bs.
Proof.
intros base owns key M Sk(Before&After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(YeBm s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)as[(Same&Dom&Byte)|(u&mid&At&K&G&D&B&Write&Mark&Final&Dom&Byte)].
- exact(YhUP s t bs Same Dom Byte R0).
- pose proof(YeZX s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
apply(YhUP mid t bs Final Dom Byte).
refine(Ydar u mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 40 52 56 8) "k" key(YpV u _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Iu))_ ltac:(cbn;tauto) (path_mapped _ _ _ _ M At)K Mark).
destruct(proj1 Inv)as(h&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
refine(YhUN s u bs h h os(fs++ws)owns(fun c len=>w2n c+len<=w2n key \/w2n key+64<=w2n c)H _(N.le_refl _)ltac:(lia)D B Block _(or_introl Before)_ _ R0).
+unfold Yn;now rewrite G.
+now rewrite app_assoc.
+intros r Ir c len Seg;apply or_comm;exact(proj2(proj1 Gr r ltac:(apply in_or_app;left;apply in_or_app;auto))key 64 c len Own Seg).
+intros c len y Sep C;unfold YD in C;apply Write;lia.
Qed.
End Qc5j.
Module Qc5k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qbm Q0I Qas QZ QT QU Qrz Qb3 Qaa Qgo QKz Qb3f QQ Qab QcF Q5t QfO QaJ QaR Qau Qat QhP QaT Qae QbE Qa0.
Open Scope N_scope.
Import alignment.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Lemma YhUR {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->mapped s ->Y7 s bs tx msg fence first owns ->Yl s bs 72=Word dst ->YenE s tx YaL owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->YcB s bs ->YcB t bs.
Proof.
intros BsO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)D Operand ArgD Key Val Run(h&q&H& (DomQ&Slot) &Rq&Width).
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybv s bs _ _ YaL Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
change(Yl s bs 72=Word(Yo target))in Dptr;rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Yba s hp hp q target(proj1 Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybl s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YenF s hp tx YaL owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(Yemx s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
exists top,(Yd7 target arrays);split;[exact P|split;[split|exact(conj Ready Width)]].
- now rewrite Dom.
- unfold Yl in*;rewrite(W bs 80 _ BsO);[exact Slot|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YhUS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->YcB s bs ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YcB t bs.
Proof.
intros owns M Inv Addr Aw Indexed Index Run.
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(I:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
apply(Yov fin t bs Exit).
refine(YhUR en fin bs tx msg fence first _ addr(n2w 1)rv owns _ Me(proj1 Ie)D _ T K V Body(Yov s en bs Entry Index)).
- left;left;left;left;auto.
- right;exists spec,aw;auto.
Qed.
End Qc5k.
Module Qc5l.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qc7 Qb9 Qc5k Qas QZ QT QU Qaw Qb3 Qan Qah Qgo QKz QQ Qc1 QSq Qac Qai QbO Qkt Qaf QJ QaU Qab Qb88 Q5t QfO Qcw QY Qbh QN Qau Qat QG Qc5i QhW Qh9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem YhUT input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcB en bs ->YcB last bs.
Proof.
intros owns D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&Bg&Tg&Br&Tr&Warm&Gr&ND&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,YV m c kl ->w2n bs+80<=w2n c/\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V&Wd&Wide&Live) &Apart).
destruct(YcE en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb&Min&End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
refine(YhUN en last bs hp next os(fs++ws)owns(fun p len=>lo<=w2n p/\w2n p+len<=w2n hp)Hp H(proj1 Span)ltac:(lia)Dom Byte Br _ _ _ _).
- now rewrite app_assoc.
- split;lia.
- intros r I0 b len Seg.
destruct(SegLo r ltac:(apply in_or_app;left;apply in_or_app;left;exact I0)b len Seg);split;lia.
- intros b len x[Lb Hb] [Lx Hx];apply Old;lia.
Qed.
Theorem YhUU input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcB s bs ->YcB t bs.
Proof.
intros owns D start Root At Nib lo L U P Init Arg Slot Row Run Cut R0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Yov s t bs Eq R0).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
pose proof(YhUS en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE(Yov s en bs Entry R0)Exec)as RowsF.
destruct(Yez7 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root To),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
apply(Yov last t bs Exit).
exact(YhUT input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L U P Tb RunW ltac:(lia)(Yov fin before bs Next RowsF)).
Qed.
End Qc5l.
Module Qc5m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qb9 QzS Qfi Qc5l Qas Qnr QZ QT QU Qaw Qb3 Qan Qaa Qc2 Qah Qgo QKz QbLV QQ QHT Qc1 Qai QbO Qaf QJ Qab Q5t QfO QY Qbh QN Qau Qat QG Qae Qaup Qc5i.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(YhT false).
Theorem YhUV {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->Tables s ->YcB s bs ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YcB t bs.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Index Run.
destruct Init as(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(pinned:=YPu bs tx(old++fresh)).
assert(Range:forall b k,YuR pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|(r&I&S)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L&W&Wide&Live);exact(YcE s hp _ _ _ _ Live L Wide b k S).
- unfold sourceBase in Low;lia. }
assert(Away:Yau(YuR pinned buf)index).
{ intros b k q m[P|P]Seg;[exact(Apart b k q m P Seg)|exact(Scratch b k q m P Seg)]. }
destruct(YeBx initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(OwnBuf:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YD b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_intror(or_intror(ex_intro _ r(conj I Seg))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YD in Cell;[right|left];lia. }
assert(Fb:forall a,YD bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(conj eq_refl eq_refl)));unfold YD in*;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
refine(YhUN s t bs hp top old fresh _(fun b len=>forall a,YD b len a ->memory t a=memory s a)H Ptr(proj1 Span)ltac:(lia)Dom Byte Bl G Fb _(fun b len x K=>K x)Index).
intros r I b k Seg x;exact(RowWords r(in_or_app _ _ _(or_introl I))b k x Seg).
Qed.
Theorem YhUW input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YcB s bs ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcB t bs.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align R0 Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfph input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(YhUU input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(Yov s g bs En R0))as Rm.
apply(Yov z t bs Exit).
exact(YhUV start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)(Yov m a bs After Rm)Alloc).
Qed.
End Qc5m.
Module Qc5n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QavK Qbok QaD Qb9 Q3o Qev Qc5m Qas QeN QZ QT QU Qb3 Qan Qaa Qah Qgo Qb83 Qht Qb84 Qb6r Qbol QQ QHT Qc1 QSq Qac Qai QbO ProtectedGlobal QJ QaU Qab Q5t QfO QY QaJ Qau QG Qae Qc5i.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Theorem YhUX input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x index_body en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->aligned 3 buf ->YbA en msg ->YcB en bs ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcB t bs.
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable R0 Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx.
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(Inv:=fun u=>Tables u/\YbA u msg/\YcB u bs).
assert(Transfer:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(Tu&Su&Ru);exact(conj(Frame u v E Tu)(conj(YmU u v msg E Su)(Yov u v bs E Ru))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
refine(proj2(proj2(Transfer(Yj t)t(eq_sym(Id t))_))).
refine(YeDF en buf Inv Me _ _ t ret KB(Transfer en _(Id en)(conj Init(conj Stable R0)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as(Ta' &Sa&Ra).
destruct(Yeyw a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb&Fd&Words).
split;[exact Tb|split;[exact(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev)|]].
destruct(proj1 Ta')as(h&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
assert(Own:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro k';refine(ProtectedGlobal.globals_check_sound k' _(Yuj k' 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
refine(YhUN a b bs h h os(fs++ws)owns(fun c len=>w2n c+len<=w2n buf \/w2n buf+64<=w2n c)H _(N.le_refl _)ltac:(lia)Dom Byte Block _(or_introl Low)_ _ Ra).
+unfold Yn;now rewrite G.
+now rewrite app_assoc.
+intros r Ir c len Seg;apply or_comm;exact(proj2(proj1 Gr r ltac:(apply in_or_app;left;apply in_or_app;auto))buf 64 c len Own Seg).
+intros c len y Sep C;unfold YD in C;apply Words;lia.
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out a _ D Root OA), <-(YiY input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yq7 false)a)in Reach.
pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as(Ta' &Sa&Ra).
destruct(Yh0G input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))as(Tb&Sb).
exact(conj Tb(conj Sb(YhUW input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ra Ev ltac:(lia)))).
Qed.
End Qc5n.
Module Qc5o.
Import Qc5Y QnJ QvS QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7I QaR QQ QG QY Qab Qac QT QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD Qas Qb3 QbU QeN Qcv QfA SiteTracker QJ.
Import alignment.
Import Qc4X QzC Qht Qb6r Qboj QTG QauY Qev Qc1 Qan Qai.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a Qf0 QzC QaT.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QBZ QKV Qat Qau.
Import Qc4s Qc4t Qyq QCP QvS Qb6r QaR Qlq.
  Import Qc5R QH9 Qc5Z QuJ Qaz.
Import QuN Qbog QB0 Qc5b Qc5g Qc5h QBD Qr5.
  Import Qc40 Qgo Qc5j Qc5n Qc5i Qaza Q7I.
  Theorem YhUY input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->YbF u msg in let Carry:=fun u=>Yjo b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor -> (forall p k,sources p k ->w2n slab<=w2n p/\ w2n p+k<=w2n slab+len0) -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->evaluate(Ybb,b)=(None,final) ->exists mid,reached Ybb b Ybf mid/\(Inv mid/\(YcB b bs ->YcB mid bs) /\WarmAt mid/\Carry mid/\YjN b mid tx/\(YvI b bs ->YvI mid bs) /\YnK b bs bo arr tx buf lo mid/\(forall a,YD tx 72 a ->memory mid a=memory b a)) /\ (Ypx mid ->Yj final=Yj mid) /\exists last ret,evaluate(Ybf,mid)=(Some(panSem.Return ret),last) /\Yj final=Yj last/\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
destruct Ord as(OrdA&OrdB);pose proof(conj OrdA OrdB:Yaj bs tx)as Ord.
assert(K88:88<=w2n(YE bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YE bs)<=w2n bo)by lia.
assert(Move:forall u v,Yj v=Yj u ->Carry u ->Carry v).
{ intros u v E;exact(Yh2n u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YE bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(YhTO input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcB b bs ->YcB u bs) /\WarmAt u/\Carry u/\YjN b u tx/\(YvI b bs ->YvI u bs) /\YnK b bs bo arr tx buf lo u/\(forall a,YD tx 72 a ->memory u a=memory b a))D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YQ7 b tx)(conj(fun H=>H)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))Run).
- intros u v E(Link&Mu0&Src&Snap&Emp& (C1&C2&C3&C4) &C5);split;[intro R;exact(Yov u v bs E(Link R))|];split;[intros Eq Fit;change(YbF(Yj v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YER b u v tx E Snap)|];split;[intros EB;exact(YhSE u v bs E(Emp EB))|];split;[split;[exact(YKS u v bs tx buf arr E C1)|split;[exact(YqR u v bs _ E C2)|split]]|].
+intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link&Mu0&Src&Snap&Emp& (Cu&C2&C3&C4) &C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X&_&Ru&_) &_) &Ret&_);destruct Iz as(((Y&_&Rz&_) &_) &_).
destruct Tx as(X0&_&R0&_).
pose proof(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(YhUO start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build(reached_trans _ _ _ _ _ _ Xr At)Ex Msg(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h&r&Ptr&Row&Field&W&Read).
destruct(YeZH x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(YhU5 start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(YhU9 start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer&Em) &P1&T1).
destruct(YhU1 start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2&Wz&Bz).
split;[exact(YhUE start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YIT b u z _ _ tx Snap Ex Outer)|].
split;[intros EB;exact(Em(Emp EB))|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhSz start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj u))Ybm=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj u))YaF=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(Yf02(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as(_&Xb&Xp&IndexCov&_).
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(Yf02(Yj fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0&_&R0&_).
pose proof(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YKS(Yj caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(Yov fin _ bs(Id fin)).
exact(YhUX input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align(YmU(Yj caller)u msg eq_refl Sc) (Yov(Yj caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1&_&R1&_).
destruct(YhU2 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2&Wf&Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(YbF fin msg);exact(YhU7 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YmU(Yj caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU&SpanU&SepU&_).
exact(YhUL input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov(conj RegU(conj SpanU(conj SepU(conj eq_refl(YCR u u eq_refl)))))Align(YmU(Yj caller)u msg eq_refl Sc)(YqR(Yj caller)u bs _ eq_refl C2)K88 KBo24 BoArr128 ArrBuf Above(Move(Yj caller)u eq_refl Src)Ev Ct). }
enough(PT:(YPh u fin tx/\(YvI u bs ->YvI fin bs)) /\Yjp(Yj fin)bs tx buf arr/\(forall a,YD tx 72 a ->memory fin a=memory(Yj caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YER b fin _ tx(Id fin)).
exact(YIT b u fin _ _ tx(YER b(Yj caller)u tx eq_refl Snap)Ev Outer). }
split;[intros EB;exact(YhSE fin _ bs(Id fin)(Em(YhSE _ u bs eq_refl(Emp EB))))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YKS fin(Yj fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q)))) (YhUB input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YmU(Yj caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(YhU0 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2&Wf&Bf).
split.
{ intro Rb0.
pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X&_&T&_) &_) &_).
pose proof(Yf02(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
apply(Yov fin _ bs(Id fin)).
exact(YhUQ u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(Yov(Yj caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(YbF fin msg).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(Yf02(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(Yf02(Yj fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(YhU6 input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(Move(Yj caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YhUM u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su(YqR(Yj caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YPh u fin tx/\(YvI u bs ->YvI fin bs)) /\Yjp(Yj fin)bs tx buf arr/\(forall a,YD tx 72 a ->memory fin a=memory(Yj caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YER b fin _ tx(Id fin)).
exact(YIT b u fin _ _ tx(YER b(Yj caller)u tx eq_refl Snap)Ev Outer). }
split;[intros EB;exact(YhSE fin _ bs(Id fin)(Em(YhSE _ u bs eq_refl(Emp EB))))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(Yf02(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(Yf02(Yj fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YKS(Yj caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YKS fin(Yj fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q)))) (YhUA input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.
Theorem YhUZ input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):let Carry:=fun u=>Yjo b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor -> (forall p k,sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YbF b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->evaluate(Ybb,b)=(None,final) ->exists mid,reached Ybb b Ybf mid/\(Inv mid/\(YcB b bs ->YcB mid bs) /\YbF mid msg/\Carry mid/\YjN b mid tx/\(YvI b bs ->YvI mid bs) /\YnK b bs bo arr tx buf lo mid/\(forall a,YD tx 72 a ->memory mid a=memory b a)) /\ (Ypx mid ->Yj final=Yj mid) /\exists last ret,evaluate(Ybf,mid)=(Some(panSem.Return ret),last) /\Yj final=Yj last/\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h&os&fs&ws&_&_&_&_&HT&_).
intros p l S;destruct(Inside p l S);lia. }
destruct(YhUY input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed Run)as(mid&Site& (At&Link&Order&Rest) &End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qc5o.
Module Qc5p.
Import Qt5 Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qkv Qat Qbi Qa0 Qau QfS QaJ QaT Qa9 QN QT QJ QaQ QaR QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QeR Qab QJ QaJ QN Qau.
Open Scope N_scope.
Import Qbi Qbm Qa0 Qa9 QaR Qa6 Qy0 Qag QlC QMF QzS.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import QMF ProtectedGlobal Qb6u.
Import panLang.
Import QaQ Qb6v QEZ Qc54 QeN Qas QMF Qc55 Qc5A Qc5G QbpG.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qr3 Qc5H QaR.
  Import Qc5S Qc5U Qc5W Qc5V QlC QbpF Qyq QbpE QbpC.
Import Qwm QeR Qc40.
  Definition YX4 {F}(s:state 64 F)bs tx sources:=exists h os fs,List.Forall2(YaU s bs)block_rows os/\ List.Forall2(YaU s tx)tx_rows fs/\ (forall r,List.In r(os++fs) ->Ybl s h r) /\ (forall r,List.In r(os++fs) ->Yau(Yc9 sources)r) /\YvI s bs.
Lemma YhUa {F}(s:state 64 F)bs tx sources:YX4 s bs tx sources ->YvI s bs.
Proof. intros(_&_&_&_&_&_&_&E);exact E. Qed.
Lemma YhUb {F}(s:state 64 F)bs tx sources h os fs:YX4 s bs tx sources ->List.Forall2(YaU s bs)block_rows os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s h r) ->forall r,List.In r(os++fs) ->Yau(Yc9 sources)r.
Proof.
intros(h0&os0&fs0&B&T&R&Apart&_)Bl Tr Ready.
assert(Eo:os0=os)by(exact(YtW s h0 h bs _ _ _ B Bl(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(YtW s h0 h tx _ _ _ T Tr(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
now subst os0 fs0.
Qed.
Lemma YhUc {F}(s t:state 64 F)bs tx sources h os fs:YX4 s bs tx sources ->List.Forall2(YaU s bs)block_rows os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s h r) ->w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->Ycf(YQ5 bs tx(os++fs))s t ->YX4 t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(Y6r s t bs _ _ 72 D LB Yh12(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(Y6r s t tx _ _ 72 D LT YDh(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(Yh13 s t h h bs tx _ D Byte(N.le_refl _)Keep R).
- split;[exact(YhUb s bs tx sources h os fs St B T R)|].
refine(YhSF s t bs _ 72 os h B(fun r I=>R r(in_or_app _ _ _(or_introl I)))LB ltac:(lia) (or_introl(conj eq_refl eq_refl))_ Keep(YhUa s bs tx sources St)).
intros q I _ _;right;right;exists q;split;[apply in_or_app;now left|left;split;reflexivity].
Qed.
Lemma YhUd {F}(s t:state 64 F)bs tx msg fence first owns X sources:Y7 s bs tx msg fence first owns ->Yj7 s bs tx msg owns X ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->YX4 s bs tx sources ->YX4 t bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&B&T&MF&Fst&Limit&_&_&Bl&Tr&W&Group&_)Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(YhUc s t bs tx sources h os fs St Bo Tr(fun r I=>proj1(proj1 Group r(Incl r I)))_ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:Yi1 bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r&I&S)]].
- left;unfold YD in*;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p&k&A&L);exact(Keep p k a A L).
Qed.
Import QRV.
Lemma YhUe {F}(s t:state 64 F)bs tx sources:Yj t=Yj s ->YX4 s bs tx sources ->YX4 t bs tx sources.
Proof.
intros Frame(h&os&fs&B&T&R&Apart&Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(YaU(Yj t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(YaU(Yj t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(Yv5 s t h r Frame(R r I)).
- exact(conj Apart(YhSE s t bs Frame Em)).
Qed.
Lemma YhUf {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)sources:Y7 s bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) ->YvI s bs ->YX4 s bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&_&_&_&_&_&_&_&Bl&Tr&_&Group&_)Em.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|exact Em];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End Qc5p.
Module Qc5q.
Import Qbpk QF5 QSi QnJ Qc4x Qboq QB8 Qc4w QuN Qt5 Qya Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qkv Qat Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU Qaa QiN QQ Qab QJ QN Qau.
Open Scope N_scope.
Import Qa9 Qa6 Qy0 Qag QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import Qb3 QaD ProtectedGlobal Qaa QzC Qht Qb6u.
Import panLang.
Import QaQ Qb6v QG QEZ Qc54 Qlq QzC Qht QeN Qas Qc55 QvS Qc5A Qc5G QbpG.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qr3 Qc5F Qtz Qc5H Qyq QbpC Qlq.
  Import Qc5S QH9 Qc5T Qc5U QuJ Qaz QvS.
  Import Qc5p Qc5W.
Theorem YhUg(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N):let Carry:=fun X u=>Yhf u hp sources X/\Yll u bs bo buf(Yc9 sources) /\YX4 u bs tx sources/\(YbF scan msg ->YlA u msg) /\Yh2I scan u bs pl msg X/\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(YhTo initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R&P&St&Hdr&Payload& (Q&Rw&Wy&W24) &Tx);split;[exact(YTC u v hp sources X E R)|split;[exact(YWN u v bs bo buf _ E P)|split;[exact(YhUe u v bs tx sources E St)|]]].
split;[intro Seed;exact(Yh4f u v msg E(Hdr Seed))|split;[exact(Yh2K scan u v bs pl msg X E Payload)|split]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKS u v bs tx buf arr E Q)|split;[exact(YqR u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name(R&P&St&Hdr&Payload& (Q&Rw&Wy&W24) &Tx);split;[exact(YgI3 u v hp sources X R D B W)|split].
+refine(YhTS u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+split;[exact(YhUd u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)|].
split;[intro Seed;exact(Yh4i u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(Yh2L scan u v bs pl msg tx buf arr owns X Order D B W Work Payload)|]].
split;[|intros a Ca;rewrite(YhU4 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf0I u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhU3 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YD in G.
rewrite(W _ _ y Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&RowsI&_) &_) &_).
apply(YhTn initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
End Qc5q.
Module Qc5r.
Import Qbpk Qb7s QU QF5 QSi QnJ QasG Qboq QB8 QuN Qt5 Qah Qev Qaw Qai Qya Qc59.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qkv QcC QcF Qat Qbi QbO Qau QfS Qae QaJ QaD QaT Qa9 QU QY QQ QN QT Qaf QJ QZ QaQ Qb5 QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QiN QQ QbO Qab QJ QaJ QN Qau Qae.
Open Scope N_scope.
Import Qbi Qbm Qa9 Qa6 Qy0 Qag QlC QzS QG.
Local Abbreviation YhH:=(YhT true).
Example storage_alloc_globals:keeps_key(strlit "bs")YdE YhH=true/\keeps_key(strlit "ts")YBV YhH=true.
Proof. split;reflexivity. Qed.
Import Qb3 QaD ProtectedGlobal Qaa QzC Qht Qb6u.
Import panLang.
Import QaQ Qb6v QG QEZ Qc54 Qlq QzC Qht QeN Qas Qc55 QvS Qc5A Qc5G QbpG QaU Qb7s.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import Qr3 Qtz Qc5H Qlq.
  Import Qc5S Qc5U Qc5W Qc5V QH9 QuJ Qaz QlC QbpF Qyq QayT QbpE QhN QqA QbpC.
  Import Qc5p Qc5q.
Theorem YhUh input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\YX4 u bs tx sources/\(YbF scan msg ->YlA u msg) /\Yh2I scan u bs pl msg X/\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) -> (forall s X,reached Ybf scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Yc3 s bs tx buf arr msg owns X ->Yh2I scan s bs pl msg X ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh2I scan t bs pl msg(Ygb s t X)) ->evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YhUg start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Rows&G&St&Hdr&Cache& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybm=Some(ValWord buf))by(rewrite(YNy sys s _(YN _ _(proj1 M)_ _ Sys)(reached_trans _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh16 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yds(YE bs)arr).
set(extra:=fun b len=>(Yc9 sources b len \/YQ5 bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaU s bs)(block_rows++[YaL])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybl s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yif s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Yba s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yl s bs 72=Word(Yo r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yds;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yds;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold Yds;lia. }
destruct(Yh18 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia))as((Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgI4 s t hp0 sources X(Ygb s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh0x t bs bo buf extra(Yc9 sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh14 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YD,Yds;lia. }
assert(WyT:forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YD in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YD tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycf(YQ5 bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVS t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygb s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaU t bs)block_rows os0).
{ apply(Y6r s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh12);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybl t hpt r).
{ intros r I;apply(Yh13 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye3 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtW t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Yba t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl t bs 72=Word(Yo r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(StT:YX4 t bs tx sources).
{ refine(YhUc s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbF scan msg ->YlA t msg).
{ intro Seed.
refine(Yh20 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh4h s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
exact(conj(conj(ex_intro _(Ygb s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E)(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT)))))))))StableT)(conj(YtY baseline s t tx wanted Obs Observed)(YIT scan s t _ _ tx Snap E Outer))).
Qed.
End Qc5r.
Module Qc5s.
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
Import Qr5 QlC Qau Qaa Qat QaQ QT QJ Qab QdO QavI Qef.
Open Scope N_scope.
Import QaT Qas QeN Qa9 Qc40 QaR QdB Qwm Qaa QlC QVy.
Theorem YhUi {F}(s t:state 64 F)bs tx msg fence first owns packet bytes:Y7 s bs tx msg fence first owns ->owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->Yb7 s tx ->YvI s bs ->Yb7 t tx/\YvI t bs.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)Own Len Msg Keep Fields Empty.
pose proof(Bounds packet bytes Own)as(_&_&End);pose proof(w2n_lt h).
set(K:=fun b n=>YU packet bytes b n).
assert(Kept:Ycf K s t).
{ intros b n a S C;apply Keep;intros i Li E;subst a;unfold YD in C.
rewrite Yq in C by lia;unfold K,YU in S;lia. }
split.
- apply(Yic s t tx Fields).
intros spec I;exact(YhSB s t K tx 72 _ Kept ltac:(right;lia)(YDh spec I)ltac:(lia)).
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix&tail&B&_& ->).
assert(Incl:forall q,List.In q prefix ->List.In q(((prefix++tail)++fs)++ws)).
{ intros q I;apply in_or_app;left;apply in_or_app;left;apply in_or_app;now left. }
refine(YhSF s t bs K 80 prefix h B(fun r I=>proj1(proj1 Group r(Incl r I)))ltac:(lia)ltac:(lia)ltac:(right;lia)_ Kept Empty).
intros q I _ _;exact(proj2(proj1 Group q(Incl q I))packet bytes _ _ Own(or_introl(conj eq_refl eq_refl))).
Qed.
End Qc5s.
Module Qc5t.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Open Scope N_scope.
Import alignment.
Import Qat QeX QfS Qae QaT Qa9 QT QJ QaQ QaR QiN QdO QoW Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ Qae.
Open Scope N_scope.
Import Qa9 QaR QlO QCf QVJ Qbv QeX QU1 QUE QH0 Qk3.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:=YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>Y9y s hp dir parts records zones(w2n fence) /\ forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Import Qb8N Qlq.
  Theorem YhUj {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(h0:word 64):Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->Yn s h0 ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->w2n msg+176<=w2n(load_table(memory s)msg 152) ->w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence(w2n h0-w2n fence)).
Proof.
intros Tables Own Gap H0(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)A K.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tx&Fence&After&Top&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H,H0;rewrite H in Ptr;injection Ptr as<-;rewrite H in H0;injection H0 as E0;subst h0.
set(more:=YeZ6 parts fence(w2n hp-w2n fence)).
destruct(YenW s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D&Slab).
assert(Ret:forall p len,YcP parts records zones p len ->YcP more records zones p len).
{ intros p len R;exact(YeZB _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[apply(YenX _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|]|exact Slab].
exact(YenY s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End Qc5t.
Module Qc5u.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qat QeX QfS Qae QBX QaT Qa9 QT QJ QZ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ Qae.
Open Scope N_scope.
Import Qa9 QaR QlO QCf Qbv QeX QdO QBX.
Import Qb8O Qc5t Qlq.
  Theorem YhUk {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(h0:word 64):Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->Yn s h0 ->YFP s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl s dir 24=Word(n2w 0) ->w2n msg+176<=w2n(load_table(memory s)msg 152) ->w2n(load_table(memory s)msg 152)+88<=w2n(load_table(memory s)msg 160) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ parts records zones=>YcP parts records zones fence(w2n h0-w2n fence)).
Proof.
intros Tables Own Gap H0 Catalog Count.
exact(YhUj s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns h0 Tables Own Gap H0(YezW s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End Qc5u.
Module Qc5v.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG FrameIterationWork Qap Qby QaD Qab.
Import QJ QaJ.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qas QeG.
Import ProtectedGlobal.
Import Qb5r Qb5o Qbp Qa3 QaP QaH FrameIterationWork.
Import panLang.
Import QT QN Qgk QaH QJ Qa3 QaP Qab QaD.
Import Qap FrameIterationWork Qbc.
Import Qa2.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs.
Import FrameIterationWork QeG Qa3.
Import Qab Qkz Qb63 Qb64 Qb62.
Import Base.
Import panSem.
Import QeR QaQ Qas QaD Qve Qau QeN Qat Qa9 Qab QN QT QJ QaJ.
Import panProps.
Import QaT Qau Qa0.
Import list.
Import pan_commonProps.
Import QeR.
Import lemmas.
Import alignment.
Import Qau Qat QaQ QdO QavI Qef Qa0 Qbi QaT Qbm QaJ QeN QaD.
Import Qaww SiteTracker.
Import Qb86 Q0l Qa9 Qas Qbe QT Qap QN Qa7 Qum Qbc QbM Qab.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import ProtectedGlobal Qww QJ.
Import Qb66 Qr3 Qk2 Qlc.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN Qbc QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf Qbm QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import QaD.
Import QiN QTA QaQ Qve QeR QjJ QCJ QRY Qby Qbi Qa9 Qat QaJ QT QN Qha Qab QaT Qa0 QJ Qau Qef.
Import SiteTracker.
Import Permutation.
Import QiN QaQ.
Import QbqK.
Import Qb6I QqA Qve QeR Qr3 Qat.
  Theorem YhUl {F}(live t:state 64 F)bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources(hq:word 64)(old2 fresh2 warm2:list table_instance)(owns2:word 64->N->Prop):Yhe live bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live -> (forall row,List.In row sources ->Yaw row=32 ->Yau(YIv(YS bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row) ->List.Forall2(YaU t bs)(block_rows++[YaL])old2 ->List.Forall2(YaU t tx)tx_rows fresh2 ->List.Forall2(YaU t msg)message_access_rows warm2 ->Ydn t hq owns2((old2++fresh2)++warm2) ->forall r,List.In r((old2++fresh2)++warm2) ->Yau(Yc9 sources)r.
Proof.
intros Lay Mem Dom Byte Sep Bl2 Tr2 Wa2 G2 r I.
destruct Lay as(_&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&G&_).
pose proof(Yeuy live t Mem Dom _ _ _ Bl)as BlT.
pose proof(Yeuy live t Mem Dom _ _ _ Tr)as TrT.
pose proof(Yeuy live t Mem Dom _ _ _ Wa)as WaT.
pose proof(Yev0 live t Mem Dom Byte _ _ _ G)as GT.
assert(Eo:old2=old).
{ apply(Yif t hq hp bs _ _ _ Bl2 BlT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yif t hq hp tx _ _ _ Tr2 TrT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(Yif t hq hp msg _ _ _ Wa2 WaT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
intros b k c m(q&Iq&W&Sq)Sr.
pose proof(Sep q Iq W c m b k(or_intror(ex_intro _ r(conj I Sr)))Sq)as Ap.
unfold YU in*;lia.
Qed.
End Qc5v.
Module Qc5w.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG FrameIterationWork Qap Qae Qby QaD Qab.
Import QJ QaR.
Open Scope N_scope.
Import RegisteredStackPhrase.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qas QeG.
Import ProtectedGlobal.
Import Qb5r Qb5o Qbp Qa3 QaP QaH FrameIterationWork.
Import panLang.
Import QT QN Qgk QaH QJ Qa3 QaP Qab QaD.
Import Qap FrameIterationWork Qbc.
Import Qae Qa2.
Import finite_map alist.
Import extra.
Import QN QT QJ.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs.
Import FrameIterationWork QeG Qa3.
Import Qab Qkz Qb63 Qb64 Qb62.
Import Base.
Import panSem.
Import Qbh QeR QaQ Qas QaD Qve Qae QeN Qat Qa9 Qab QN QT QJ QaR.
Import panProps.
Import QaT QaR.
Import list.
Import pan_commonProps.
Import QeR.
Import lemmas.
Import alignment.
Import Qae Qat QaQ QdO QavI Qef QaR QaT QeN QaD.
Import Qaww SiteTracker.
Import Qb86 Q0l Qa9 Qbh Qas Qbe QT Qap QN Qa7 Qum Qbc QbM Qab.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import ProtectedGlobal Qww QJ.
Import Qb66 Qr3 Qk2 Qlc.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN Qbc QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 Qap QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import QaD QaR.
Import QiN QTA QaQ Qve QeR QjJ QCJ QRY Qby Qa9 Qat Qbh QT QN Qha Qab QaT QJ Qae Qef.
Import SiteTracker.
Import Permutation.
Import QiN QaQ.
Import QbqK.
Import Qve QeR Qat.
Import Qc5v QUn QaR Qr3 Qae.
  Lemma YhUm {F}(s:state 64 F)hp0 sources(Y:word 64->N->Prop):Yhf s hp0 sources Y ->Yn s hp0 ->forall b len,Yc9 sources b len ->88<=w2n b/\24<=len/\forall hp,Yn s hp ->w2n b+len<=w2n hp.
Proof.
intros Rows H b len(r&I&W&S);destruct(Rows r I W)as((Base&Wd&Wide&Live) &_).
destruct(YcE s hp0 _ _ _ _ Live Base Wide b len S)as(L&Sz&E).
split;[exact L|split;[exact Sz|intros hp Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;exact E]].
Qed.
  Theorem YhUn {F}(live t:state 64 F)bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources hp0(Y:word 64->N->Prop)(owns:word 64->N->Prop):Y7 t bs tx msg fence first owns ->Yhe live bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live -> (forall row,List.In row sources ->Yaw row=32 ->Yau(YIv(YS bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row) ->Yhf t hp0 sources Y ->Yn t hp0 ->Y7 t bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n).
Proof.
intros Tables Lay Mem Dom Byte Sep Rows H0.
apply(Yf1J t bs tx msg fence first owns _ Tables);[|exact(YhUm t hp0 sources Y Rows H0)].
intros hq o f w Hq Bl Tr Wa G r I.
exact(YhUl live t bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources hq o f w owns Lay Mem Dom Byte Sep Bl Tr Wa G r I).
Qed.
End Qc5w.
Module Qc5x.
Import Base.
Import words.
Import panSem.
Import Qr3 QH0 Qa9 QaQ Qau Qat.
Open Scope N_scope.
Definition YhUo sources(packet:word 64):=forall b len,Yc9 sources b len ->YU b len packet 96.
Lemma YhUp {F}(s:state 64 F)hp sources X packet:Yhf s hp sources X -> (forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) ->YhUo sources packet.
Proof.
intros Rows Above b len(r&Member&Width&Seg);right.
pose proof(Ymk s hp r b len(proj1(Rows r Member Width))Seg).
specialize(Above r Member Width);lia.
Qed.
End Qc5x.
Module Qc5y.
Import Base.
Import words.
Import panSem.
Import Qr3 Qa9 QaQ Qae Qat.
Open Scope N_scope.
Import Base Classical.
Import Qb7t QdO QaT Qae QaQ Qa9 Qat.
Import finite_map.
Import Qae Qat Qab QT QJ Qc5x Qb7t Qb7v Qr3.
  Lemma YhUq {F}(s:state 64 F)hp sources(Y:word 64->N->Prop)(dir buf packet:word 64):Yhf s hp sources Y ->Yn s hp ->YhUo sources packet -> (forall r,List.In r sources ->Yaw r=32 ->w2n buf<=w2n(Yo r)) ->Yhf s hp sources(YSQ s dir buf packet).
Proof.
intros Rows H Apart Low row I W;destruct(Rows row I W)as(Ready&_);split;[exact Ready|].
intros b len Seg;left.
exact(Yeye s hp dir buf packet row b len H Ready(Low row I W)Seg(Apart b len(ex_intro _ row(conj I(conj W Seg))))).
Qed.
  Lemma YhUr sources(tx buf:word 64): (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) ->w2n buf+64<=w2n tx ->forall r,List.In r sources ->Yaw r=32 ->w2n buf<=w2n(Yo r).
Proof. intros Floor Order r I _;specialize(Floor r I);lia. Qed.
End Qc5y.
Module Qc5z.
Import Base.
Import words.
Import panSem.
Import Qr3 QH0 Qa9 QaQ Qae Qau Qat.
Open Scope N_scope.
Import Base Classical.
Import QH0 QdO QaT Qae QaQ Qau Qa9 Qat.
Import finite_map.
Import Qae Qat Qau QlC Qab QT QJ Qc5x Qb7v Qr3.
Import finite_map.
Import Qc5y QMz Qau QlC Qaa.
  Theorem YhUs {F}(tailfin before:state 64 F)hp0 sources(Y:word 64->N->Prop)(dir buf packet tx:word 64):Yhf tailfin hp0 sources Y ->Yn tailfin hp0 -> (forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) ->w2n buf+64<=w2n tx ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k Ysi ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->Yhf before hp0 sources(YSQ before dir buf packet).
Proof.
intros Rows Hp Above Floor Order Dom Byte Keep Keys.
pose proof(YhUp tailfin hp0 sources Y packet Rows Above)as Apart.
assert(Seg:Yhf tailfin hp0 sources(Yc9 sources)).
{ intros row I W;destruct(Rows row I W)as(R&_);split;[exact R|intros b len S;exists row;auto]. }
assert(Kept:Ycf(Yc9 sources)tailfin before).
{ intros b len a(row&I&W&S)(Lo&Hi);apply Keep;intros i Li E.
pose proof(Apart b len(ex_intro _ row(conj I(conj W S))))as Ap.
pose proof(Ymk tailfin hp0 row b len(proj1(Rows row I W))S)as St.
pose proof(Above row I W)as Ab;pose proof(w2n_lt(Yo row))as Wt.
subst a;rewrite Yq in Lo,Hi by lia;unfold YU in Ap;lia. }
assert(HpB:Yn before hp0)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact Hp).
exact(YhUq before hp0 sources _ dir buf packet(YgI4 tailfin before hp0 sources _ _ Seg Dom Byte(fun b len X=>X)Kept)HpB Apart(YhUr sources tx buf Floor Order)).
Qed.
End Qc5z.
