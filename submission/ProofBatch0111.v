From Candidate Require Import ProofBatch0056 ProofBatch0099 ProofBatch0080 ProofBatch0110 ProofBatch0096 ProofBatch0103 ProofBatch0093 ProofBatch0095 ProofBatch0098 ProofBatch0109 ProofBatch0100 ProofBatch0090 ProofBatch0062 ProofBatch0054 ProofBatch0000 ProofBatch0067 ProofBatch0034 ProofBatch0014 ProofBatch0023 ProofBatch0036 ProofBatch0083 ProofBatch0081 ProofBatch0035 ProofBatch0058 ProofBatch0021 ProofBatch0004 ProofBatch0024 ProofBatch0039 ProofBatch0057 ProofBatch0007 ProofBatch0047 ProofBatch0002 ProofBatch0013 ProofBatch0076 ProofBatch0003 ProofBatch0097 ProofBatch0085 ProofBatch0012 ProofBatch0077 ProofBatch0066 ProofBatch0092 ProofBatch0055 ProofBatch0084 ProofBatch0086 ProofBatch0006 ProofBatch0018 ProofBatch0022 ProofBatch0045 ProofBatch0044 ProofBatch0102 ProofBatch0106 ProofBatch0043 ProofBatch0104 ProofBatch0073 ProofBatch0032 ProofBatch0108 ProofBatch0094 ProofBatch0011 ProofBatch0001 ProofBatch0107 ProofBatch0105 ProofBatch0063 ProofBatch0082 ProofBatch0009 ProofBatch0038 ProofBatch0041 ProofBatch0040 ProofBatch0091 ProofBatch0046 ProofBatch0089 ProofBatch0074 ProofBatch0019 ProofBatch0069 ProofBatch0025 ProofBatch0010 ProofBatch0053 ProofBatch0070 ProofBatch0101 ProofBatch0065 ProofBatch0051 ProofBatch0049 ProofBatch0060 ProofBatch0059 ProofBatch0078 ProofBatch0064 ProofBatch0026 ProofBatch0087 ProofBatch0088 ProofBatch0071 ProofBatch0020 ProofBatch0029 ProofBatch0061 ProofBatch0068 ProofBatch0037 ProofBatch0042 ProofBatch0031 ProofBatch0005 ProofBatch0052 ProofBatch0028 ProofBatch0050 ProofBatch0075 ProofBatch0072 ProofBatch0079.
From InitE.InitE Require Parameters SourceSemantics.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
Module Qc1y.
Import QnM.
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
Import Qbe9 Qb8m Qc1f QNA QbnE QbU8 QbWw Q18 QbeJ QbUN Qc1v QbeH Qc1w Q9A Qbca Qc1x QO0 QbeG QA1 QbyM QbgK QbgS QbgI QbgW Qbya QbZA QE5 Qbe6 QqS QJA Qas QT Qb1 Qan QaF QbJ QaG Qft Qzs QaE QbP QoL Qbo QmL QQ QaH Qbc Qac Qai Qct QJ QaU Qab Qaj QY QN QG QdU Qaz QdZ Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhOO cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->Y5w start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s -> (exists e c,Ya9 t e c) ->YIh t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs Post.
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhNz s t op Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhOJ s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(YjX input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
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
pose proof(YhIl s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as JointPre.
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
destruct(YhOM pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as(entry&final&child&cr&cm&out&SiteF&Body&Back&Ev&Cur&Fc&LowC&GapC&PlacedC&Ptr&Mode).
pose proof(reached_trans _ _ _ _ _ _ Here SiteF)as RootF.
destruct(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D RootF(or_introl eq_refl))as(empty&Empty).
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ SiteF))as TimeF.
rewrite Body in TimeF;cbn[snd]in TimeF.
destruct(YhON input ctxt s0 k lower entry final child cr out cm D M RootF(ex_intro _ empty Empty)Ev Cur Fc GapC LowC Ptr Mode U P TimeF Body PlacedC)as(V&C0&B).
destruct Post as(e&c&S0).
pose proof(YrO t mid e c(eq_sym(eq_trans(End value Ret)Out))S0)as S1.
pose proof S1 as(A1&C1&_).
unfold YF in V,A1;rewrite(f_equal snd Back:globals mid=globals final),V in A1;injection A1 as<-.
rewrite(f_equal snd Back:globals mid=globals final),C0 in C1;injection C1 as<-.
exists child,cr;exact(conj Fc(conj GapC(conj S1(Yem final mid child Back B)))).
Qed.
End Qc1y.
Module Qc1z.
Import QnM.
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
Import QCm QmW QbcU QBv QXZ Qbz5 Qbz6 Qb8m Qbz8 QbWw QbcG Q9A QO0 QbdE Qbgd QbgI QEF QE5 QbWs Qbdr QLV Qas QT Qkq Qb1 Qan QaF QbQ Qap QaG Qft Qzs QaE QaV QoL Q6b QmL QaM QQ QaH Qbc Qac Qai QJ Qab QY QN QG Qaz Qa7 Qdl Q18 Qbu QbJ Qbo QA1 Qup Qbze Qbzf QdZ QbU8 QbnE Qiq Qbya QbyO QJA Qc1g Qc1f.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOP(head:S)cell dir floor packet stop(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE s ev rec ->YcA bs tx msg fence first s ev ->Yqc s ev rec -> (exists tail root stack,YaC s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjM(YEp second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->reached(creation_body second)h Yby en ->Y47 u en mid y r ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YCU s pre ev rec ->Yfn bs tx msg fence first pre ->Q pre ->evaluate(Yby,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgjG en mid ev bs tx msg fence first o ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->YIh y.
Theorem YhOQ cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybe start pl ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YhOP head cell dir floor packet stop start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YIh t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP PL FL O BA FB Nib Gs Next.
pose proof Old as(Target0&Marks&_).
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhNz s t op Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(YhJb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Catalog:forall pre result,evaluate(creation_prefix second,h)=(result,pre) ->YaX result ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Body Fl0.
destruct(YkK s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.YdI in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(YhKR s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys s lower h pre false second result ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Body Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)SP Nib(YjX input ctxt s0 k sys _ head D Root Path)PL FL O BA FB Gs). }
destruct(YRt h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&_).
pose proof(YhIl s y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as Jy.
exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))). }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YBE _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yj pre=Yj en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yox bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj y=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgYZ en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
pose proof(YhIl s pre bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Live)as J.
apply(Ydcw pre y Y);exists ev,rec;exact(conj Fr(conj Sep(conj(proj1(proj1(proj2(proj1(proj1 Live)))))(proj1(proj2 Live))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkK s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.YdI in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhJa s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YRT _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Catalog pre None Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgjH en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qc1z.
Module Qc20.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QbcY QWa QXZ Qgu Qkq QGj Qbo Qfx Qab QaB QbfW Qblt QyV QHf QbZ1 QZ QsU QaO QaK Qcf Qam QbEF QQ Qf2 QvD QN QbEK Qa7 Qblv Qs6 QbEH QdU QbQ Qaj Qap QaG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition buffer_tail(s t:S)ev:=forall rec,YH ev ->YjK s ev rec ->YjK t ev rec.
Lemma YhOR(s t:S)ev:Yj t=Yj s ->buffer_tail s t ev.
Proof. intros Eq rec _;exact(Yt5 s t ev rec(f_equal Yx Eq)). Qed.
Lemma YhOS(s t u:S)ev:buffer_tail s t ev ->buffer_tail t u ev ->buffer_tail s u ev.
Proof. intros A B rec Fr H;exact(B rec Fr(A rec Fr H)). Qed.
Lemma YhOT(s t:S)ev stmt fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->buffer_tail s t ev.
Proof.
intros Check M Run Flow rec Fr Live;exact(Ytd stmt s t ev rec fuel r Check M Fr Live Run Flow).
Qed.
Lemma YhOU(s t:S)ev r:mapped s ->((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) ->buffer_tail s t ev \/YgYm s t r.
Proof.
intros M Flow Run.
destruct(YgYn _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s), (f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
assert(Check:Yeo(effect_function YcN 1)YfYc=true)by(vm_compute;reflexivity).
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(v& ->)];[exact I|reflexivity]).
exact(YhOS s u t ev(YhOR _ _ _ Eq) (YhOS u last t ev(YhOT _ _ ev _ 1 _ Check Mu Rej Fl) (YhOR _ _ _ Exit))).
Qed.
Lemma YhOV(u en mid t post last:S)ev r:mapped en ->YaX r ->Y47 u en mid t r ->Yj mid=Yj last ->buffer_tail post last ev ->buffer_tail post t ev.
Proof.
intros M Flow[(ex&_&Run&Exit)|(val&w&Run&Tail&Exit)]E A.
- exact(YhOS post last t ev A(YhOR _ _ _(eq_trans Exit E))).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in*.
assert(Mv:mapped v)by exact(YI _ _ _ _ Run M).
exact(YhOS post last t ev A(YhOS last v t ev(YhOR last v ev E) (YhOS v w t ev(YhOT _ _ ev _ 1 _ started_tail_checked Mv Tail Flow) (YhOR _ _ _ Exit)))).
Qed.
Local Example collision_shape:nonce_tail true=Seq(Ywf 184 "create_gas")(Seq YqQ YLr).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeU YqQ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhOW(s t:S)ev:evaluate(Ywf 184 "create_gas",s)=(None,t) ->buffer_tail s t ev.
Proof.
intros Run rec Fr X.
pose proof(proj1(proj1 X))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
pose proof Run as E;unfold Ywf in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ybc(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8[184] (YfP(strlit "ev")184) (Op asm.Add[Ybc(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)as(i&scalar& [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbT _ _ _ _ _ _ A V Run)))as Keep.
destruct X as((V0&C&B0&Stack) &Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yl t ev j=Yl s ev j).
{ intros j J;unfold Yl;apply Keep;intro Eq;apply YdI in Eq;cbn[List.In]in J;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(YjP s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold Yl;apply Keep;intro Eq;apply YdI in Eq;unfold Yn8 in J;change(dimword 64)with 18446744073709551616 in*;intuition lia.
Qed.
Theorem YhOX(s t:S)ev r:mapped s -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->buffer_tail s t ev.
Proof.
intros M Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Ywf 184 "create_gas",s)=(None,u) /\ evaluate(YqQ,u)=(None,v) /\evaluate(YLr,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaG(Ywf 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG YqQ _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YH2(Ywf 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2 _ _ u t ex(proj1(YI _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YI _ _ _ _ A M)as Mu.
refine(YhOS s u t ev(YhOW _ _ ev A)(YhOS u v t ev _ _)).
- intros rec Fr X;exact(YfRP u v ev rec Mu Fr X B).
- refine(YhOT v t ev _ 2 _ reject_push_effect(YI _ _ _ _ B Mu)C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End Qc20.
Module Qc21.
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
Import Qbcq QFf QWa Qbz0 QFY QbcI Q9A QbnH QHf Qas QU Qap Q7k QaE QQ Qac QJ Qab QY QN Qbcb QA1 Qbzk Qbz1 QbyZ QbZ1 Qblt QbEH Qbzl Qc20.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Theorem YhOY start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhKa s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\buffer_tail v last ev) \/YhKc s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&Cv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZd ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
split;[exact L|].
refine(YhOS v final last ev _(YhOR _ _ _ Exit)).
intros c F0 S0;refine(YfRN v final ev c F0 G D B _ S0).
intros x Free;apply W;intros j J;apply Free;cbn[Ykg List.In]in*;tauto.
- right;exists u,stop.
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YUd post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y2c start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJS v u ev Fr Move)Lv)as StoredU.
assert(Cu:Cat u).
{ exact(YhIj head v u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ M At)Cv(YhJS v u ev Fr Move)ltac:(now rewrite(proj1 Move))). }
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Cu(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End)))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc21.
Module Qc22.
Import Qc1 Qd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QI5 QCi QWa QbzA Qbl5 Qbl6 Qzv QyV QbzC QbzD QMm Q9A Qbgk Qdl QbZ QE5 QbWs Qas QZ QT QU Qb1 Qan QaF Qaa Qap QaE QQ Qba Qac Qai QJ Qab Qaj QY QaR QN Qkc Qc5 QG Qaz QA1 Qup Qbzp Qbzq Qbrs QdZ Qiq Qbzr QFc QHY QbD Qbv.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(cell dir:word 64)(floor:N)(packet limit:word 64).
Local Abbreviation Cat:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit).
Definition YhOZ(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Yad after ev/\Cat after/\ Yvr bs pl rows n bo arr tx log builder msg fence first after/\ Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaE after ev rec/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ You u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycp bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhOa input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YhKj s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb post last ev rec ca o ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->exists hit,YhOZ start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Ce&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End)L0 PL OutLog BA FL Nib OriginHead SP FB.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(YhKl s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead Ce)as(u&t&v&Cu&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YhJi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgjX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfr u t after bs tx msg fence first Keep(Ya0 t after _ _ _ _ _ E))as Pres.
assert(Commit:Cat t/\Yr0 u t bs tx msg).
{ refine(Yh5k input ctxt s0 k head u t bs pl rows n bo arr tx log buf cell dir floor packet limit msg fence first address addr v D M0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At))Cu _ PL Before After OutLog BA FL Order KeyU A Edit).
destruct StoredU as(_&_&items&_&_&_&_&_&_& (prior& (rn&State) &Fl)).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl]. }
destruct Commit as(Ct&Reads).
exists hit,u,after,stop,addr;split.
{ destruct(proj1(proj2 Lu))as(ptr&Name&Base&Len&Fit).
exists ptr;split.
- rewrite(f_equal globals E:globals after=globals t).
rewrite(Yggo u t guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ M At)) (or_intror(or_intror eq_refl))Edit(strlit "frame_mem_ptr")ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(KeepFields:forall i,i<=40 ->load_table(memory after)ev i=load_table(memory u)ev i).
{ intros i Small;unfold load_table;rewrite(f_equal memory E:memory after=memory t),High;[reflexivity|].
destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !KeepFields by lia;exact(conj Base(conj Len Fit)). }
split.
{ exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit t after E Ct). }
split.
{ exact(Y35 bs pl rows n bo arr tx log builder msg fence first t after E(YhKm s u t bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Gap Lu Tables St High(proj1(proj1(proj2 Ct)))Reads)). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yd0 t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeG t after ev rec Data St)|].
split;[exact(Yj6 start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Ygss s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QMm.YlR(Yj t)(Yj after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgX t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgB u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qc22.
Module Qc23.
Import Qc1 Qd4.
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
Import alignment.
Import QbfW Qbns Qbz4 QbdG Qbdm QXZ Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 Qbl5 Q18 QyV QbzE Qbgj Qdl QbnH QE5 Qas QZ QT QU Qaw Qhh Qb1 Qwr Qan QaF Qaa QbQ Qap QbJ QaG Qft QaE QaV QbFL QcB Qbo QQ Qba Qbu Qbc Qac Qai QJ Qab QY QN Qc5 QG Qaz Qih QA1 Qbza Qbzg Qbzh Qbzi Qbzk Qbzl Qbzn Qbzo Qbzp Qbzs QbyZ QdZ Qiq Qbzr Qbyb Qblt Qblv Qbzt QJA Qc1g Qc1f QbD Qc1z Qc21 Qc20 Qc22.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOb(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->Ygh1 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycp bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Yqc after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaC after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Yad after ev ->Q after ->YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->YIh y.
Theorem YhOc head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhOb head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhOP head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhOP.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhJh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhKV s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YhOU _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((YhOV u en mid y _ last ev r Me F Out Exit Reject)rec Fr(YhO0 s bs pl rows n bo arr tx log buf address msg fence first lo _ ev rec LivePost)).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygae h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydo prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgcD h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgcH h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhKb s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhKY s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhOY s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&TailR)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
refine((YhOV u en mid y v last ev r Me F Out Exit TailR)rec Fr(YhO0 s bs pl rows n bo arr tx log buf address msg fence first lo v ev rec Lv)). }
assert(OriginKey:Ycp bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhKg s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhKi s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhKk s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhOa s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Ba&Gaft&ReadA&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exists ev,rec;split;[exact Fr|split;[exact Sep|]].
exact( (YhOV u en mid y after last ev r Me F Out Exit(YhOS after stop last ev(YhOX after stop ev o Ma Flow RunA) (YhOR _ _ _ Final)))rec Fr(conj(proj1 St)Ba)). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgUd prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygh3 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Ba Stored Step ReadA Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YVY _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgcJ _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YqU s after ev rec _ _(proj2(proj2 Chain)) (proj1(Yra _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qc23.
Module Qc24.
Import Qc1 Qd4.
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
Import Qbfb QbgD Qbyy Qbo1 QbzF QGM Qbfu QbmJ Qzv QbWs Qhw Qbk QFc QzN QaU Qnc Qkc Qbb QbzU QbzZ QA1 Qup QdZ QbfW Qbns Qbz4 QbdG Qbdm QXZ Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 Qbl5 Q18 QyV QbzE Qbgj Qdl QbnH QE5 Qas QZ QT QU Qb1 Qwr Qan QaF Qaa QbQ Qap QbJ QaE QQ Qba Qbu Qac Qai QJ Qab QY QN Qc5 QG Qaz Qiq Qbzu QbxL QbUN Qct QJA Qc1g Qc1f QdU Qc23.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOd(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s YeQ z/\evaluate(YeQ,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Yiz z(strlit "csnap"::YfL) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycp bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaE a ev rec/\YaE z ev rec/\ Yqc a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaC a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl z m 152=Yl z ev 168 ->Yl z m 160=Yl z ev 176 -> (exists e c,Ya9 last e c) ->Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->YIh last.
Theorem YhOe head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence -> (exists e c,Ya9 t e c) ->YhOd head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhOb head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold YhOb.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain PlacedA Stored Step Ra Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgzF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YghC a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YghW en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgvB input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhJM input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhKK head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(Yft a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yghp a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(guard_reads a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(Yggn en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
apply(Ydcw z y E).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Ready)_))).
refine(YjP a z ev _ _ PlacedA).
- rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros i I;unfold Yl;apply Hi;unfold Yn8 in I.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Ydcw last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfL ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yl;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yl;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];[|congruence].
destruct Post as(e&c&S0).
exists e,c;exact(YrO t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Contract]|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgB a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yji a en bs tx msg fence first owns R(YbH _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qc24.
Module Qc25.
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
Import QCi Qbnz Qbo0 QGk QbzG Qbg3 QGl Qbg2 Qbl6 QbWw Qxd Qbgn QbZ Qb4 Qab Qae Qar QbgD Qbyy Qbo1 QbzF Qbfu QbmJ Qbl5 Qzv Q18 Qdl QE5 QbWs Qas QZ QT Qan QaF Qaa QbQ Qap Qbk QaE QQ Qbu Qai QJ QaU QY QN QG Qbb Qah QH8 QA1 QbyM QbzT QdZ Qbzv Qbzw Qbzx Qbyg QbgU Qup QaG Qng QbP Qc1g Qc1f QbD QdU Qc24 Qain Qc1x.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Theorem YhOf head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycs s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe boot pl ->Y5w boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhOd head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhOd.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yghf Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YWY input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:You z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya0 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(YdZq op opened ev(n2w 2)m _ Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(rewrite Ge;exact Ez)ltac:(exists rec;rewrite Ge;exact Cz)Tag Msg Open)as(ch& [= <-] &_&_&B).
assert(Bentry:Yad entry child).
{ refine(YjP opened entry child _ _ B).
- now rewrite G.
- intros i I;unfold Yl;apply Other;intros(j&SmallJ&OffEq);apply(f_equal w2n)in OffEq.
destruct Fc as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold Yn8 in I;rewrite !Yq in OffEq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YhON input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call Bentry)as(Ef&Cf&Bfinal).
destruct Post as(e&c&S0).
pose proof S0 as(A1&C1&_).
unfold YF in Ef,A1;rewrite(f_equal snd End:globals last=globals final),Ef in A1;injection A1 as<-.
rewrite(f_equal snd End:globals last=globals final),Cf in C1;injection C1 as<-.
exists child,cr;exact(conj Fc(conj Gap(conj S0(Yem final last child End Bfinal)))).
Qed.
End Qc25.
Module Qc26.
Import QnM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmW Qb8m QbU8 QeD QA1 QbyM Qc1s QbgI Qbbl QE5 QbWs QJA QT Qaw Qan FrameIterationWork Qa3 QbS QaG QbD Qcj QaE QoL Qbp QaP QQ QaH Qba Qb7 Qai QJ QY QN QG Qaz QdZ.
Import Qab Qc1y QbWx QbWw QbUN QkN Qup Qc25 Qc24 Qc23 Qc1z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Lemma YhOg input ctxt s0 k lower sys cut x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->mapped head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->Y5w start pl ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrj head cut ->Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yfn bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->YWL start y ->YXH(dec_clock x)y ->forall e,YF y e ->Yad y e.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Bank(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End).
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(Yfo x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:YvN start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YG<=w2n bs)by lia.
enough(Live:YIh u).
{ destruct(Ydcw u y End Live)as(c&rec0&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf. }
refine(YhOQ cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J(Y8f msg tx x en eq_refl(proj1(proj2 G))) (Yox bs tx msg fence first x en eq_refl Ready)L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(YhOc head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(YjX input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(YhOe head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(YjX input ctxt s0 k sys _ head D Sys Path)SP Bo(ex_intro _ ev(ex_intro _ rec(YrO y u ev rec(eq_sym End)St)))_).
refine(YhOf head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib Input Pl Bo).
destruct J as(_& (c&r&a&d&Fr&Lo&Gap&Stack&_) &_).
exists c,r;auto. }
2:{
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(YhOO cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8f msg tx x en eq_refl(proj1(proj2 G))) (Yox bs tx msg fence first x en eq_refl Ready) (Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP eq_refl PL O BA Low Nib Input Pl Bo(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G) (ex_intro _ ev(ex_intro _ rec(YrO y u ev rec(eq_sym End)St))))as New.
destruct(Ydcw u y End New)as(c&rec0&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf. }
pose proof(Ydcw u y End(quiet_dispatch_buffer(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8f msg tx x en eq_refl(proj1(proj2 G))) (Yox bs tx msg fence first x en eq_refl Ready) (Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)))as(c&rec&_&_& ((E&_) &Buf)).
intros e A;unfold YF in E,A;rewrite E in A;injection A as<-;exact Buf.
Qed.
End Switch.
End Qc26.
Module Qc27.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QbWz QbwB Qbu QBh Qa2.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Import QGD Qkz Qb1 Qgp.
Import Qap Qc1M Q0R QQ QG Qai Qcy.
Lemma YhOh(start t:S)lower child rec:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YH child ->w2n rec+104<=w2n child ->YbMV start t rec ->YhNL t child rec ->YaE t child rec.
Proof.
intros M Base U P Cut Fr Gap Origin(Stack&Bank&_).
split;[exact Stack|split;[exact Bank|]].
destruct Stack as(E&R&_&base&height&cap&fp&top&_&_&_&_&_&_&_&T&Fp&Floor&Fit&_).
destruct Bank as(b&n&old&_&_&Old&Bound&_).
rewrite T in Old;injection Old as<-.
exists child,rec;split;[exact E|split;[exact R|split;[exact Fr|split;[lia|split;[exact Gap|right]]]]].
destruct(YcDl QG.entry_call start lower(lower+1)ltac:(lia)U P)as(U1&P1).
exact(YfEk start t lower rec M Base U1 P1 Cut Origin).
Qed.
End Qc27.
Module Qc28.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QkN QbsD QbWz QbwB Qhh QbJ QaG Qbu QBh Qa2 Qc1M Qc27 QG Qai QQ.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Import QGD Qkz Qb1 QDP Qaa Qgp.
Lemma YhOi(start s t:S)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YWL start s ->clock t<=clock s -> (forall ev rec tail,YaC s ev rec tail ->YmV s t ev rec/\ (YF t ev ->YaE t ev rec) /\ (~YF t ev ->forall base stack older,nested_frames base stack((ev,rec)::older) ->YfEY(memory t)ev rec older=true)) -> (forall e,YF s e ->~YF t e ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YbMV start t r/\ (forall c,YF t c ->YhNL t c r)) ->YWL start t.
Proof.
intros M Base U P Cut(ev&rec&tail&root&stack&Live&N&Spill&Launch&Banks)T Outcome Origin.
destruct(proj1 Live)as(E&R&_).
assert(C:YaC s ev rec tail)by exact(conj E(conj R Spill)).
destruct(Outcome ev rec tail C)as((Obs&_&Route) &Active&Extra).
destruct(YZa start s t root stack ev rec tail N Spill Launch T Obs)as(Sp&La).
destruct(YaK _ _ _ N)as((_&Gap&_) &_).
assert(Old:parked_banks(memory t)tail=true).
{ rewrite(YfEb s t root stack ev rec tail N);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia. }
destruct Route as[(Et&Ct&_)|(child&fresh&kind&m&Et&Ct&Fr&Sep&Below&NZ&Link&_)].
- exists ev,rec,tail,root,stack;exact(conj(Active Et)(conj N(conj Sp(conj La Old)))).
- assert(Diff:~YF t ev).
{ unfold YF in*;intro A;rewrite Et in A;injection A as<-;lia. }
pose proof(Extra Diff root stack tail N)as Parked.
destruct(Origin ev E Diff fresh Ct)as(New&Ready).
exists child,fresh,((ev,rec)::tail),root,(fresh::stack).
refine(conj(YhOh start t lower child fresh M Base U P Cut Fr Sep New(Ready child Et))(conj(allocated_child root stack ev rec tail child fresh N Fr Below Sep) (conj(spill_child t child fresh ev rec kind m _ NZ Link Sp)(conj _ _)))).
+destruct Link as(_&Prev&Kind&_).
exact(launch_child start t root fresh rec kind stack Prev Kind NZ New La).
+cbn[parked_banks];rewrite Parked,Old;reflexivity.
Qed.
End Qc28.
Module Qc29.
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
Import Qas QT Qee QaF QQ QbF Qbu QJ.
Open Scope N_scope.
Import ListNotations.
Import Qme QaS.
Lemma YhOj {F}(s t:state 64 F):mapped s ->evaluate(Yz,s)=(None,t) ->forall low,YaJ low(globals s) ->YaJ low(globals t).
Proof.
intros M Run low A.
refine(YGM Yz s t low None(proj1 M)_ _ _ A Run Logic.I);vm_compute;reflexivity.
Qed.
End Qc29.
Module Qc2A.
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
Import Qlu Qgp QeY QdM Qaa Qap QfB Qbu Qbc QwM QBh Qgb QbEN Qey Qmi QN Qau Qae Qs7 QaS.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhOk {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:memaddrs t=memaddrs s ->(forall low,YaJ low(globals s) ->YaJ low(globals t)) ->nested_frames root stack((ev,rec)::tail) ->Yn s hp ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfz s t bs tx msg fence first -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeY s p b len ->forall x,YD b len x ->memory t x=memory s x) ->parked_packets s tail ->Yeu s t ev rec -> (forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->YvQ t ev rec tail/\parked_packets t tail/\ Ycx t bs tx msg fence first((ev,rec)::tail).
Proof.
intros D Mono N Hp(Stack&Pack&_) (owns&R&Own)Pass Heap Park Obs Hot.
pose proof Pack as(Act&Tl&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite Yq in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,YeP s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:YcG s p r)by exact(Yf96 s ev rec tail Act Tl p r I).
assert(Pr:YH p).
{ destruct I as[E|I];[injection E as<- <-;exact Fr|exact(proj2(Ymh _ _ _ _ _ N p r I))]. }
destruct(Yf8p s p r hp(YfC s p r Full)Hp Pr x Cell)as[H|H].
- destruct(YLi s p r hp x(YfC s p r Full)Pr Hp Cell H)as(b&len&Seg&C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+injection E as<- <-;apply Hot;[exact Cell|pose proof(YcS s ev rec Stack);lia].
+destruct(Ymh _ _ _ _ _ N p r I)as(A&_);apply High;lia. }
split.
- exact(YV8 s t root stack ev rec tail hp N Pack Hp D Mono(Keep ev rec(or_introl eq_refl))High(fun p r b len I=>Heap p r(or_intror I)b len)).
- split;[exact(YfRb s t root stack ev rec tail N Tl Park High)|].
destruct(Pass owns R)as(more&T&Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(YfHP s t p r b len(Yf96 s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O&B);exact(conj(Add b len O)B).
Qed.
End Qc2A.
Module Qc2B.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QbZ9 QbSI Qas Qgp QbRL Qaa Qbu QwM QBh Qs7.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>Y4E t frames bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma YhOl(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yeu s t ev rec -> (forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->Frozen s t p) ->Family t((ev,rec)::tail).
Proof.
intros N(Act&Tl&_)Obs Hot FrozenAll p r I.
destruct(FrozenAll p r I)as(prior&St&Fl&Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h q P Q Reg b len d k Alloc.
refine(Apart h q P Q Reg b len d k _).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct I as[Pair|I].
- injection Pair as<- <-;exact(YgRk s t ev rec Fr Act Hot b len Alloc).
- destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fp).
refine(Y54 s t ev p r _ Fp Above(Tl p r I)b len Alloc).
intros x H;apply Obs;split;[now right|intro Eq;subst x].
rewrite Yq in H by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Family.
End Qc2B.
Module Qc2C.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QbSI Qas Qgp QbRL Qbu QBh.
Import Qc2A Qc2B Qbwg Qbwe Qc29 Qlu Qbbl Q6B QkN QbJ QfB Qau QQ Qmi QaG Qab QaS Qae FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>Y4E t frames bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Definition YhOm(s t:S)ev(rec:word 64)tail:=Yfz s t bs tx msg fence first/\ (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeY s p b len ->forall x,YD b len x ->memory t x=memory s x) /\ (forall p r,List.In(p,r)((ev,rec)::tail) ->Frozen s t p).
Theorem launch_step(start s t:S)hp:mapped s ->Yn s hp ->Yw9 start s bs tx msg fence first ->YXH(dec_clock s)t ->YhFR s t ->YWL start t -> (forall ev,YF s ev ->~YF t ev ->forall c r,YF t c ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YcG t c r/\YhFN t c r) -> (forall ev rec tail,YaC s ev rec tail ->YhOm s t ev rec tail) ->Yw9 start t bs tx msg fence first/\ forall c r frames,YaC t c r frames ->Family t frames.
Proof.
intros M Hp((Bank&X) &Res) (pc&op&u&_&_&_&_&Site&Call&End) (Order&Hist)BankT Child Writes.
destruct Bank as(ev&rec&tail&root&stack&Live&N&Spill&_).
destruct(proj1 Live)as(E&R&_).
assert(C:YaC s ev rec tail)by exact(conj E(conj R Spill)).
destruct(X ev rec tail C)as((l&Inv) &Park).
destruct(Hist ev rec tail C)as(Meter&Place&Hot&Empty).
destruct(Writes ev rec tail C)as(Pass&Heap&Rows).
pose proof(proj1 Meter)as Obs.
assert(D:memaddrs t=memaddrs s).
{ change(memaddrs(Yj t)=memaddrs s);rewrite End;exact(proj1(evaluate_invariants _ _ _ _ Call)). }
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals t)).
{ intros low A;change(YaJ low(globals(Yj t)));rewrite End.
exact(YhOj(QbS.Ybp(YaZ(dec_clock s))pc)u M Call low A). }
destruct(YhOk s t root stack ev rec tail l bs tx msg fence first hp D Mono N Hp Inv(Res ev rec tail C)Pass Heap Park Obs Hot)as(Pack&Away&Held).
destruct(YhFO start s t ev rec tail root stack bs tx msg fence first C N Meter BankT Order Pack Away Held(proj1 Place) (fun Ne=>conj(Empty Ne)(Child ev E Ne)))as(Full&Shape).
split;[exact Full|].
pose proof(YhOl bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec tail root stack N(proj1(proj2 Inv))Obs Hot Rows)as All.
intros c r frames Chain;destruct(Shape c r frames Chain)as[-> | ->];[|exact All].
intros p q I;exact(All p q(or_intror I)).
Qed.
End Family.
End Qc2C.
Module QGR.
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
Import QA1 QbZ Qup Qas QT Qab QN Qat QaT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qad Qau QaR.
  Definition Ymb {F}(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=forall X,Y7 x bs tx msg fence first X ->Y7 y bs tx msg fence first X/\ forall b len a,X b len ->sel b len ->w2n msg+176<=w2n b ->YD b len a ->memory y a=memory x a.
Lemma Ypf {F}(x y:state 64 F)bs tx msg fence first sel:Yj y=Yj x ->Ymb x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya0 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.
Lemma YiS {F}(x y z:state 64 F)bs tx msg fence first sel:Ymb x y bs tx msg fence first sel ->Ymb y z bs tx msg fence first sel ->Ymb x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry&I);destruct(B X Ry)as(Rz&J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.
Lemma YhOn {F}(x y:state 64 F)bs tx msg fence first sel:Ycb x y bs tx msg fence first -> (forall a,w2n msg+176<=w2n a ->w2n a+8<=w2n Yy ->memory y a=memory x a) ->Ymb x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b len a O S L(Lo&Hi);destruct(Fit b len O)as(_&_&Bound);apply K;lia.
Qed.
End QGR.
Module Qc2D.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Qbl5 Qc2C QbWw QmB QGR QbSI Qc06 QbOx QE5 Qas QbRL QbJ QaG Qmi.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Frozen:=(fun x t p=>packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(F:=HostMemory.HostMemory)).
Local Abbreviation Family:=(fun t frames=>Y4E t frames bs pl rows n bo arr tx log buf address msg fence first lo(F:=HostMemory.HostMemory)).
Lemma YhOo(s t:S)start ev kb p:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YF s ev ->Frozen s s p ->YoI s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->Frozen s t p.
Proof.
intros Layout Logs E Packet Step.
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Logs E)as(ws&item&L0&Placed& (Gap0&Act) &Live&Cache).
destruct(YN6 s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Packet)as(items&Rows&Apart).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 items Live Rows)as(L&Common&Sub).
assert(Gap:Ygsq s bs pl bo tx log msg fence L item).
{ split.
- intros b len c k I Seg;refine(Gap0 b len c k _ Seg).
destruct I as[A|[A|[A|[A|[A|[A|[A|(r&Ir&Sg)]]]]]]];try solve[tauto].
do 7 right;exists r;exact(conj(proj1(Sub r Ir))Sg).
- intros parent A r I;exact(Act parent A r(proj1(Sub r I))). }
exact(YhL7 s t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(proj1(Step ws item L Placed Gap Common Cache))(fun r I=>Apart r(proj2(Sub r I)))).
Qed.
Definition YhOp(s:S)frames b len:=exists p r:word 64,List.In(p,r)frames/\YeY s p b len.
Lemma YhOq(s t:S)start ev rec tail kb:Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YaC s ev rec tail ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YoI s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ymb s t bs tx msg fence first(YhOp s((ev,rec)::tail)) ->YhOm bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec tail.
Proof.
intros((Bank&Reserve) &_&Tail)Chain Layout Logs Step Keep.
split.
- intros X R;exists X;exact(conj(proj1(Keep X R))(fun b len H=>H)).
- split.
+destruct(Reserve ev rec tail Chain)as(X&R&Own).
intros p r I b len Seg a Cell.
destruct(Own p r I b len Seg)as(H&Floor).
exact(proj2(Keep X R)b len a H(ex_intro _ p(ex_intro _ r(conj I Seg)))Floor Cell).
+intros p r I.
refine(YhOo s t start ev kb p Layout Logs(proj1 Chain)_ Step).
destruct I as[Eq|InTail].
*injection Eq as<- <-;exact(proj2(proj1 Logs)ev(proj1 Chain)).
*exact(Tail ev rec tail Chain p r InTail).
Qed.
End Family.
End Qc2D.
Module Qc2E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhr QYN Qbl5 Qbl6 QGR QbNd Qas QT Qag QU QbFX QgH QaF Qft QaE QaV QbFU QQ Qbc Qay Qb4 Qct QJ Qab Qaj QtD Qgz Qnc QN Qao Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOr(s u:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel:=YoI s u bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Ymb s u bs tx msg fence first sel.
Lemma YhOs(s t u:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj u=Yj t ->YhOr s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->YhOr s u bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros Before After E(Step&Held);split.
- exact(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t u E Step).
- exact(YiS s t u _ _ _ _ _ _ Held(Ypf t u _ _ _ _ _ _ E)).
Qed.
Lemma YhOt(s u:S)sel op bs pl rows n bo arr tx log buf address msg fence first lo kb:let Q:=fun x=>YhOr s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t)) ->Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(Yaz YA Yz s)as(j&W).
pose proof(Yjn _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
destruct(YhL s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYf _ s _ z op rv C Cen Hop DL Run)|exact(YfYN _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(YhOs s t(set_locals(locals s)z)bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYg _ s _ z op exn C Cen Hop DL Run)|exact(YfYO _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(Ya2 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YhOs s t entry bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Fin Layout)as(Live&Held).
destruct(YiU t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yvn entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(YhOs s last u bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After End).
split.
2:{ refine(YiS s entry last _ _ _ _ _ sel Held _).
apply YhOn.
- intros X R;refine(Yji entry last _ _ _ _ _ _ R D B _ _).
+intros key I;apply Keys;exact I.
+intros a H;apply Words;lia.
- intros a _ H;apply Words;change(w2n Yy)with scratchStart in H;lia. }
intros ws item items Placed Sep Seed Prefix.
destruct(Live ws item items Placed Sep Seed Prefix)as(Rows&Cache).
split.
2:{ refine(YzN ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia. }
apply(Yfvp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
End Qc2E.
Module Qc2F.
Import Parameters SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Ast.
Import QD4 Qc2C Qc2E Qc2D QbWw QyT QmB QGR Qbbl QFa QE5 Qas QT QaF FrameIterationWork QbS QbJ QaE QQ QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Parameters.
Import ListNotations.
Section Family.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhOu(start x y:S)kb ev rec tail:mapped x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->YaC x ev rec tail ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->YXH(dec_clock x)y -> (forall pc(b:word 8)u,let en:=Ybp(YaZ(dec_clock x))pc in reached YR(dec_clock x)Yz en ->eval en Yar=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->Yj y=Yj u -> (w2n b=240 \/w2n b=241 \/w2n b=242 \/w2n b=244 \/w2n b=245 \/w2n b=250) ->YhOr en u bs pl rows n bo arr tx log buf address msg fence first lo kb(YhOp x((ev,rec)::tail))) ->YhOm bs pl rows n bo arr tx log buf address msg fence first lo x y ev rec tail.
Proof.
intros M Before After Sep Chain Layout Logs(pc&b&u&Pc&Fetch&Price&Kind&Hit&Call&End)Rule.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
pose proof(Rule pc b u Hit Fetch Call End Kind)as Effect.
destruct(YhOs en u y bs pl rows n bo arr tx log buf address msg fence first lo kb(YhOp x((ev,rec)::tail))Before After End Effect)as(Rows&Reservation).
refine(YhOq bs pl rows n bo arr tx log buf address msg fence first lo x y start ev rec tail kb Sep Chain Layout Logs _ _).
- intros ws item L Placed Gap Seed Prefix.
apply(Rows ws item L(Ypg x en ws bs eq_refl Placed)Gap(Yc2 x en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After eq_refl Seed) (YcV x en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl Prefix)).
- exact(YiS x en y _ _ _ _ _ _(Ypf x en _ _ _ _ _ _ eq_refl)Reservation).
Qed.
End Family.
End Qc2F.
Module Qc2G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qc2E QGR QbnH QHf QbZ QaE Qnc QN QMy.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Import panLang.
Import HostMemory.
Lemma YhOv {F}(s t:state 64 F)bs tx msg fence first sel:refund_path s t ->Ymb s t bs tx msg fence first sel.
Proof.
intros Path;apply YhOn.
- induction Path as[x y(Gl&D&B&Low)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
+intros X R;refine(Yji x y _ _ _ _ _ _ R D B _ Low);intros;now rewrite Gl.
+destruct(Yt0 stmt x y ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
intros X R;refine(Yji x y _ _ _ _ _ _ R D B _ Low).
intros key I;apply Keys;apply in_or_app;now right.
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
intros X R;refine(Yji x y _ _ _ _ _ _ R D B _ Low).
intros key I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+exact(Yfr x y z _ _ _ _ _ IH J).
- intros a _ H;apply(Ygxc s t Path);exact H.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhOw(s pre t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb sel:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YhOr s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->refund_path pre t ->YhOr s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros Before After(Live&Held)Path;split.
- intros ws item L Placed Gap Seed Prefix.
destruct(Live ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(conj(YJs pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows) (YJr pre t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path Cache)).
- exact(YiS s pre t _ _ _ _ _ _ Held(YhOv pre t _ _ _ _ _ _ Path)).
Qed.
End Qc2G.
Module Qc2H.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qc2G QNA Qc2E QbcG Q9A QO0 QbyY QEF QbZ1 QbZ0 QE5 QbZ7 Qas QT QeY Qb1 Qan Qap QaG QbD QGj Q7k QaE QbP QaV QbEJ Qbo QmL QaM QQ QbF QjM Qba Qac Qai Qb4 Qq8 QJ QaU Qab Qaj QlI QY QN QG Qaz Qlk Qar Qa7.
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
Lemma YhOx sel input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let W:=fun x=>YhOr s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in(forall pre rr,evaluate(Ydu(Yh f0),h)=(rr,pre) ->YaX rr ->Live ev rec(ev+n2w 112)%w pre ->W pre) -> (forall pre en mid,evaluate(Ydu(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->W mid) ->W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout W Write Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhIi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->Ytp pre t ev ->W t/\Ycs t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YhOw s pre t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After L Path)|].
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
{ apply(YhOs s mid t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgRL en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP(Write pre None Run I LiveP) (YgRS h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t/\Ycs t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfRU op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP(Write t _ Early eq_refl LiveP)(Y2e t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(Write pre None Run I LiveP) (YgRY h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qc2H.
Module Qc2I.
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
Import QaD QcD QblM Qc2E Qe5 QbZ QE5 QEU Qas Qwr QaE QnT Qlb QeR Qp9 Qbh QN Qau Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhOy(start origin x z:S)sel hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall ws item,Yay x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhOr origin x bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->YhOr origin z bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (Step&Hold).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Yk9 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Ydo x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
2:{ intros X R;destruct(Hold X R)as(Rx&Stay);split.
- refine(Y3x x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay T Al Span Bs Ts D B0 _ X Rx).
intros a A;apply Mem;[pose proof(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros b len a Own Pick Low Cell;rewrite<-(Stay b len a Own Pick Low Cell).
destruct Rx as(cursor&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Ydo x hp cursor P H)as Eq;subst cursor.
destruct(Fit b len Own)as(_&_&Bound);unfold YD in Cell;apply Mem;lia. }
intros w q list0 Place Sep0 Seed Initial.
destruct(Step w q list0 Place Sep0 Seed Initial)as(Old&Data).
destruct(live_cache_unique x ws item w q(proj1 Cache)(proj1 Data))as(-> & ->).
split.
2:{ pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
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
intros a A;apply Mem;[pose proof(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)]. }
clear Rows;rename Old into Rows.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YgtX x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm list0 Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;try solve[unfold YD in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcE x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YD in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End Qc2I.
Module Qc2J.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbZ2 QSf QrV Qas QT Qi9 Qap QbD QAb QaV Qfp QQ Qhq Qaq QJ QN QG Qak Qar Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QGR QXi Qby Qx7 Qau Qb1.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhOz sel(x t:S)bs tx msg fence first:fresh_step x t ->Ymb x t bs tx msg fence first sel.
Proof.
intros(hp&stop&Frame&_)X R;split;[exact(YuI x t _ _ _ _ _ _ hp stop R Frame)|].
intros ptr len a I _ _ Cell.
destruct R as(q&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold Yn in H,P;rewrite P in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound);apply Keep;unfold YD in Cell;lia.
Qed.
Lemma YhP0 sel(start x t:S)ev rec site args p ls rt r bs tx msg fence first:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Ymb x t bs tx msg fence first sel.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
apply YhOn.
- intros X R;pose proof R as(hp&_&_&_&H&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
refine(YuI x t bs tx msg fence first X hp hp R _).
constructor;[exact H|unfold Yn;rewrite(Keys _(or_introl eq_refl));exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply Low;change(w2n hp<=scratchStart)in Max;lia.
- intros a _ H;apply Low;exact H.
Qed.
End Qc2J.
Module Qc2K.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qjr QaD Qas Q9Y QU Qan QtJ Qnz Qai QJ QaJ QaR QN QG QzD QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGR QkM Qau.
Theorem YhP1 sel input ctxt initial k en z ret lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfv en bs key ->Ya en(strlit "addr")key ->Ymb en z bs tx msg fence first sel.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka.
intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 en bs tx msg fence first O)by exact(YrV en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
split;[exact(Yen z bs tx msg fence first O owns(fun ptr len I=>or_introl I)ROz)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Fz;split;[unfold YD in Cell;lia|exists ptr,len;exact(conj(or_introl Part)Cell)].
Qed.
End Qc2K.
Module Qc2L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO QaD Qio Qbf QaB QT Q9Y QU Qbg QbIN Qeu Qbk QQJ Qul QQ QcZ Qax QYW Qac QbX Qaj Qac6 Q7M QaJ QaR QN Qaz QaT Qak Qa0 Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import QEu QGR QkM Qau.
Theorem YhP2 {F} sel(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Ymb s t bs tx msg fence first sel.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt Prefix).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[exact(YR3 s t _ _ _ _ _ _ Rt Data D B)|intros;now rewrite(f_equal fst Data:memory t=memory s)].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YR3 s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:Ygz en tx buf)by(apply(Yx2 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(Yff7 entry z bs tx msg fence first O(YhE en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Ygz entry tx buf)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdaG entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygz u tx buf)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Yf4J u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhE z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write)as(Imid&_&Keep).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split.
+exact(Yen t bs tx msg fence first O owns(fun b len I=>or_introl I) (YR3 mid t _ _ _ _ _ _ Imid All D B)).
+intros ptr len a Part _ High Cell.
rewrite(f_equal fst All:memory t=memory mid),(Keep ptr len a(or_introl Part)Cell).
change(memory z a=memory s a).
rewrite(Around a);[exact(f_equal(fun m=>m a)(f_equal fst Before:memory en=memory s))|].
right;unfold YD in Cell;lia.
Qed.
End Qc2L.
Module Qc2M.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD Qas QT QU QbIP Qan Qah QaE Qf8 Qul QQ QbF Qba Qac Qai QJ Qec QgY Qab QY QaJ QN QG Qaz Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc2K Qc2L QGR QbYs QRs QRI.
Lemma Y8j {F}(x y z:state 64 F)bs tx msg fence first sel:Yj z=Yj y ->Ymb x y bs tx msg fence first sel ->Ymb x z bs tx msg fence first sel.
Proof. intros E R;exact(YiS x y z _ _ _ _ _ _ R(Ypf y z _ _ _ _ _ _ E)). Qed.
Theorem YhP3 sel input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ymb ex ef bs tx msg fence first sel.
Proof.
intros D start Sys Visit U P Time Sponge Gap After RM C Idx Order Addr Mode Run.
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
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJS true ex en tx target eq_refl A)(YDU ex en bs target eq_refl B)). }
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhP1 sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(YiS ex en z _ _ _ _ _ sel(Ypf ex en _ _ _ _ _ _ eq_refl)CacheZ)as PostZ.
destruct(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Y8j ex last1 ef bs tx msg fence first sel Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygz en2 tx(YE bs))by exact(Yj5 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YhP2 sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
pose proof(YiS ex en2 z2 _ _ _ _ _ sel(Y8j ex z en2 _ _ _ _ _ sel eq_refl PostZ)Keep)as Cache2.
apply(Y8j ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Y8j ex u2 last2 bs tx msg fence first sel Final(Y8j ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End Qc2M.
Module Qc2N.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD QaB QbZ2 QbZE QbOC Qas QZ QT Q9Y Qqq QU QCk Qco Qap QQ Qhl QYW Qbr Qab QBp Qbv Qae9 Qbj QaR QN Qat QaT Qc9 Qjf Qae QcU.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import alignment.
Import ListNotations.
Import QGR QkM.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhP4 sel(s t:S)ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:YH ev ->mapped s ->Ygs s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YyJ s(load_table(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Ymb s t bs tx msg fence first sel.
Proof.
intros Fr M Setup RelKey Addr Run owns Rt.
pose proof Setup as(_&_& (Ev&_) &_&r&b&Tables& (floor&Rows) & (A&B)).
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)as(hp&H&Al&Lim&Pa&Pb&Wa&Wb&Row&_).
assert(S168:Yl s ev 168=Word(Yo r))by(rewrite Pa;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo r))by(rewrite Pa,A;apply Ybx).
destruct RelKey as(start&Start&Rel).
rewrite<-Pa in Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&OrdEnd&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold load_table in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(Ft:Yj t=Yj fin)by exact(eq_trans EndFrame Inner).
pose proof(Yh6 s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YrV s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(Yfx8 en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men(YhE s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)as(Post&Keep&_).
split.
- exact(Yen t bs tx msg fence first O owns(fun b len I=>or_introl I) (YhE fin t bs tx msg fence first O Ft Post)).
- intros b0 len a Part _ _ Cell;rewrite(f_equal memory Ft:memory t=memory fin).
exact(Keep b0 len a(or_introl Part)Cell).
Qed.
End Qc2N.
Module Qc2O.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QEF QWb QbWs Qas QT Qli Qb1 Qan Qah QaE QyM QQ Qba QeU Qac Qai Qaq QJ QaU QlI QY QN QG Qaz Qak Qsl.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc2M Qc2N QGR QSf Qar QmL Qap QaV.
Lemma YhP5 sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->Ymb x z bs tx msg fence first sel.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(YiS x en z _ _ _ _ _ sel(Ypf x en _ _ _ _ _ _ eq_refl) (YhP3 sel input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After RM C Idx Order Addr Mode Run)).
Qed.
Lemma YhP6 sel(x z:state 64 HostMemory.HostMemory)ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:mapped x ->YH ev ->YZ x ->YaE x ev rec ->Ykw x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGQ(set_locals ls(dec_clock x))ev ->Ymb x z bs tx msg fence first sel.
Proof.
intros M Fr Ga Sx Root Enter Body Fl(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F en z ex(proj1 M)Body). }
pose proof(YMB bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
exact(YiS x en z _ _ _ _ _ sel(Ypf x en _ _ _ _ _ _ eq_refl) (YhP4 sel en z ev rec addr rv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Fr M Setup Rel Arg Body)).
Qed.
End Qc2O.
Module Qc2P.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbZ4 QbcG QbX9 Q9A Qbca QO0 QYw QbdR QXi Qbdw QEF QWb QbnH QHf QbZ2 QbZ3 QSf QL7 Qbwv QbWs QbZG Qas QZ QT Qli Q0X QDc Qb1 Qap Qcf QbD QaE Qfp Qbo Qql QdJ QmL QQ Qf2 QeU Qac Qaq QJ Qab Qaj QlI QN QG QCO Qak QAu QbST Qar Qa7 QGR Qc2G Qc2J Qc2O Qc2M.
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
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhP7 sel start h pre f0 r ev rec: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgcX bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let Layout:=fun x=>Ymb s x bs tx msg fence first sel in(forall site args x p ls rt v z,YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YiS s x z _ _ _ _ _ sel Lx(YhOv x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 YgI _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YiS s x z _ _ _ _ _ sel Lx0(YhP0 sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ync in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(Ydu(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YgcZ s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Ygd opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgS0 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YhS opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgRT opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YiS s x z _ _ _ _ _ sel Lx0(YhP6 sel x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key)). }
2:{ exact(YrM s x z rec Rx(YUN x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydu(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y6b en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(YiS s u y _ _ _ _ _ sel Su(YhOv u y _ _ _ _ _ sel(refund_memory u y _))).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YiS s u y _ _ _ _ _ sel Su(YhOz sel u y bs tx msg fence first Fresh))].
destruct Fresh as(_&_&_&_&Hi).
exact(YrM s u y rec Ru(YUN u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(YrM s x y rec Rx Kp)(Pass(Y8j s x en _ _ _ _ _ sel eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(YrM s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Ypf s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc2P.
Module Qc2Q.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 Qbdw QbyX Qbws QEF QE5 Qas QT Qb1 Qan Qap QbD Qah QaE Qbo QmL QQ Qba Qai QJ Qab QlI QY QN QG Qaz Qar Qc2P Qc2O QGR QWb.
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
Lemma YhP8 sel input ctxt s0 k sys lower h pre f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Ymb s pre bs tx msg fence first sel.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(YgcY s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
enough(A:Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Ymb s pre bs tx msg fence first sel)by exact(proj2(proj2 A)).
refine(YhP7 s bs pl rows n bo arr tx log buf address msg fence first lo sel start h pre f0 r ev rec Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap St Init Safe Pricing _ Seed).
intros site args x p ls rt v z StX Handles Here At Enter Run Key. split.
- exact(YgYw input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap StX Handles Here At Enter Run Key).
- intros R;exact(YiS s x z _ _ _ _ _ sel R(YhP5 sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Hit U P Time Sponge Order Before KeyGap After Gap StX Handles Here At Enter Run Key)).
Qed.
End Loss.
End Qc2Q.
Module Qc2R.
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
Import alignment.
Import Parameters.
Import Qbe9 Qbdv Qb8m QNA Qc2E QbnE QbU8 Qe5 QbdW Q18 QbZJ QbdY QbnG Qc2H QbgI QbZA QSf Qbf2 QE5 Qbe6 Qc2I QbnQ Qas QZ QT Qb1 Qan QaF Qbk QbJ QaG Qft Qzs QaE QoL QQ QaH Qbc Qac Qhb Qai QJ QaU Qab QY QN QG Qaz Qae Qad Qc2Q.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhP9 sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->YhOr s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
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
refine(YhOt s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhOx s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_ _).
{ intros pre rr Prefix Fl((_& ((Data&_) &_)) &_).
split;[|exact(YhP8 s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower h pre(Yax op)rr ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Prefix Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)))].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held(value&Result)ReturnFrame.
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
refine(YhOy start s pre mid sel top stop bs pl rows n bo arr tx log buf address msg fence first lo kb Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre Held).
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
End Qc2R.
Module Qc2S.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qbeq Qbes QNA QbcG Q3c Q9A Qc1a QO0 Qdl QEF QbnH QbZ1 QE5 QbWs QbZ7 Qas QzG QT QeY Qb1 Qan Qap Qbl QaG Qft QbD Q7k QaE QaV Qbo QmL QaM QQ Qba Qai Qb4 QJ QaU Qab Qaj QY QN QG Qaz Qlk Qar Qa7.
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
Lemma YhPA input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcA bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(YhNu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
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
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygeq h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L).
destruct(Reject t LiveP L(Y2e t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(Ytp pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybn,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ygf5 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(Yj6 start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L)).
Qed.
End Loss.
End Qc2S.
Module Qc2T.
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
Import QbZ Qnz QkM QaD Qbcf QT QU Qan Qah QS3 QQ QbF QtJ Q2b Qac Qai QJ Qab Qnu QY QSv QaJ QaR QQ6 QN QG QzD QGR Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YhPB sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,((account_key_phase true s tx key/\Yfv s bs key) \/ (Yfp s tx 8 20 key/\Yfp s bs 72 20 key)) ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yak t bs pl rows n bo arr tx log builder msg fence first/\Ymb s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Keys Ka RM.
enough(Out:forall X,Y7 s bs tx msg fence first X ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first X/\ forall ptr len a,X ptr len ->w2n msg+176<=w2n ptr ->YD ptr len a ->memory t a=memory s a).
{ split;[exact(proj1(Out _ RM))|].
intros X RX;destruct(Out X RX)as(_&R&K);split;[exact R|intros ptr len a I _;exact(K ptr len a I)]. }
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf4c en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
enough(R:Yak t bs pl rows n bo arr tx log builder msg fence first/\Y7 t bs tx msg fence first O/\frozen O bs s t).
{ destruct R as(Post&Own&Keep);split;[exact Post|].
split;[exact(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part High Cell;pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Keep;split;[unfold YD in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)]. }
destruct Keys as[(Kp&Kb)|(Kp&Kb)].
- exact(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen(Yh guestFn_get_account_optional)s s t s bs key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
Qed.
End Qc2T.
Module Qc2U.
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
Import Qjr Qbt QaB QT QU Qbjg Qaw Qan QQ QbF Qda Qac Qai QbC QJ QbR QgY Qab Qfv Qic Qnu QY QaJ QN Qu2 QG Qae Qc2T QGR Qc2M Qx7 Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Theorem YhPC sel input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>Yak x bs pl rows n bo arr tx log builder msg fence first in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->88<=w2n ws ->w2n ws+40<=w2n bs ->G s ->Ya1 start ws ->w2n YG<=w2n bs ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ymb s t bs tx msg fence first sel.
Proof.
intros D start G main Map Sys Path U P Low EndWs Tables Work Sponge Phase Block Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E;exact(Ycu a b bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last/\Ymb en last bs tx msg fence first sel).
{ intros en last v At E Ad GE Get.
pose proof(YoZ s en tx 8 20 key E Phase)as Tx.
pose proof(YoZ s en bs 72 20 key E Block)as Bs.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YhPB sel input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge key(or_intror(conj Tx Bs)) (Ad _ Addr)GE). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YxI in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid/\Ymb(set_locals ls(dec_clock s))mid bs tx msg fence first sel).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
destruct Tm as(Tm&Kept).
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaG empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
refine(Y8j s u t _ _ _ _ _ sel(eq_trans Frame(Ykz _ _ _ _ End))_).
refine(YiS s mid u _ _ _ _ _ sel(YiS s _ mid _ _ _ _ _ sel(Ypf s(set_locals ls(dec_clock s))_ _ _ _ _ sel eq_refl)Kept)_).
refine(YiS mid b u _ _ _ _ _ sel(Ypf mid b _ _ _ _ _ sel eq_refl)_).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|apply Ypf;reflexivity].
assert(At:reached(Yh guestFn_get_account)s Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(hp&os&fs&warm&Ptr&A&Hi&BT&TF&FM&MF&FH&_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygqb start b u hp Map(Yaa _ _ _ D)Site Ptr A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
intros X R;split;[exact(YuI b u _ _ _ _ _ _ hp next R Alloc)|].
intros ptr len q I _ _ Cell.
destruct R as(q0&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len I)as(_&_&Bound).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
apply Keep;unfold YD in Cell;lia.
Qed.
End Qc2U.
Module Qc2V.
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
Import Qjr Qbf Qbl5 Qzv QbiM Qdl QE5 Qas QT QU Qan Qah QaE Qf8 QQ QbF Qbu Qac Qai QJ QaU QbR Qab QY QN SiteTracker QG Qad.
Import Qc2T QGR Qc2G QbnH QHf Qc2M.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhPD sel ws input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun x:S=>YoI o x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ymb en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Low End Work Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(YaP _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygo x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof(proj2(YhPB sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y8j en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YiS en y last _ _ _ _ _ sel(YiS en x y _ _ _ _ _ sel(Ypf en x _ _ _ _ _ sel eq_refl)Keep) (YhOv y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Qc2V.
Module Qc2W.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVs QCm QEb Q9A Qbca QO0 QbgK QbgW Qdl QEF QKv QSf QE5 Qas QzG QT QU Qli Qan Qaa Qap Qbl QaG Qft Qah QaE Qf8 Qfp QmL QQ Qba QYW Qac Qai Qaq QJ Qab QY QN QG Qak Qar Qad QbgX QfZ QbnT QaU QEU Qjr Qc2K Qc2U Qc2V QGR.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhPE sel input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->YcA bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args ->reached(before_mark Yb8(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->Ymb x z bs tx msg fence first sel.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 s ws bs item(proj1 Cx)Placed)as(Low&End).
refine(YiS x(set_locals ls(dec_clock x))z _ _ _ _ _ sel(Ypf x(set_locals ls(dec_clock x))_ _ _ _ _ sel eq_refl)_).
destruct Names as[->| ->].
- destruct(Ygiv bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y3D s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yet en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhP1 sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhE x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhPC sel input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYU op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YhPD sel ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Layout(proj1 Ix)Addr KeyArg Low End Work Run).
Qed.
End Loss.
End Qc2W.
Module Qc2X.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QuM Qbwz QbcG Qbx0 QbX9 Qbca QSr QO0 QYw QbdR QXi QbgX Qdl QbnH QHf QbZ2 QbZ3 QSf QL7 Qbwv QzG QZ Q0X QDc Qap Qcf Qbl QaG Qft QbD Qfp Qbo Qql QdJ QmL Qf2 Qab Qaj QCO QbST Qar Qa7 QGR Qc2G Qc2J Qc2O Qc2M Qc2W QbdZ Q9A QEF QWb QE5 QbWs Qas QT Qli Qb1 Qan Qah QaE QyM QQ Qba QeU Qac Qai Qaq QJ QaU QY QN QG Qaz Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma YhPF sel buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(before_mark Yb8(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->Ymb x z bs tx msg fence first sel.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
exact(YiS x en z _ _ _ _ _ sel(Ypf x en _ _ _ _ _ _ eq_refl) (YhP3 sel input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After RM C Idx Order Addr Mode Run)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhPG sel input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb8(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcA bs tx msg fence first s ev ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ Ymb s pre bs tx msg fence first sel.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgbO s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
set(LayoutAt:=fun x=>Ymb s x bs tx msg fence first sel).
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YiS s x z _ _ _ _ _ sel Lx(YhOv x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgYO s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YiS s x z _ _ _ _ _ sel Lx0(YhP0 sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ync in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(before_mark Yb8(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
split.
+exact(proj1(YgbP input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+intros Ry;exact(YiS s y z' _ _ _ _ _ sel Ry(YhPF sel buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key)). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(YrM s x z rec Rx W)|].
exact(YiS s x z _ _ _ _ _ sel Lx0(YhPE s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgSB op h x site args Op Mh Visit Here _).
destruct(wmark(YhS op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgSA op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YiS s x z _ _ _ _ _ sel Lx0(YhP6 sel x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key)). }
2:{ exact(YrM s x z rec Rx(YUN x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb8(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y6b en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(YiS s u y _ _ _ _ _ sel Su(YhOv u y _ _ _ _ _ sel(refund_memory u y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YiS s u y _ _ _ _ _ sel Su(YhOz sel u y bs tx msg fence first Fresh))].
destruct Fresh as(_&_&_&_&Hi).
exact(YrM s u y rec Ru(YUN u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(YrM s x y rec Rx Kp)(Pass(Y8j s x en _ _ _ _ _ sel eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(YrM s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Ypf s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc2X.
Module Qc2Y.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qbeq Qbes QNA QbcG Q3c Q9A Qc1a QO0 Qdl QEF QbnH QbZ1 QE5 QbWs QbZ7 Qas QzG QT QeY Qb1 Qan Qap Qbl QaG Qft QbD Q7k QaE QaV Qbo QmL QaM QQ Qba Qai Qb4 QJ QaU Qab Qaj QY QN QG Qaz Qlk Qar Qa7 Qc2G Qc2E Qc2X.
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
Lemma YhPH sel input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcA bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let W:=fun x=>YhOr s x bs pl rows n bo arr tx log buf address msg fence first lo kb sel in(forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout W Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(YhNu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->W pre).
{ intros pre result Run Fl.
destruct(YhPG s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target)as(((_& ((Data&_) &_)) &_) &_&Held).
split;[|exact Held].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->Ytp pre t ev ->W t/\Ycs t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YhOw s pre t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After L Path)|].
exists ev,rec;auto. }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygeq h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L).
destruct(Reject t LiveP(Write t _ Early eq_refl)(Y2e t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(Ytp pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP(Write pre None Run I)Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybn,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ygf5 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(YhOs s mid t bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L(Write pre None Run I))).
Qed.
End Loss.
End Qc2Y.
Module Qc2Z.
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
Import QbX5 Qae QbfE Qab QbXb QbXd Qa4 Qby Qaa QbfJ QbfK Qf5 QCi QbnW QDs QbfI Qas Qgu QT Qag Qca QcK Qil Qap QiK QaG Qah QaV QQ Qac QdF QjF QAP QdI QbCI Qaf Qaq QJ QbK Qaj Q0S QY QN Qc5 QG Qj9 Qxd Qbl5 Qbl6 QD8 QbfG QbfL Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Both:=(fun x:S=>Ready x/\Ytq pre x bs tx msg fence first).
Lemma YhPI(x y:S)hp stop:Both x ->table_heap_frame x y hp stop ->Both y.
Proof.
intros(R&K)H;split;[exact(Ygfz pre bs pl rows n bo arr tx log builder msg fence first x y hp stop R H)|].
exact(YrE pre x y _ _ _ _ _ K(Yv4 x y _ _ _ _ _ hp stop H)).
Qed.
Lemma YhPJ input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhy x child floor ->Both x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Both y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgNP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhPI x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbU _ _(YbM(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbU _ _(YbM(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(Y1s input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma YhPK input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p Both site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(Ygg8 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here x _ ls rt r y At(proj1 Init)Enter Run Flow)as Post.
pose proof(proj1(proj1(proj1 Init)))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split;[exact Post|].
intros X RX;split;[exact(proj1(proj2 Post)X RX)|].
intros ptr len Part High q Cell.
destruct(proj2 Init X RX)as(Rx&Saved).
transitivity(memory x q);[|exact(Saved ptr len Part High q Cell)].
destruct Rx as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len Part)as(_&_&Bound).
exact(Ygg7 input ctxt s0 k p en child bs hp q r y D Root Visit A Fr Bs Ptr Lim ltac:(unfold YD in Cell;lia)ltac:(unfold YD in Cell;lia)Run Flow).
Qed.
Lemma YhPL(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygg4 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- exact(YrE pre x y _ _ _ _ _ Old(YgQD x y _ _ _ _ _ E D B)).
Qed.
Lemma YhPM input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->Yhy p child floor -> (forall w,w2n floor<w2n w ->YxS p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t) -> (forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygg3 as Check.
refine(YvW prologue p Both YhPL YIC _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5T f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhy x child floor).
{ apply(YuF p x child floor Fr Fresh).
intros w Later.
refine(YZn input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(YhPJ input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F(YhPL x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev)Body).
Qed.
End Prologue.
End Qc2Z.
Module Qc2a.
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
Import QCi QDs QbfH Qas QT Qag QgH QdX Qh6 Qcu Qaa QbQ Qap QaG QbP QaV QQ QdI QJ Qab QN Qc5 QbB4 Qk1 QA9 QfP Qad QD8 Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Both:=(fun x:S=>Ready x/\Ytq pre x bs tx msg fence first).
Lemma YhPN(x y:S):Yj y=Yj x ->Both x ->Both y.
Proof.
intros E(R&W);split.
- exact(YR5 pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- exact(YrE pre x y _ _ _ _ _ W(Ywr x y _ _ _ _ _ E)).
Qed.
Lemma YhPO(x y:S)ev rec:Both x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yd8w ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,Yfq ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros(R&Old)Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
pose proof(Ygg1 pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)as Post.
split;[exact Post|].
intros X RX;split;[exact(proj1(proj2 Post)X RX)|].
intros ptr len Part High a Cell.
destruct(Old X RX)as(Rx&Saved).
transitivity(memory x a);[|exact(Saved ptr len Part High a Cell)].
destruct Rx as(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Fit ptr len Part)as(_&_&Roof).
assert(Bound:w2n a+8<=w2n hp)by(unfold YD in Cell;lia).
apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhPP(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Both z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YW9 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YhPN z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YhPN u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(YhPO st u ev rec(YhPN z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YhPN last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLE _ _ _ _ R Tail)as(G&W).
refine(YhPO before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End Qc2a.
Module QHP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QfZ Qbg8 QGJ QbZ QDl QfK QeA QZ QT Qag Qaw QcK Qap Qbk QaW QaG Qah Qa6 QmG QaE QvZ Qcd Qbd QaV QQ QbF Qba Qac Qai Qbr Qdf QdF QdI QyB Qaf Qaq Qsi QJ QY QN Qc5 QG Qaz Qbz QbiS QD8.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem YhPQ input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log builder anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/Yci en bs tx anchor fence first sender) -> (Ycv bs recipient \/Yci en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ytq en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QGJ.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(Yrx en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,Ycv block key \/Yci en block tx anchor fence first key ->Ycv block key \/Yci m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Yca en m _ _ _ _ _ _ Preserve K)]. }
destruct(YgoN input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient D At Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables&Keep).
exact(YrE en m t _ _ _ _ _(proj2 Pre)(proj2 Keep)).
Qed.
End QHP.
Module Qc2b.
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
Import QCi Qzv QIw QbfL QDs QbfI QbfH QDQ QbgV QbgU QbZ Qas QZ QT Qil Qap QaG Qah QaV QQ Qac Qai QdI Qaq QJ Qab Qaj QpW QY QN Qc5 QG Qlk QHP QD8 Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhPR input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybn en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->Y14 pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yj p=Yj entry ->lower<=clock(snd(evaluate(prologue,p))) ->Ytq pre p bs tx msg fence first/\ forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ytq pre t bs tx msg fence first.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygj3 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
assert(Init:Ytq pre p bs tx msg fence first).
{ intros X RX;split;[exact(proj1(proj2 Seed)X RX)|].
intros b len I _ q Cell.
destruct RX as(hp&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len I)as(_&_&Bound).
rewrite(f_equal memory E:memory p=memory entry),Low,(f_equal fst Data:memory en=memory pre);[reflexivity|].
change(w2n hp<=scratchStart)in Lim;unfold YD in Cell;lia. }
split;[exact Init|].
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
refine(YrE pre p t _ _ _ _ _ Init _).
exact(YhPQ input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (YgB entry p _ _ _ _ _ recipient(Ya0 entry p _ _ _ _ _ E)C)site s args body ls rt Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End Qc2b.
Module Qc2c.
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
Import QCi Qzv QIw QbfL QDs QbfI QbfH QDQ QbgV QbgU Qas QZ QT Qil Qaa Qap Qbk QaG Qah QbP QQ Qac Qai QJ QaU Qab Qaj QpW QY QN Qc5 QG Qlk Qbgb Qc2Z Qc2a Qc2b QD8 QGR QD9.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhPS(s t:S):Prop:=exists entry final child cr msg out,reached Ybn s(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final/\ YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yl entry child 112=panSem.Word msg/\Yz1 entry child cr msg/\ transfer_arguments s entry msg/\ (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\ (forall a,w2n a<scratchStart ->memory entry a=memory s a).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YhPT sel input ctxt s0 k lower(en t:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn en ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Y14 pre en bs tx msg fence first ->YhPS en t ->memaddrs t=memaddrs en ->be t=be en ->Ymb pre t bs tx msg fence first sel.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Ptr&Mode&Args&Keys&Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
enough(Out:Ready t/\Ytq pre t bs tx msg fence first).
{ intros X RX;destruct(proj2 Out X RX)as(Rt&F);split;[exact Rt|intros ptr len q I _ High C;exact(F ptr len I High q C)]. }
apply(YhPL pre bs pl rows n bo arr tx log builder msg fence first final t End(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(YhPP pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygj5 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
destruct(YhPR pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Rp&Rel).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(YhPM pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Rp)Body Flow TimeP _(YhPK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(Yhy(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0C input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
exact(conj(Move site x args body ls rt Seen Here Enter v y Call Good) (Rel site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
Lemma YhPU sel input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn en ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Y14 pre en bs tx msg fence first ->YgyP en t rec ->memaddrs t=memaddrs en ->be t=be en ->Ymb pre t bs tx msg fence first sel.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&_)Dt Bt.
refine(YhPT sel input ctxt s0 k lower en t D U P Root Data Dom Byte Time Low T J Rows _ Dt Bt).
exists entry,final,child,cr,cm,out.
exact(conj At(conj Run(conj End(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Mode(conj Args(conj Keys Older)))))))))))).
Qed.
End Prologue.
End Qc2c.
Module Qc2d.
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
Import Qbe9 QmW Qb8m QNA Qbz8 Q18 QbeJ QbeH Q9A Qbca Qc2S QO0 QbeG QbgK QbgS QbgI Qbno QbgW QbZA Qbe6 QqS QEU Qb1 QaF QbJ Qft Qzs QoL Qbo QmL QaH Qbc Qaz Qar QbWw Qbnn QbU8 QbnE QcD QCi QbnV QbnX QDs QbnY QbnZ Qbgb QDQ QbgV Qbng QbgU Qbmi QT Qil Qan Qbk QaG QQ Qac Qai QJ QaU Qab Qaj QY QN QG QD9 Qbni Qbnj Qbnl Qbnm QE5 Qbl5 Qbl6 Qas QaE Qc2Y Qc2E QGR Qc2c.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhPV sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YhOr s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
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
refine(YhOt s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhPH s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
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
pose proof LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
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
pose proof(YgyR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(Yk9 pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(Ypm pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
split.
- exact(YgyY pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout(proj1 Held)Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt).
- exact(YiS s pre mid _ _ _ _ _ sel(proj2 Held) (YhPU pre bs pl rows n bo arr tx log builder msg fence first sel input ctxt s0 k lower en mid rec D U P(reached_trans _ _ _ _ _ _ Root AtEn)Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)).
Qed.
End Qc2d.
Module Qc2e.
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
Import QCm Qbdb QTg QbX9 Q9A QO0 QbdI QbdE QEF QSf QE5 Qas Qwr Qan Qap QbD QaE QQ QN Qar Qad Qbcu QGR Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Variable sel:word 64->N->Prop.
Local Abbreviation Has:=(fun x=>Ymb s x bs tx msg fence first sel).
Theorem YhPW h early second:mapped h ->YgbU s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y3T(creation_cut early second)h(fun x=> ((Ylt s x bs tx msg fence first ev rec watch/\ Has x/\YwM s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ Ylc bs pl rows n bo arr tx log buf msg fence first x/\YmS s x ev msg) /\ Yad x ev/\YZ x) /\record_words s x rec).
Proof.
intros M Steps;apply(Ygai _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yac hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YgaX early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Ydo x hp q H Q)as ->;exact Bound. }
destruct(YgbT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
refine(YiS s x z _ _ _ _ _ sel Lx _).
pose proof(proj1(YgZo s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out(proj1 I)))as Res.
intros X R;split;[exact(Res X R)|].
intros ptr len q Part _ Hi Cell.
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(Ydo x hp hp0 H Ptr)as Eq;subst hp0.
destruct(Fit ptr len Part)as(_&_&Top).
apply(fresh_low _ _ _ _ Out);unfold YD in Cell;lia.
Qed.
End Prefix.
End Qc2e.
Module Qc2f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QCm QBv QfZ QEb Q9A Qbca QO0 QbgL QbgK Qdl QbZ2 QSf QE5 Qas QZ QT QU Qli Qan Qap Qah QaE Qf8 Q6b QQ Qba QYW Qac Qai Qaq QJ QaU QbR Qab QY QN QG Qak Qc2K Qc2U QGR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhPX sel ws input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->YcA bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->Ymb x z bs tx msg fence first sel.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycp bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgiH h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y3D s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
refine(YiS x en z _ _ _ _ _ sel(Ypf x en _ _ _ _ _ sel eq_refl)_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yet en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhP1 sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhE x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlJ en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhPC sel input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qc2f.
Module Qc2g.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdc QCm Qbdi Qbnq Qbdh QBv QbxH Qbek Qbdb QbX9 Q9A QO0 QbdE QbgL Qdl QEF QWb QbnH QHf QbZ2 QbZ3 QSf QL7 Qbwv QE5 QbWs QEU Qas QZ QT Qag Qli Qaw QdX Qb1 Qan QaF Qap QbD Qah QaE Qfp QbFL QcB Q6b Qbo Qql QdJ QmL QQ Qba Qf2 Qac Qai Qaq QJ Qab Qaj QY QmQ QN QG Qar Qc2e Qc2f Qc2G Qc2J QGR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhPY sel input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yj h=Yj s ->evaluate(QbdE.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ye0 ev rec watch ->Yfq ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcA bs tx msg fence first s ev ->Live ev rec watch pre/\record_words s pre rec/\ Ymb s pre bs tx msg fence first sel.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Out:YgbU s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(YgbY s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor Ygbx Ygbz).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yaf _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yaf _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(YhPW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout sel h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>Ymb s x bs tx msg fence first sel).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(YiS s x z _ _ _ _ _ sel Lx(YhOv x z _ _ _ _ _ sel(refund_memory x z(proj1 D0))))(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgaY s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Ypf s h _ _ _ _ _ sel H)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YJ q f args).
{ destruct early;[exact(Yg4 YOB _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygeg s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YgiI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(YrM s x z rec Rx W)|].
pose proof Layout as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Yk9 s ws bs item(proj1 Cx)Placed)as(Low&End).
exact(YiS s x z _ _ _ _ _ sel Lx0(YhPX s bs pl rows n bo arr tx log buf address msg fence first lo sel ws input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body Low End Work)). }
subst f.
{ destruct(Yg4 YjM _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YiS s x z _ _ _ _ _ sel Lx0(YhP0 sel start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End Qc2g.
Module Qc2h.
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
Import QCm QmW QbcU QBv QXZ Qbz5 Qbz6 Qb8m Qbz8 QbWw QbcG Q9A QO0 Qbgd QbgI QEF QE5 QbWs Qbdr QLV Qas QT Qkq Qb1 Qan QaF QbQ Qap QaG Qft Qzs QaE QaV QoL Q6b QmL QaM QQ QaH Qbc Qac Qai Qb4 Qct QJ Qab Qaj QY QN QG Qaz Qa7 Qdl Q18 Qbu QbJ QbU8 QbnE Qc2g Qc2E QbdE Qbo.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhPZ sel(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE s ev rec ->YcA bs tx msg fence first s ev ->Yqc s ev rec -> (exists tail root stack,YaC s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjM(YEp second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->reached(creation_body second)h Yby en ->Y47 u en mid y r ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YCU s pre ev rec ->Yfn bs tx msg fence first pre ->Q pre ->evaluate(Yby,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgjG en mid ev bs tx msg fence first o ->YhOr s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel ->YhOr s y bs pl rows n bo arr tx log buf address msg fence first lo kb sel/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs y).
Theorem YhPa sel op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YhPZ sel start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhOr s t bs pl rows n bo arr tx log buf address msg fence first lo kb sel.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP Next.
pose proof Old as(Target0&Marks&_).
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhOt s t sel op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(YhJb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->YaX rr ->YhOr s pre bs pl rows n bo arr tx log buf address msg fence first lo kb sel).
{ intros pre rr Prefix Fl0.
destruct(YkK s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.YdI in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YhPY s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys s lower h pre false second rr ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))as(((_& ((Data&_) &_)) &_) &_&Held).
split;[|exact Held].
intros ws item L0 _ _ Rows Cache;exact(conj(proj1 Data L0 Rows)(proj2 Data ws item kb Cache)). }
destruct(YRt h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YBE _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yj pre=Yj en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yox bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj y=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgYZ en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(YhOs s pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sel Before After Y(Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiU pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkK s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa7.YdI in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhJa s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YRT _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgjH en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Qc2h.
Module Qc2i.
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
Import QfZ QQ0 QbZ QT QU Qan Qtt QQ QbF QbFB Qai QJ Qab Qaj QY QN Qc5 QG QTg QbfU Qby Qwr QbiP QD8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem YhPb input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last v,reached nonce s commit u/\Ya u(strlit "addr")ca/\ Tables u/\Yci u bs tx msg fence first ca/\Ytq s u bs tx msg fence first/\ evaluate(commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Ytq s z bs tx msg fence first).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya0 s g bs tx msg fence first E)as Pass.
pose proof(Yca s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(YgoI input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Root U P L Arg K Floor Get ltac:(lia))as(New&Keep&Words).
exact(conj New(YrE s g z _ _ _ _ _(Ywr s g _ _ _ _ _ E)Keep)). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
pose proof(YrE s z u _ _ _ _ _ Own(Yv4 z u _ _ _ _ _ hp top Frame))as Step.
exists u,last,v.
exact(conj At(conj A(conj New(conj(Yca s u _ _ _ _ _ _(fun X R=>proj1(Step X R))Key) (conj Step(conj Body End)))))).
Qed.
End Qc2i.
Module Qc2j.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeO QaD QaB QfZ QbZ QZn QZ QT QU QQ Qab Qaj QkM Qc5 Qat QaT Qae QbE Qa0 QcU QaA QD8.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yep 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YhPc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Ytq s t bs tx msg fence first.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaG created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yqg in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yo stored=Yo row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=Word(Yo stored))in Stored;change(Yl s tx 56=Word(Yo row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ymj s mid 56 "addr" tx(Yo row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yl en tx 56=Word(Yo row))by(change(Yl(Yj en)tx 56=Word(Yo row));rewrite Entry;exact Cell).
pose proof(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yh6 s en hp row(f_equal(@memory 64 F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgUf en bs tx msg fence first addr created_row hp row(Yca s en bs tx msg fence first addr(Ya0 s en _ _ _ _ _ Entry)Safe)Member eq_refl Ce Pe(proj1 RowE))as Query.
intros X RX.
pose proof(Ya0 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf1P en(Yo row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf1S en fin bs tx msg fence first created_row(Yo row)addr(n2w 1)value O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post&Protected&_).
split.
- exact(Ya0 fin(empty_locals mid)bs tx msg fence first Exit X(Yen fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros ptr len Part _ q CellIn.
change(memory(Yj mid)q=memory(Yj s)q).
rewrite Exit,<-Entry.
exact(Protected ptr len q(or_intror Part)CellIn).
Qed.
End Qc2j.
Module Qc2k.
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
Import QfZ Qbfi Qvv Qbfu Qbgn Qbfw QE5 QeA Qas QT Qan QaF Qyf QaE QQ Qba Qac Qai QJ QaU QY QN Qc5 QG Qc2i Qc2j QbiR QD8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem launch_trace input ctxt s0 k d kb(entry z:S)ca lower m bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_start_child)entry ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->storage_layout start d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped entry ->Ybu entry bs pl rows n bo arr tx log builder msg fence first ->Yci entry bs tx msg fence first ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->creation_trace entry ca z ->Ytq entry z bs tx msg fence first.
Proof.
intros D start builder Site Dispatch U P Time Floor Layout SK Before After M T K0 Sp(a&b&c&v0&e&f&A& (Del&_&rv&Done) &B& (Mark&Addr0&val&Mk) &E& (Visit0&Arg&ret&Run) &F).
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta&Ka).
destruct(Ygh0 input ctxt s0 k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv D Site(reached_trans _ _ _ _ _ _ Dispatch Del)eq_refl Layout(path_mapped _ _ _ _ M Del)Ta Ka SK Before After Done)as(Tb&Kb&Step&High&Msg).
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kmark).
pose proof(path_mapped _ _ _ _ M Mark)as Mc.
destruct(YQX c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)as(Tv&Pass0&Hi0&_).
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first v0 e ca E Tv(Yca c v0 _ _ _ _ _ _ Pass0 Kmark))as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit0)as At.
pose proof(path_mapped _ _ _ _ M Visit0)as Me.
pose proof(YaP _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(YhPb input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret D(reached_trans _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Body&End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&Block&_).
destruct(Ykt input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite Block in BG;injection BG as<-.
rewrite<-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
pose proof(YgoL en fin bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)as Write.
refine(YrE entry a z _ _ _ _ _(Ywr entry a _ _ _ _ _ A)_).
refine(YrE a b z _ _ _ _ _(proj2 Step)_).
refine(YrE b c z _ _ _ _ _(Ywr b c _ _ _ _ _ B)_).
refine(YrE c v0 z _ _ _ _ _(YhPc c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)_).
refine(YrE v0 e z _ _ _ _ _(Ywr v0 e _ _ _ _ _ E)_).
refine(YrE e en z _ _ _ _ _ Own _).
exact(YrE en fin z _ _ _ _ _(proj2 Write) (Ywr fin z _ _ _ _ _(eq_trans F End))).
Qed.
End Qc2k.
Module Qc2l.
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
Import QCi QfZ QGK Qbl5 Qbl6 Qzv Qbnm Qbnj QDs Qbni Qdl QbZ Qas QZ QT QcS Qca QcK Qil Qaa Qap QaG Qah QbP QQ QbF Qac Qai Qy5 Qaf QJ Qab QY QN Qc5 QG Qc2Z Qc2a QHP QD8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YhPd sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->Ytq pre entry bs tx msg fence first ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Ycp bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Ready final/\Ytq pre final bs tx msg fence first.
Proof.
intros D start U P Sys Main Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhPP pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yca entry p _ _ _ _ _ _(Ya0 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yghk input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(YrE pre entry p _ _ _ _ _ Prior(Ywr entry p _ _ _ _ _ E))as Initial.
pose proof(YhPQ input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key))as Rel.
refine(YhPM pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(YhPK pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(Yhy(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YfuO input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(YrE pre p t _ _ _ _ _ Initial(Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qc2l.
Module Qc2m.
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
Import QCi Qbnz Qbo0 QGk QbzG Qbg3 QGl Qbg2 Qbl6 QbWw Qxd Qbgn QbZ Qbnh Qag Qb4 Qab Qae Qar QfZ QbgD Qbyy Qbo1 QbzF Qbfu QbmJ Qbl5 Qzv Q18 Qdl QE5 QbWs Qas QZ Qhw QT QU Qb1 Qan QaF Qaa QbQ Qap Qbk QbJ QaE QQ Qbu Qai QzN QJ QaU QY Qc5 QG Qbb Qc2l QD8 Qau QH8.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhPe(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s YeQ z/\evaluate(YeQ,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Yiz z(strlit "csnap"::YfL) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycp bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaE a ev rec/\YaE z ev rec/\ Yqc a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaC a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->YoI s last bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Ytq z last bs tx msg fence first.
Theorem YhPf input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycs s ->YhPe boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhPe.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yghf Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YWY input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:You z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya0 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
split.
{
assert(Keys:forall key,In key Yr3 ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YoI s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgyN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YgzE z bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(Last:YoI s last bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(Ygss s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final last _ Final).
refine(conj(f_equal snd End)(conj _(conj _ _))).
- rewrite Dl,Df,(YbH _ _ _ _ At);exact(YbH _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst End:memory last=memory final). }
exact Last. }
assert(Initial:Ytq z entry bs tx msg fence first).
{ intros X R;split;[exact(proj1 Sw X R)|].
intros ptr len Part _ q Cell.
destruct R as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len Part)as(_&_&Bound0).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold YD in Cell;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YhPd z bs pl rows n bo arr tx log buf msg fence first sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Final).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
refine(YrE z final last _ _ _ _ _ Final(YgQD final last _ _ _ _ _ End _ _)).
- rewrite Dl,Df,(YbH _ _ _ _ At);exact(YbH _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End Qc2m.
Module Qc2n.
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
Import Qbfb QbgD Qbyy Qbo1 QbzF QGM Qbfu QbmJ Qzv QbWs Qhw Qbk QFc QaU Qaj Qnc Qkc Qbb Qc2k Qc2m QD8 Qbl6 Qau QbfW Qbns Qbz4 QbdG Qbdm QXZ Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 Qbl5 Q18 QyV QbzE Qbgj Qdl QbnH QE5 Qas QZ QT QU Qb1 Qwr Qan QaF Qaa Qap QbJ Qft QaE QaV QQ Qba Qbu Qac Qai Qb4 QJ Qab QY QN Qc5 QG Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhPg(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->Ygh1 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycp bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Yqc after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaC after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb -> (YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Ytq after y bs tx msg fence first) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs y).
Theorem YhPh op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YhPe start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhPg start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhPg.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgzF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YghC a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YghW en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgvB input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhJM input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(Yft a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yghp a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
assert(Rel:Ytq a z bs tx msg fence first).
{ refine(YrE a en z _ _ _ _ _ _(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(Yji a en bs tx msg fence first X R(YbH _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
+intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr0 len I)as(_&_&Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold YD in C0;lia. }
assert(EndStep:forall v,Yj y=Yj v ->YoI s v bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ytq z v bs tx msg fence first ->YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ytq a y bs tx msg fence first).
{ intros v E(L&H);split.
- exact(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After v y E L).
- exact(YrE a z y _ _ _ _ _ Rel(YrE z v y _ _ _ _ _ H(Ywr v y _ _ _ _ _ E))). }
destruct(Yggn en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(EndStep z E(conj Dz(Ywr z z _ _ _ _ _ eq_refl)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(YeG z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(EndStep last(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfL ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
apply(Next a z last ev rec ca sender sp m v).
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Contract]|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgB a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yji a en bs tx msg fence first owns R(YbH _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qc2n.
Module Qc2o.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QCm QbeD QbcX QfZ QbcG QEb Q9A Qbca Qbgj Qdl QE5 QEU Qas QT QU Qkq Qb1 Qan Qap Qah QaE Qf8 QQ Qba Qka Qai QJ QaU Qab QY Qnc QN QG Qa7 Qc2K Qc2U Qc2M QGR Qc2G QHf.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhPi sel input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys Yby en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YK6 en x ev ->reached Yby en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycp bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in Ymb pre post bs tx msg fence first sel.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YK6 pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YK6;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgdL s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 pre ws bs item(proj1 Cx)Placed)as(Low&End).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
refine(Y8j pre z post _ _ _ _ _ sel eq_refl _).
refine(YiS pre g z _ _ _ _ _ sel _ _).
{ refine(YhOv pre g _ _ _ _ _ sel(refund_memory pre g _)).
destruct Frame as(Gl&Dom&Byte&Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yet g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhP1 sel input ctxt s0 k g z val lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr).
+assert(Key:Yci g bs tx msg fence first target).
{ refine(Yca en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yji en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia]. }
destruct(YlJ g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhPC sel input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End Qc2o.
Module Qc2p.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbcY QWa QSI QbcG Q9A Qbca QEF Qbwv QE5 QbWs Qas QT QU Qkq Qb1 Qap QaE QaY QQ Qac QJ Qab Qaj Qbv Qae9 QaR QN Qa7 Qc2O QGR Qc2M Qbyz.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Variable sel:word 64->N->Prop.
Theorem creation_warm_packet(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->YyJ x(load_table(memory x)ev 168)ca ->Live ev rec a x ->evaluate(YsG,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ymb x t bs tx msg fence first sel.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout.
destruct(YkK x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold YsG in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YnJ p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YnJ extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
exact(Y8j x z(set_locals(locals x)z)_ _ _ _ _ sel eq_refl(YhP6 sel x z ev rec YnJ p l sh _ bs pl rows n bo arr tx log buf msg fence first M Fr Ga(proj1(proj2 Wa))Lx Enter Body I(ex_intro _ ca(conj Arg Safe)))).
Qed.
Definition YhPj(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Ygg u/\Yj u=Yj post/\ evaluate(YsG,u)=(None,w) /\reached after_sender post YgYx w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ (storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ymb s w bs tx msg fence first sel) /\ record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgYx,w)=(o,final) /\Yj last=Yj final.
Theorem YhPk(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->YyJ post(load_table(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ymb s post bs tx msg fence first sel ->YgYm post last o ->YhPj start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Warm.
destruct(YgZ1 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yil _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:YyJ u(load_table(memory u)ev 168)ca).
{ change(YyJ(Yj u)(load_table(memory(Yj u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
pose proof(Yj6 start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(YhJN s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(YiS s u w _ _ _ _ _ sel(Y8j s post u _ _ _ _ _ sel Eq Held) (creation_warm_packet start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0)).
Qed.
End Loss.
End Qc2p.
Module Qc2q.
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
Import Qbf Qbae Qah QaU QbR Qaj Qnc QCm Qbcb QWa Qbyz Qe5 QbcG QyT Q9A Qbca Qbco Qbnu Qbmo QE5 QEU Qas QT QU QeY Qb1 Qan Qap QaE QQ Qba QYW Qac Qai QJ Qab QY QaR QN QG Qa7 Qc2T Qc2p Qc2M QGR Qc2G QbnH QHf.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YhPl sel ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in 88<=w2n ws ->w2n ws+40<=w2n bs ->Ya1 start ws ->Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ymb en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:Y7 x bs tx msg fence first owns)by(exact(Yji en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YVb x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
pose proof(YaP _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(proj2(YhPB sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Tk Bk))eq_refl(proj1 Ix)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y8j en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YiS en y last _ _ _ _ _ sel(YiS en x y _ _ _ _ _ sel(Ypf en x _ _ _ _ _ sel eq_refl)Keep) (YhOv y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Variable sel:word 64->N->Prop.
Definition YhPm(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YWE v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ (storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ymb s v bs tx msg fence first sel) /\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YWE,v)=(o,final) /\Yj last=Yj final.
Theorem YhPn input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhPj s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->YhPm start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L& (LayoutX&Res) &_&High& (owns&R&Own) &Run&Exit).
destruct(YgZ3 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgZN input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:YsE en z ws bs).
{ exact(Ygyo ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
split.
2:{ refine(Y8j s z v _ _ _ _ _ sel eq_refl(YiS s en z _ _ _ _ _ sel(Y8j s w en _ _ _ _ _ sel eq_refl Res)_)).
exact(YhPl sel ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhg w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhE z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qc2q.
Module Qc2r.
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
Import Qbcq QFf QWa Qbz0 QFY QbcI Q9A QbnH QHf QE5 Qas QZ QU Qap Q7k QaE QQ Qac QJ Qab QY QaR QN Qc2q Qbz1 Qc2G QGR.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Variable sel:word 64->N->Prop.
Definition YhPo(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YIm v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ymb s v bs tx msg fence first sel) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YIm,v)=(o,final) /\Yj last=Yj final.
Theorem YhPp start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhPm s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ymb s v bs tx msg fence first sel) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\Yuw ev rec v last/\refund_path v last) \/YhPo start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZd ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YUd post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:Yuw ev rec v final).
{ refine(YgXo ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykg List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhJS v final ev Fr(conj G(conj D(conj B W))))(YEd final last Exit))].
exact(YvR ev rec v final last Back(YHl ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YUd post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y2c start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJS v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(YiS s v u _ _ _ _ _ sel(proj2 Lv)(YhOv v u _ _ _ _ _ sel(YhJS v u ev Fr Move)))as Held.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj(conj StoredU Held)(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc2r.
Module Qc2s.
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
Import Qbae Qe5 QyT Qbcv Qbmt QEU Qah QaU Qaj Qfv QCm Qbcq QFf QWa Qbz1 Qbz2 Qbcx QbcG Q9A Qbca QE5 QbWs Qas QZ QT QU Qkq Qb1 Qan Qap QaE QQ Qba QYW Qac Qai QJ Qab QY QaR QN QG Qa7 Qc2r Qc2U Qc2M QGR.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YhPq sel input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ymb en x bs tx msg fence first sel) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yj z=Yj last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Yl9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgZp input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhE en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhE mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YVb e bs tx msg fence first target(ex_intro _ owns(conj(YhE en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ exact(Y8j en mid x _ _ _ _ _ sel eq_refl(YiS en e mid _ _ _ _ _ sel(Ypf en e _ _ _ _ _ sel eq_refl) (YhPC sel input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T)))). }
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhg en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(YgwX input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Variable sel:word 64->N->Prop.
Definition YhPr(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ymb s x bs tx msg fence first sel) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl x ev i=Yl post ev i) /\ (exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yj z=Yj exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YhPs input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhPo s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->YhPr start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgZs w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YhPq sel input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbWs.Yj6 start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhE w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx& (Sx&Rx0) &Keep&Rest&Done).
pose proof(conj Sx(YiS s en x _ _ _ _ _ sel(Y8j s w en _ _ _ _ _ sel eq_refl Res)Rx0))as StoredX.
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YUd w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End Qc2s.
Module Qc2t.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD Qju Qbcz Qbd7 Qbd6 QnM QaU Qnu QaJ Qkc QCm Qbcq QFf QWa Qbae Qbz3 Qbd4 Qe5 QbcG QyT Q9A Qbca Qbd8 Qbmo QE5 QbdB QEU Qas QZ QT QU Qkq Qb1 Qan Qap QaE QQ QYW Qac Qai QJ Qab Qaj QY QaR QN QG Qa7 QkM Qc2s QGR Qc2M QbZ Qbnw Qau Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhPt sel ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=YfN o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->YbV o ws item kb bs pl rows n bo arr tx log builder msg fence first ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->Ycb en z bs tx msg fence first ->Ymb en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run.
destruct Layout as(w&q&items&Work&_&Placed&_&Original&_).
destruct(live_cache_unique o ws item w q(proj1 Source)(proj1 Original))as(-> & ->).
pose proof(Yk9 o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(YjX input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(Yft en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgaH input ctxt s0 k en z lower ws hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop&Out).
intros Pass X RX;split;[exact(Pass X RX)|].
intros ptr len q Part _ High Cell0.
destruct RX as(h&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound0).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(Bound0 ptr len Part)as(_&_&Top).
apply(window_low _ _ _ _ _ _ Out);unfold YD in Cell0;lia.
Qed.
Theorem YhPu sel(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ymb s t bs tx msg fence first sel.
Proof.
intros M RM Q A Run X RX.
pose(O:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof(Yi6 s bs tx msg fence first _ X RM RX)as Tables.
destruct(YgZw s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post&Keep).
split;[exact(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len q I _ High Cell;apply(Keep msg);split;[unfold YD in Cell;lia|exists ptr,len;exact(conj(or_intror I)Cell)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Variable sel:word 64->N->Prop.
Definition YhPv(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\Ymb s z bs tx msg fence first sel) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl z ev i=Yl post ev i) /\ (exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem YhPw input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->aligned 3 ca ->YhPr s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->YhPv start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L& (Stored&Res0) &Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.YdI in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\Ymb s u bs tx msg fence first sel/\YsE x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yj b=Yj a ->Ok a ->Ok b).
{ intros a b E(I&H&Px&Band&Keep).
refine(conj(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhE a b _ _ _ _ _ _ E H)(conj(Y8j s a b _ _ _ _ _ sel E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Pm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YVb m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Ygyz ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(YiS s m y _ _ _ _ _ sel Pm(YhPu sel m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write))as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La&Ra&Pa&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(Ygyy ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YiS s a b _ _ _ _ _ sel Pa(YhPt sel ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held))as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Pz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YUd x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qc2t.
Module Qc2u.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qlu QCm QfZ Qzv QTg Qbcu Qe5 QbcG QbfU QyT QEb Q9A Qbca Qdl QbZ Qbcv Qbmt Qbgi Qbmo QE5 QEU Qas QT QU Qb1 Qan Qap Qah QaE Qf8 QQ Qba QYW Qai QJ QaU Qab Qaj QY QaR QN Qkc QG Qae Qa7 Qc2K Qc2U QGR Qau.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhPx sel input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycp bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Ycp bs tx msg fence first u addr/\Live ev rec a u/\Ymb x u bs tx msg fence first sel/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yj g=Yj x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfz g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yca x g bs tx msg fence first addr(Ya0 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgZp input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(YlJ g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(Yft g ev rec St)as(sp&Sp&Low&Cap).
destruct(YgjU input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yet g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgSS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygo g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(YgMW input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(YggV x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgZo s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhE x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycp bs tx msg fence first u addr).
{ apply(YgB z u _ _ _ _ _ addr Keep).
apply(Ymd bs tx msg fence first g z addr Preserve).
exact(YgB x g _ _ _ _ _ addr(Ya0 x g _ _ _ _ _ E)Mode). }
assert(HeldU:Ymb x u bs tx msg fence first sel).
{ refine(YiS x g u _ _ _ _ _ sel(Ypf x g _ _ _ _ _ sel E)_).
refine(YiS g z u _ _ _ _ _ sel _ _).
2:{ intros X RX;split;[exact(Keep X RX)|].
intros ptr len q Part _ HighQ CellQ.
destruct RX as(h&_&_&_&H&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Fit).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yn in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
destruct(Fit ptr len Part)as(_&_&Bound).
apply(fresh_low _ _ _ _ Out);unfold YD in CellQ;lia. }
pose proof Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yet g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygo g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhP1 sel input ctxt s0 k g z val lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr).
+pose proof(Yca x g bs tx msg fence first addr(Ya0 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhPC sel input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Yk9 x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhg x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:YsE g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yet g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygo g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgwQ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Yca x g bs tx msg fence first addr(Ya0 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgwX input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End Qc2u.
Module Qc2v.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ QblL Qbl5 Qe5 Q9A Qdl QE5 QqS Qas QT QDz QU QaF Qap Qyf QaE QQ Qba QJ QN QG Qaz QbZl QbiR QD8.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhPy input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->mapped start ->w2n(YE bs)+64<=w2n log ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycp bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->Ytq u t bs tx msg fence first.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_&Stack&_) & ((Rows&Cache) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct Layout as(ws&item&L&Work&PW&Placed&LL&Cx&Sep&Seed).
destruct Stored as(w&q&items&_&_&Pu&_&Cu&_).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y8J u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
pose proof At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ykt input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Kind:Ynu tx addr \/Yci u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct Kind as[SepKey|Created].
- exact(proj2(YgTP u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg SepKey Run)).
- exact(proj2(YgoL u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Created Run)).
Qed.
End Loss.
End Qc2v.
Module Qc2w.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfR Qbz4 Qbcq QFf Qbz1 QbnH QI5 QCi QWa QbzA Qbl5 Qbl6 Qzv QyV QbzC QbzD QMm Q9A Qbgk Qdl QbZ QE5 QbWs Qas QZ QT QU Qb1 Qan QaF Qaa Qap QaE QQ Qba Qac Qai QJ Qab Qaj QY QaR QN Qkc Qc5 QG Qaz Qc2t QGR Qc2G Qc2M Qc2u Qc2v.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Variable sel:word 64->N->Prop.
Definition YhPz(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycp bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\Ymb s en bs tx msg fence first sel/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl en ev i=Yl post ev i) /\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhQ0 start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycp bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhPv s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->YhPz start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YggO x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YggR u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YUd p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(Y2c start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJS p en ev Fr G)Stored)as Storage.
pose proof(YiS s p en _ _ _ _ _ sel Res(YhOv p en _ _ _ _ _ sel(YhJS p en ev Fr G)))as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymd bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Variable sel:word 64->N->Prop.
Definition YhQ1(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaE after ev rec/\Ymb s after bs tx msg fence first sel/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ You u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycp bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YhQ2 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YhPz s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->exists hit,YhQ1 start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Res&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(YhPx s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu&Ry&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
pose proof(YhPy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as Rel.
destruct(YhJi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgjX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfr u t after bs tx msg fence first Keep(Ya0 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yd0 t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeG t after ev rec Data St)|].
split.
{ refine(Y8j s t after _ _ _ _ _ sel E(YiS s u t _ _ _ _ _ sel(YiS s en u _ _ _ _ _ sel Res Ry)_)).
intros X RX;destruct(Rel X RX)as(Rt&Fix0);split;[exact Rt|intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell)]. }
split;[exact(Yj6 start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Ygss s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QMm.YlR(Yj t)(Yj after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgX t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgB u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qc2w.
Module Qc2x.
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
Import alignment.
Import QbfW Qbns Qbz4 QbdG Qbdm Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 Qbl5 QyV QbzE Qbgj QbnH QZ Qaw Qhh Qwr Qaa QbFL QcB Qba Qih Qc2n Qc2h Qc2o Qc2w Qc2p Qc2q Qc2r Qc2s Qc2t Qc2G QmW QbcU QBv QXZ Qbz5 Qbz6 Qbz8 QbcG Q9A QO0 Qbgd QbgI QEF QE5 QbWs Qbdr Qas QT Qan QaF QbQ Qap QaG QaE QaM QQ QaH Qbc Qac Qai Qb4 QJ Qab QY QN QG Qaz Qa7 Qdl Q18 Qbu Qc2g Qc2E QGR QbdE Qbo.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhQ3 sel op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->YhPg start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhPZ sel start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YhPZ.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Initial.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhPi s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as SenderStep.
pose proof(YhJh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
pose proof(YiS s pre _ _ _ _ _ _ sel(proj2 Initial)SenderStep)as Wpost.
assert(Write:forall ev0 rec0 q,YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev0 rec0(ev0+n2w 112)%w q ->Ymb s q bs tx msg fence first sel ->YhOr s q bs pl rows n bo arr tx log buf address msg fence first lo kb sel).
{ intros ev0 rec0 q((_& ((Data&_) &_)) &_)Res;split;[|exact Res].
intros ws item labels _ _ Rows Cache;exact(conj(proj1 Data labels Rows)(proj2 Data ws item kb Cache)). }
destruct(Ygym _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(YhOw s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(Write ev rec _ LivePost Wpost)Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygae h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydo prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgcD h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgcH h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhPn s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhPk s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Wpost Warm))as Alive.
destruct(YhPp s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(YhOw s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(Write ev rec _ Lv(proj2 Sv))Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycp bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhPs s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(YhPw s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(YhQ0 s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhQ2 s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Wafter&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(YggX after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygyl after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(YhOw s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(conj Step Wafter)Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgUd prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
enough(Ok:(YoI s y bs pl rows n bo arr tx log buf address msg fence first lo kb/\ QD8.Ytq after y bs tx msg fence first) /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs y)).
{ destruct Ok as((Last&Rel) &Err);split;[split;[exact Last|]|exact Err].
refine(YiS s after y _ _ _ _ _ sel Wafter _).
intros X RX;destruct(Rel X RX)as(Ry&Words);split;[exact Ry|intros ptr len q Part _ H0 Cell;exact(Words ptr len Part H0 q Cell)]. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygh3 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YVY _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgcJ _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YqU s after ev rec _ _(proj2(proj2 Chain)) (proj1(Yra _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qc2x.
Module Qc2y.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbmR Qbvo Qbw8 QbWw Qeb QbwW QbwE QbwF QbwC QbwB QmB QA1 QbgI QE5 QcE QT Qaw QZl Qan FrameIterationWork Qa3 Qcj QaE Qbp QaP QQ QaH Qb7 Qai Qay QJ Qgm QY QN QG Qao Qaz QdZ Qar.
Import Qas Qiq QbvH QbwZ Qac Qbwa QbxK Qba Qcm Qbxi QbyL Qno Qbzz QbyM QmW QeD Qbs0 Q6B QbJ QbSI Qc05 Qc0Z Qc00 Qc0c Qc19 QCW Qc1A Qbt3 Qc0a Qc1e Qc26 Qc28 Qc2C Qbbl Qbwg Qc1M Qc2D Qc2E Qc2F Qc2R QbU8 Qb8m QoL QbWs Qab Qcc Qae.
Import ListNotations.
Import Qc2d QbWx Qc2h Qc2x Qc2n Qc2m.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Head:=(Ygn start bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhQ4(x:S):Prop:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ YCK bs pl rows n bo arr tx log buf address msg fence first lo start x/\ Yfn bs tx msg fence first x/\YZ x/\YlF x/\ Yge x bs pl rows n bo arr tx log buf address msg fence first lo/\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)YeE=Some(ValWord kb) /\ storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation RH:=(Yvr(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Lemma YhQ5 cut input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->mapped head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->Y5w start pl ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrj head cut -> (exists depth,YBo 1 head=Some depth) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YhQ4 x) ->YhEN start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDs/\ YhD7 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YhDs head cut.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib OriginHead PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past(depth&Meter)Prior.
assert(Move:YhEb head cut YhQ4).
{ intros a b Pr On Run Next Lt Va Vb Old.
destruct(Yaz YA YR(dec_clock a))as(j&W).
apply NNPP;intro Bad;apply Bad.
assert(Case:YhEj YhDs(dec_clock a)b j).
{ destruct Va as(Ga& (Sep&Bank&Joint) &Ready&Arena&Fuel&Good&kb&Early&Key&Layout).
pose proof(YhEi bs pl rows n bo arr tx log buf address msg fence first lo start head a b j Mh B After Pr Sep Ready Good Run W Old Bad)as Pending.
destruct(Yfo a On)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head a Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Sep,Bank,Layout.
exact(YhF8 input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j D M(Yaa guestAst _ s0 D)U P Sys MainIter Time Sep Bank Fuel Joint SP Nib OriginHead(ex_intro _ driver Path)PL B After O BA Low KeyGap Early Ga Key Older Above Stop Ready Layout Old Bad Arena Good Run W(proj2(proj2(proj1(proj2 Vb))))Pending). }
pose proof(path_mapped _ _ _ _ Mh(Yck head a Pr))as Ma.
destruct(YhFG(dec_clock a)b j Ma Run W Case)as[Finish|Launch].
- destruct Va as(Ga&Boundary&Ready&Arena&Fuel& ((_&Active) &_) &_).
pose proof(proj1(proj2 Vb))as Target.
destruct(Yfo a On)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head a Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Boundary,Target.
refine(YhIP input ctxt s0 k lower sys head a bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address b j D M(Yaa guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo Ga _ Boundary Ready _ Old Target Run Next Finish).
+destruct Boundary as(_& (ev&rec&tail&root&stack& ((E&_) &_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl).
+destruct Boundary as(_&_&Joint).
destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w0&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia.
- destruct Va as(Ga& (Sep&Bank&Joint) &Ready&Arena&Fuel&Good&kb&Early&Key&Layout).
exact(proj1(YhGV start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys a b kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On Sep Bank Joint Ga Ready Good Layout Arena Fuel Old Launch)). }
assert(AtCut:forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut ->source_work YA YR(dec_clock x)=Some j ->YhEj YhDs(dec_clock x)y j ->Head y/\Yb4 start y/\RH y).
{ intros x y j Pr On Run Next End W Case.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Lt:cut<clock x)by lia.
pose proof(YhEc head cut YhQ4 depth Meter Prior Move x Pr On Lt)as Old.
pose proof(Prior x Pr On Lt)as Hist.
destruct Hist as(Gx&Boundary&Ready&Arena&Fuel&Logs&kb&_&_&Layout).
enough(All:Yw9 start y bs tx msg fence first/\ (forall e c older,YaC y e c older ->Y4E y older bs pl rows n bo arr tx log buf address msg fence first lo) /\Yb4 start y/\RH y).
{ destruct All as(Sep&PostTail&Both);split;[exact(conj Sep(conj(Yh5u y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj2 Both))PostTail))|exact Both]. }
destruct(classic(YbS(dec_clock x)y j))as[Finish|Other].
2:{
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
destruct(YhFG(dec_clock x)y j Mx Run W Case)as[Finish|Launch];[contradiction|].
pose proof(YhGV start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On(proj1 Boundary) (proj1(proj2 Boundary)) (proj2(proj2 Boundary))Gx Ready Logs Layout Arena Fuel Old Launch)as History.
assert(Writes:forall ev rec tail,YaC x ev rec tail ->YhOm bs pl rows n bo arr tx log buf address msg fence first lo x y ev rec tail).
{ intros ev rec tail Chain.
refine(YhOu bs pl rows n bo arr tx log buf address msg fence first lo start x y kb ev rec tail Mx B After(proj1 Boundary)Chain Layout Logs Launch _).
intros pc b u en Site Fetch Call Same Kind.
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w G Pos Tick))as Iter.
assert(Fund:YvN start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Layout,Fund.
destruct(classic(w2n b=240 \/w2n b=245))as[Create|NotCreate].
{ pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary)))as J.
pose proof(Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as Ly.
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hlog.
assert(Floor:w2n YG<=w2n bs)by lia.
refine(YhPa _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J(Y8f msg tx x en eq_refl(proj1(proj2 Gx))) (Yox bs tx msg fence first x en eq_refl Ready)Ly Hlog SP _).
refine(YhQ3 _(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After Ly KeyGap _).
refine(YhPh(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After Ly KeyGap _).
refine(YhPf input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Sys Sub Time Floor SP B After Ly Hlog _).
destruct(proj1(proj2 J))as(e&cr&aa&ak&Fr&Lo0&Gap&Stack&_).
exists e,cr;exact(conj Fr(conj Lo0(conj Gap Stack))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Paid].
2:{ exact(YhPV _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap ltac:(tauto)Fetch Call After B(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary))) (Y8f msg tx x en eq_refl(proj1(proj2 Gx))) (Yox bs tx msg fence first x en eq_refl Ready) (Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP). }
refine(YhP9 _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary))) (Y8f msg tx x en eq_refl(proj1(proj2 Gx))) (Yox bs tx msg fence first x en eq_refl Ready) (Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)SP _).
pose proof(Yck head y(prefix_next head x y Pr On Run))as Loop.
destruct(Yme(set_clock k s0)y Yce lower M(Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path Loop))ltac:(lia))as(h&fp&sp& (Hp&_) &_&Hi&_&_&_&Al&_).
exists h;split;[change(Yn(Yj u)h);rewrite<-Same;exact Hp|exact(conj Al Hi)]. }
pose proof(YhNy start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On(proj1 Boundary) (proj1(proj2 Boundary)) (proj2(proj2 Boundary))Gx Ready Logs Layout Arena Fuel Run Launch)as(Origin&BankFn).
pose proof(YhOi start x y lower M ltac:(rewrite Start;exact(Yaa _ _ _ D))U P ltac:(lia) (proj1(proj1(proj1(proj1 Boundary))))ltac:(lia) (fun e r fs C=>let facts:=proj2 History e r fs C in conj(proj1 facts) (proj2(proj1(proj2 facts))))Origin)as PlacedBank.
pose proof Arena as(hp&fp&sp& (Hp&_) &_).
destruct(launch_step bs pl rows n bo arr tx log buf address msg fence first lo start x y hp Mx Hp(proj1(proj1 Boundary))Launch History PlacedBank(fun ev A Diff c r H Cr=>YhNM y c r(YI _ _ _ _ Run Mx) (proj2(Origin ev A Diff r Cr)c H))Writes)as(Sep&Tail).
pose proof(YhOg start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address input ctxt s0 k lower sys cut x y kb D Start M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt Gx Ready Layout Logs(proj1(proj1 Sep))Launch)as Placed.
pose proof(BankFn PlacedBank Placed)as Bank.
split;[exact Sep|split;[exact Tail|split;[exact Bank|]]].
refine(YhKy start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address input ctxt s0 k lower sys cut x y kb j D Start M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt Gx Ready Layout Logs Sep Bank Run W Case _).
contradiction. }
assert(Small:w2n msg+176<=scratchStart).
{ destruct Boundary as(_&_&Joint).
destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w0&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w G Pos Tick))as MainIter.
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Boundary|- *.
assert(Live:Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x).
{ destruct Logs as((_&Active) &_).
destruct Boundary as(_& (ev&rec&tail&root&stack& ((E&_) &_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(YhM4 input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j D M(Yaa guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo Gx Live Boundary Ready Small Old Run Next Finish)as Payload.
pose proof(YhM8 input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j D M(Yaa guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo Gx Live Boundary Ready Small Old Payload Run Next Finish)as Partition.
assert(Full:Yv2(set_clock k s0)y).
{ refine(YhM6(set_clock k s0)head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y lower j M(Yaa guestAst _ s0 D)U P ltac:(lia)Mx Gx Live Fit Small B After LogLow Older(proj1(proj2 Boundary)) (proj1(proj1(proj1 Boundary)))Partition _ Run Next Finish).
exact(Yh83 input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D M(Yaa guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo Gx Live Boundary Ready). }
split.
- exact(YhMy input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j D M(Yaa guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo Gx Live Boundary Ready Small Full Run Next Finish).
- split.
+exact(finish_tail input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j D M(Yaa guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo Gx Live Boundary Ready Small Full Run Next Finish).
+exact(YhHN input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j D M(Yaa guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo Gx Live Boundary Ready(proj1 Full)Small Run Next Finish). }
split.
2:{ refine(YhFF bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first start sys head cut YhDs(proj1 M)Mh Sys Path _).
intros x y j Pr On Run Next End W Case;exact(proj2(proj2(AtCut x y j Pr On Run Next End W Case))). }
intros x y j Pr On Run Next End Gas Sep Bank W Cases.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Lt:cut<clock x)by lia.
pose proof(YhEc head cut YhQ4 depth Meter Prior Move x Pr On Lt)as Old.
enough(Case:YhEj YhDs(dec_clock x)y j).
{ destruct(AtCut x y j Pr On Run Next End W Case)as(H&K&_);exact(conj H K). }
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|[_ Conflict]])].
- now left.
- right;split;[exact NC|exists pc,b;tauto].
- exfalso;exact(YhEU(dec_clock x)(YhEd x(dec_clock x)eq_refl Old)Conflict).
Qed.
End Switch.
End Qc2y.
Module Qc2z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QbXW QG Qb8 QaH Qai Qab QJ Qaf QY QN QT Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q1X QaG QZ Qb2 QbRJ Qb9E QbD QaR.
Theorem YhQ6 input ctxt s0 k b sys fin rv lower bs tx msg fence first owns head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->reached body sys driver head ->Y7 head bs tx msg fence first owns -> (forall ev,YF head ev ->Yad head ev) -> (forall ev,YF head ev ->Yl head ev 112=panSem.Word msg) ->YMT head bs tx msg/\(forall ev,YF head ev ->Ybi head ev msg).
Proof.
intros D start Beacon System Frame U P Exec Cut At Group Buf Slot.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(YgN9 input ctxt s0 k b sys lower D Beacon System Frame Time U P)as(bo&arr&pl&rows&n&bs1&_&_&Run).
destruct(Run fin rv Exec Cut)as(after&last&ev&m&before&returned&out&tx1&log&builder&f&tab&_&Site&Child&Branch&Inc).
destruct Branch as(launch&en&mid&r&h&done_&ret&target&Path&_&_&_&_&_&_&_&_&Head&_&_&_&_&Ix& (rec&acc&store&Fr&Low&Gap&Stack&Linked) &_&_&_&Ptr&_).
assert(h=head)by exact(YYb sys h head(YN _ _ C _ _(reached_trans _ _ _ _ _ _ Beacon System)) (reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Head))At);subst h.
pose proof(proj1 Stack)as Active.
rewrite(Slot ev Active)in Ptr;injection Ptr as<-.
pose proof Group as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof Linked as((hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Bs' &Ts' &_) &_&Links).
rewrite Bs in Bs';injection Bs' as<-;rewrite Ts in Ts';injection Ts' as<-.
split.
- apply(YRL head bs pl rows n bo arr tx log builder msg f tab).
split;[exact Ix|split].
+exists ev,rec,acc,store;exact(conj Fr(conj Low(conj Gap(conj Stack Linked)))).
+exists ev,rec;exact(conj Fr(conj Gap(conj Stack(Buf ev Active)))).
- intros c E;unfold YF in E,Active;rewrite Active in E;now injection E as<-.
Qed.
End Qc2z.
Module Qc30.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qck Qai QaB Qb9 QfF QaH Qaa QpM QY Qab QN QT QJ QG Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb5Q Qb5R Qb5S Qb5X QbqQ QbqX Qbqa Qb6E.
    Import Qbqw Qb5h Qb5i QaM QcA Qib QaB QaH Qck Qaa Qap.
  Lemma YhQ7 {F}(post launch:state 64 F)rec:code post=Yi ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+24<dimword 64 ->caller_path(Ylo "frame_start")Ycj launch prepared post ->forall a,w2n a<scratchStart ->memory launch a=memory post a.
Proof.
intros C Cur Low Room Path.
destruct(YfS _ _ _ _ _ Path)as(z&Prefix&Data);destruct(YXY _ _ _ C Cur Prefix)as(_&Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia.
Qed.
  Import QRA Qb5X.
Lemma YhQ8 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y8v sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n log.
Proof.
intros D start Out Site Time U P Prior Geo J.
pose proof(YetH _ _ _ _ _ _ _ _ Prior)as((Bs&_) &_).
destruct(YeWa input ctxt s0 k sys lower bs tx D(reached_trans _ _ _ _ _ _ Out Site)Time U P Bs(system_builder_storage_key _ _ _ _ _ _ Geo))as(log' &bo' &B80&_&_&G).
destruct(G _ sys(reached_root _ _))as(J' &_).
rewrite J in J';injection J' as ->;exact B80.
Qed.
End Qc30.
Module QZ1.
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
Import Qb9.
Import ProtectedGlobal.
Import Qbd Qa3C QgG Qdc Qfm.
Definition YhQ9(p:prog 64):=match p with DecCall _ _ f _(DecCall _ _ g _ _)=>bool_decide(f=strlit "get_account" /\g=strlit "get_code")|_=>false end.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Local Abbreviation sys_body:= (Yh guestFn_process_unchecked_system_transaction).
Definition YhQA(p:prog 64):=match p with Seq(panLang.Call _ f[]) (DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx" /\g=strlit "ext_code_of")|_=>false end.
Example system_after_record:forallb(cut_entry YiI YhQA YwV)(functions guestAst)=true/\ YfA YiI YhQA YwV QG.entry_call=true/\ YfA YiI YhQA YwV sys_body=false/\ forallb(YaD YhQA Qdc.writer_family)(functions guestAst)=true/\ excludes_site YhQA Qdc.writer_family Yup=true/\ forallb(YaD YhQA YRp)(functions guestAst)=true/\excludes_site YhQA YRp Yq9=true/\ YhQA Yaq=false/\YhQA(Seq Yq9 Ytm)=false/\YhQA sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example ext_floor_checks:forallb(YaD YhQ9 Qdc.writer_family)(functions guestAst)=true/\YFd sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End QZ1.
Module Qc31.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import QjP Qc4 QhF Qqm Qae Qai QG QQ QT QJ Qas QfA.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YhQB {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->YJT s bs pl rows n bo arr ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->forall a,Yf6 pl bo a ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run.
destruct(Ys3 start s t lower M B At U P Time Run)as(base&H&_&_&_&_&Keep).
destruct I as(hp&log&buf&items&r&H' &_&_&_&_&_&_&_&_&Ranges&_).
unfold Yn in H,H';rewrite H in H';injection H' as<-.
assert(Pl:YDn bs pl rows n log bo arr buf pl 64)by(right;left;auto).
assert(Bo:YDn bs pl rows n log bo arr buf bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Ranges _ _ Pl)as PFit;pose proof(Ranges _ _ Bo)as BFit;pose proof(w2n_lt base).
eapply(YeFY s t bs pl rows n log bo arr buf(buf+n2w 64)%w);try lia.
intros b len a Region[Low High];destruct(Ranges _ _ Region)as(L&_&E);apply Keep;lia.
Qed.
End Qc31.
Module Qc32.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qnx Qr5 QFD Qcb Qas QaiF QJh QkI Qc4 QAo Qfv Qave QaY Qan Qb9 QG QN QT QJ QQ Qac QY Qai QU Qab Qah Qaw Qu4 Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import QawK Qc31 QfA Qb8 Qad Qae.
Theorem YhQC input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last hp,reached body sys Yml ready/\evaluate(Yml,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Yn ready hp/\w2n hp<=w2n Yy/\forall a,Yf6 pl bo a ->w2n a+8<=w2n hp/\memory ready a=memory sys a.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEH start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YyN,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YyN mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yil _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycv4 input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6U start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YSp true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot;eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
assert(TimeSys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Bound:w2n bs<=floor).
{ pose proof(proj1(proj2 S))as(idx&hp&key&j&owner&tab&_&_&_&_&_&StartLog&LogEnd&BoEnd&_).
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Stored Sk);lia. }
pose proof Prior as(_&_&_&h0&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
pose proof(YHA bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as EntryCat.
destruct(YeEU bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev D Out(reached_trans _ _ _ _ _ _ Site Visit)EntryCat Bound ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as(PostTables&_).
destruct PostTables as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Ranges).
exists ready,last,h;split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|split;[exact Hp|split;[exact High|]]]]]].
intros a Field;split.
{ pose proof(proj1 S)as(_&_&PE&_);pose proof(proj1(proj2 S))as(ix&hp&key&j&owner&tab&_&_&_&_&_&_&_&BE&_).
pose proof(w2n_lt bs);pose proof(w2n_lt arr).
destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base&len&R& [LowCell HighCell]).
destruct(Ranges _ _(or_introl R))as(_&_&E);lia. }
change(memory post a=memory sys a).
transitivity(memory mid a).
- exact(YeFf input ctxt s0 k b out sys ent post lower bs pl rows n bo arr tx log buf cell directory floor target ev D Beacon Local Out Site Visit Origin Addr S(proj1 EntryCat)(proj2 EntryCat)CellFit BufFit ltac:(lia)Bound Lo ltac:(lia)U P Call PostTime a Field).
- exact(YhQB start sys mid lower bs pl rows n bo arr M Base FreshSite U P TimeSys(proj1(proj2(proj2 S)))Fresh a Field).
Qed.
End Qc32.
Module Qc33.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavf Qr5 Qcb Qas Qb5 Qb9 QSn QMq QQx Qbw QkI Qd7 QaX QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Example system_constructor_catalog_globals:forallb(fun k=>tail_key_check k 6 YIB Yml) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qc32 QfA Qb8.
Theorem YhQD input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg,reached body sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return rv),last) /\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\forall a,Yf6 pl bo a ->w2n a+8<=w2n msg/\memory wrapper a=memory sys a.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(YhQC input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon Local Out Site U P Cut Run S CellFit)as(ready&extlast&h&Ready&Ext&Exit&Cl&Ptr&High&Cells).
destruct(Yd6U YIB Yml Yh5 ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
destruct(Y28 sys ready wrapper h Ms(path_mapped _ _ _ _ Ms Ready)Ptr High Ready Route)as(msg&Name&Low&_&Keep).
exists wrapper,last,msg;split;[exact(reached_trans _ _ _ _ _ _ Ready(YdD _ _ _ _ _ Route))|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Name|]]].
intros a Field;destruct(Cells a Field)as(Fit&Eq);split;[lia|now rewrite Keep by lia].
Qed.
End Qc33.
Module Qc34.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q9v Qcb Qas Qqs QBu QbU QaH Qgi QcZ Qfv Qb9 Qai QaB Qab QU QN QT QJ Qaf QQ QG Qac QY Qah Qaw Qby Qaa QbX Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qc33 QfA Qb8 QavW QavX.
Theorem YhQE input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg before last packet,reached body sys Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\Ya process(strlit "msg")msg/\ forall a,Yf6 pl bo a ->w2n a+8<=w2n msg/\memory process a=memory sys a/\memory before a=memory mid a.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YhQD input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon PlLocal Out Site U P Cut Run S CellFit)as(call&end_&msg&CallSite&Wrap&Frame&Clock&Msg&Cells).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
assert(Time:lower<=clock call)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YeDz wrapper returned msg ptr packet(proj1 Mw)Message Region Field Lo R)as(process&mid&frame&result&z&stop&Process&Body&ResultAt&PostFrame&OP&Results&Final&Name&Room&Prefix&Fit&_).
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
eexists process,mid,frame,msg,_,last,packet.
split;[exact(reached_trans _ _ _ _ _ _ E Process)|split;[exact Body|split;[exact Next|split;[reflexivity|split;[exact Remaining|]]]]].
split;[now rewrite Frame|split;[lia|split;[exact Name|]]].
intros a Cell;destruct(Cells a Cell)as(Low&Eq).
split;[exact Low|split].
- destruct Prefix as[_ _ _ _ _ _ _ _ Keep];rewrite Keep by lia;exact Eq.
- change(memory(Yj returned)a=memory mid a);rewrite Final.
change(memory z a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros off Small Same;subst a;rewrite Yq in Low by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YeE1 result z packet a(ValWord packet)(YN _ wrapper(proj1 Mw)_ _ ResultAt)OP Away Results).
change(memory(Yj result)a=memory(Yj mid)a);now rewrite PostFrame.
Qed.
End Qc34.
Module Qc35.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q9v Qcb Qas QbU QaH Qb9 Qai Qab QU QN QT QJ QQ QG Qac QY Qah Qby QbX Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qc33 QfA Qb8 Qc34 Qaw9.
Theorem YhQF input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yec before -> (forall process mid frame msg,reached body sys Ycq process ->evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) ->Ya process(strlit "msg")msg ->forall a,Yf6 pl bo a ->w2n a+8<=w2n msg ->memory mid a=memory process a) ->forall a,Yf6 pl bo a ->memory before a=memory sys a.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit At Process a Field.
destruct(YhQE input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon PlLocal Out Site U P Cut Run S CellFit)as(entry&mid&frame&msg&prior&last&packet&Entry&E&Seen&_&_&_&_&Name&Cells).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
destruct incorporate_once_checks as(Closed&Scopes&Body).
assert(prior=before)by(exact(ProofBatch0070.Qaw9.YeFF YGU Yec sys prior before Closed Scopes Body eq_refl(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site)))Seen At));subst prior.
destruct(Cells a Field)as(Fit&In&Returned).
rewrite Returned,(Process entry mid frame msg Entry E Name a Field Fit);exact In.
Qed.
End Qc35.
Module Qc36.
Import Base Classical.
Import string.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QJ QQ Qr7 Qbe QHW QaC Qad Qax QaZ QaK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QIg Qbt.
Theorem YhQG {F}(s t:state 64 F)out hp:mapped s ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n out+96<=w2n hp ->w2n hp<=scratchStart ->evaluate(Ybfz,s)=(None,t) ->forall a,w2n a+8<=w2n hp ->a<>(out+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Out Heap Before High Run a Earlier Away.
rewrite retention_checked,evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(eval s YbjJ)as[[[len]| | ]|]eqn:Len;try discriminate Run.
cbn[ValWord]in Run;destruct(negb _)eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as<-;reflexivity. }
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Alloc&Rest& ->).
pose proof(proj1 M)as Code.
rewrite Code in Look.
destruct(Yed _ _ _ _ _ _ _ _ Yey Look)as(bytes&_&Arg& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as CZ.
destruct(Yd8(set_locals ls(dec_clock s))z bytes val Code Arg Alloc)as(dst&H&Fits&Bound& -> &Mem&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst))in H;rewrite Heap in H;injection H as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st)in*end.
destruct(Ya5 _ _ _ _ Rest)as(mid&Copy&Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(YI _(set_locals ls(dec_clock s))_ _ Alloc);exact M. }
assert(Dst:eval copy_start YbjK=Some(ValWord hp)).
{ unfold copy_start;cbn[YbjK eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start YbjJ=Some(ValWord len)).
{ unfold copy_start;cbn[YbjJ eval lookup_kvar set_var set_locals locals]in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(YbjQ YbjK _ YbjJ copy_start mid hp len Mcopy Dst Ln High Copy)as(Outside&Loc).
assert(OutM:Ya mid(strlit "out")out).
{ unfold Ya;rewrite Loc;unfold copy_start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(YbjL 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold YbjL;exact(Ybj mid _ _(n2w 40)OutM). }
assert(Value:eval mid YbjK=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(YbT _ _ _ _ _ _ OutAt Value Store)as(_&_&Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
change(memory u a=memory s a);rewrite Other.
- rewrite Outside;[exact(f_equal(fun m=>m a)Mem)|left;lia].
- congruence.
Qed.
End Qc36.
Module Qc37.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf QdD Qeq Qav Qfm Qgi Qel QdR QD0 QHW Qow Qai QG Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaDg Qc36.
Import QbI QOT Qav Qkx QaZ.
Lemma YhQH {F} (s t:state 64 F)r a:code s=Yi ->evaluate(Ybfx,s)=(r,t) ->memory t a=memory s a.
Proof.
intros C Run;refine(Yh0 Ybfx s a C _(Ybfx,s)(reached_root _ _)eq_refl r t Run).
split;intros;exfalso;match goal with H:reached Ybfx s ?q ?st|- _=>pose proof(YaR _ _(proj1 settlement_release_writes)Ybfx s q st C(eq_refl:excludes_site YdJh Yeih Ybfx=true)H)as Bad;discriminate Bad end.
Qed.
Theorem YhQI {F} (start before finish:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybfy before ->lower<=clock finish ->evaluate(Ybfy,before)=(None,finish) ->exists out floor,Ya before(strlit "out")out/\ FLOOKUP(globals before)(strlit "heap_ptr")=Some(ValWord floor) /\w2n out+96<=w2n floor/\ forall a,w2n a+8<=w2n floor ->a<>(out+n2w 40)%w ->memory finish a=memory before a.
Proof.
intros M B Earlier Saved ParentAt Bound Run;pose proof(proj1 M)as C.
rewrite system_copy_pair_shape in Run;destruct(Ya5 _ _ _ _ Run)as(s&Copy&Release).
pose proof(evaluate_clock _ _ _ _ Release)as ReleaseTime.
assert(CopyAt:reached QG.entry_call start Ybfz before).
{ rewrite system_copy_pair_shape in ParentAt;eapply reached_child;[exact ParentAt|apply seq_left_run]. }
destruct(YbgX QG.entry_call start C eq_refl eq_refl _ _ ParentAt)as(flag&Check&Trace).
destruct(Trace(Ybjo flag Check))as(out&entry&returned&tail&caller&Out&Entry&Return&Time&Code&Global&Conditions&Tail).
pose proof(evaluate_clock _ _ _ _ Copy)as ClockCopy.
pose proof(YbjF _ _ _ Return)as ClockWrapper.
destruct(YbjE start entry lower M B Earlier Saved Entry ltac:(lia))as(hp&fp&sp& (Heap&_) &_&High&_).
pose proof(YzA entry returned(ValWord out) (YN _ _ C _ _ Entry)Return)as(base&Same&Hp&_).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:YkB(YlB(w2n out+96))caller).
{ unfold YkB;rewrite Global.
exact(YbjH entry returned out(YN _ _ C _ _ Entry)Heap High Return). }
assert(TailCopy:reached tail caller Ybfz before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(Ybjn tail caller before Ybfz(w2n out+96)Code Conditions Init TailCopy(proj1 output_retention_observer_checked))as(floor&AtFloor&Lower&Upper).
exists out,floor;split;[exact Out|split;[exact AtFloor|split;[exact Lower|intros a Older Away]]].
rewrite(YhQH s finish None a ltac:(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact(YN _ _ C _ _ CopyAt))Release).
exact(YhQG before s out floor(path_mapped _ _ _ _ M CopyAt)Out AtFloor Lower Upper Copy a Older Away).
Qed.
End Qc37.
Module Qc38.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qow Qai QG Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qc37 QaNm QaCw Qa1 QcL Q9S Qk6 Qvb QaB QbC Qae Qaa.
Theorem YhQJ {F} (start s t:state 64 F)lower out a ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")out -> (forall hp,Yn s hp ->w2n out+96<=w2n hp ->w2n a+8<=w2n hp) ->(forall hp:word 64,w2n out+96<=w2n hp ->a<>(out+n2w 40)%w) ->lower<=clock t ->evaluate(Yn5,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M B U P At Out Older Away Time Run.
pose proof Run as Initial;rewrite system_mark_definition in At,Run.
destruct(YbO9 _ _ _ _ _ _ _ _ _ At Run)as(mark&last&MarkRead&GuardSeq&Body&Mem).
rewrite Mem;destruct system_guard_sequence as(q&Q);rewrite Q in GuardSeq,Body.
destruct(YaG _ _ _ _ _(eq_refl:falls_through Ybg5=true)Body)as(mid&Guard&Done).
pose proof(return_state _ _ _ _ Done)as ->;change(memory mid a=memory s a).
assert(GuardAt:reached QG.entry_call start Ybg5(set_var(strlit "system_mark")mark s))by(eapply reached_child;[exact GuardSeq|apply seq_left_run]).
destruct system_guard_definition as(g&G);rewrite G in GuardAt,Guard.
destruct(YrC _ _ _ _ Guard)as[(w&E&NZ&Take)| ->];[|reflexivity].
pose proof(branch_run g Ybg4 panLang.Skip _ w E)as Edge.
assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|reflexivity]).
rewrite Z in Edge.
pose proof(reached_child _ _ _ _ _ _ GuardAt Edge)as LenAt;rewrite system_len_definition in LenAt,Take.
destruct(YwI _ _ _ _ _ _ _ _ LenAt Take)as(v&finish&_&Pair&Copy& ->).
lazymatch type of Copy with evaluate(_,?before)=_=>set(cut:=before)in*end.
assert(Floor:lower<=clock finish).
{ destruct(Qa1.returned_decl _ _ _ _ _ _ _ Run)as(m&end_&Ev&R&Eq).
rewrite MarkRead in Ev;injection Ev as<-. rewrite Q in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite<-G in Guard;rewrite Guard in R.
pose proof(return_state _ _ _ _ R)as End;rewrite Eq,End in Time;exact Time. }
destruct(YhQI start cut finish lower M B U P Pair Floor Copy)as(ptr&hp&Name&H&Fit&Kept).
assert(Ptr:Ya cut(strlit "out")out)by(unfold cut,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
unfold Ya in Name,Ptr;rewrite Ptr in Name;injection Name as<-;apply Kept;[exact(Older hp H Fit)|exact(Away hp Fit)].
Qed.
Theorem YhQK {F} (start s t:state 64 F)lower out a ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")out ->w2n a+8<=w2n out ->lower<=clock t ->evaluate(Yn5,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M B U P At Out Older Time Run.
apply(YhQJ start s t lower out a ret M B U P At Out);try assumption.
- intros;lia.
- intros hp Fit Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc38.
Module Qc39.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaCw Qc38 Qcw QhB Qex Qaq Qai Qag Qeh Qb5 QU Qae Qad QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhQL:=Eval vm_compute in call_closure 5000[] (map strlit["alloc";"memcpy";"scratch_release";"frame_mem_release"]).
Definition YhQM f:=existsb(fun name=>bool_decide(name=f))YhQL.
Definition YhQN:= [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example system_mark_global_checks:forallb(fun k=>keeps_key k YhQM Yn5&&forallb(Qag.entry_ok k YhQM)(functions guestAst))YhQN=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhQO {F}(start s t:state 64 F)lower out hp ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")out ->Yn s hp ->Yt2 hp ->evaluate(Yn5,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ memaddrs t=memaddrs s/\be t=be s/\ (forall k,List.In k YhQN ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,w2n a+8<=w2n hp ->a<>(out+n2w 40)%w ->memory t a=memory s a).
Proof.
intros M Base Releases Pairs At Out Ptr Valid Run Cut.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(Yie Yn5 s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _) (proj1(proj2 Valid)))))Run)as(top&Top&Grow).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base) (Yn5,s)At eq_refl _ _ Run Logic.I(N.le_0_l _) (ex_intro _ hp(conj Ptr Valid)))as(ptr&H&_&_&Align).
unfold Yn in Top;rewrite Top in H;injection H as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[exact Top|split;[exact Align|split;[exact Grow|split;[exact Dom|split;[exact Byte|split]]]]].
- intros k In.
pose proof((proj1(forallb_forall _ _))system_mark_global_checks k In)as Checks.
apply Bool.andb_true_iff in Checks as(Body&Callees).
exact(Yao _ _ Callees(Yn5,s)Code Body _ _ Run).
- intros a Older Away.
refine(YhQJ start s t lower out a ret M Base Releases Pairs At Out _ _ Cut Run).
+intros stop Hstop _;unfold Yn in Hstop,Ptr;rewrite Ptr in Hstop;injection Hstop as<-;exact Older.
+intros;exact Away.
Qed.
End Qc39.
Module Qc3A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qag QQ Qaf QJ QN QT Qab QU Qai QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qas Qat QdO QfS Qae Qa9 QaQ QeP QZ Qaa.
Import panLang.
Import Qc39 QaCw Qex QJ Qaf Qae Qaa.
Example mark_keeps_bo:keeps_key(strlit "bo")YhQM Yn5=true/\ forallb(Qag.entry_ok(strlit "bo")YhQM)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhQP {F}(start s t:state 64 F)lower out hp ret bo arr idx bs pl rows n:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")out ->Yn s hp ->Yt2 hp ->w2n out+48<=w2n hp ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->YeAg s pl rows n bs ->YpS s bo(w2n arr+128)[(56,arr);(64,idx)] ->evaluate(Yn5,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YeAg t pl rows n bs/\YpS t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros M B U P Site Out H Valid Room Earlier BsEnd(Bs&PlLow&PlEnd&Rlo&Rend&Row&Count) (Bo&BoEnd&_&Fields)Run Cut.
destruct(YhQO start s t lower out hp ret M B U P Site Out H Valid Run Cut)as(top&Top&Al&Range&Dom&Byte&Names&Keep).
assert(Word:forall(ptr:word 64)off,w2n ptr+off+8<=w2n out ->Yl t ptr off=Yl s ptr off).
{ intros ptr off Lo;unfold Yl;apply Keep.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia. }
split.
- split;[rewrite Names by(now left);exact Bs|];repeat split;try assumption;rewrite Word by lia;assumption.
- split;[rewrite(Yao _ _(proj2 mark_keeps_bo)(Yn5,s)(YN _ _(proj1 M)_ _ Site)(proj1 mark_keeps_bo)_ _ Run);exact Bo|].
split;[exact BoEnd|split;[exists top;split;[exact Top|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit&D&Value);split;[exact Fit|split;[now rewrite Dom|]].
change(Yl t bo off=panSem.Word v);rewrite Word by lia;exact Value.
Qed.
End Qc3A.
Module Qc3B.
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
Import Qat QbV QbO Qa0 Qc2 Qau QfS Qae QaJ QBX QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq QoW QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN QQ QbO Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbm QbE Qdq Qa0 Qa9 QaR QqA.
Theorem YhQQ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top msg fence first owns packet bytes:mapped s ->YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n msg+176<=w2n packet ->ceiling<=w2n packet ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YFP t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)Ptr Stop Grow Tables Own Packet Ceiling Accounts K Dom Byte Write.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
destruct Tables as(hh&os&fs&ws&Hh&Al&Max&Before&TxEnd&Fence&Msg&FF&_&_&Bo&Tx&Warm&Gr&ND&Bounds).
change(Yn s hh)in Hh;unfold Yn in Hh;rewrite Ptr in Hh;injection Hh as<-.
assert(Full:forall r,List.In r(os++fs) ->Ybl s hp r/\Yau owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(Yif s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply(proj1(Full r(in_or_app _ _ _(or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply(proj1(Full r(in_or_app _ _ _(or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base&W&Wide&Live) &Far).
destruct(YcE s hp _ _ _ _ Live Base Wide b len Seg)as(_&_&End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_&_&_&_&_&Cat).
pose proof(Ywb s hp dir parts records zones floor Cat Floor b len Piece).
destruct(Yon s hp dir parts records zones Dir b len Piece)as(_&_&End);pose proof(proj1 Reads b len Piece);apply Write;[lia|left;lia]. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(proj2 Reads index Name(conj Base(conj W(conj Wide Live)))b len Seg);destruct(Ydw s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|left;lia]. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YlZ s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in*;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(YeDn s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qc3B.
Module Qc3C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QcM QG QaiF Qcd QQ Qah Qaf QJ QN QT Qac Qab QY QU Qaw Qai Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qas Qat QdO QfS Qan Qa9 QaQ QeP Qaa.
Import panLang.
Import Qc39 QaCw Qex QY QJ Qaf Qaa Qb3s Qc3A Qt5 Qcd.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QqA QaR Qawl Qc39 Qb3 QaD QLc QaU.
Theorem YhQR input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys Yn5 mark ->evaluate(Yn5,mark)=(Some(panSem.Return rv),last) ->Yj fin=Yj last ->system_builder_geometry sys bs tx arr buf floor ->YE9 sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->Ya mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->YeAg mark pl rows n bs ->YpS mark bo(w2n arr+128)[(56,arr);(64,idx)] ->w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in Y7 mark bs tx msg fence first owns ->YAv mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->YbR fin bo arr pl rows n bs cell.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0&key&j&owner&tab&_&_&_&_&_&_&_&_&_&Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as<-.
pose proof Read as(_&_&Sponge&_).
assert(Valid:Yt2 hp).
{ unfold Yt2;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(Yaa _ _ _ D)as Base.
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(YhQP start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay&OutF).
destruct(YhQO start mark last lower out hp rv M Base U P Site Out H Valid Done CutLast)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n out \/w2n out+(w2n stop-w2n out)<=w2n a) ->memory last a=memory mark a).
{ intros a Small Away;apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YeDq mark last bs tx msg fence first hp top owns out _ Tables H Top AlTop Span Msg Own(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Same)as Tlast.
pose proof(YeDs mark last bs pl rows n bo arr tx log buf cell directory floor hp top msg fence first owns out _(path_mapped _ _ _ _ M Site)Catalog H Top(proj1 Span)Tables Own Msg(Names _(or_intror(or_intror(or_introl eq_refl))))(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Dom Byte Same)as C.
pose proof(YpV last bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first out stop Tlast)as G.
destruct(Ym5 input ctxt s0 k sys _ sys D Sys(reached_root _ _))as(b&B&Key).
rewrite Bs in B;injection B as<-.
pose proof(YN _ _(proj1 M)_ _ Sys)as Code.
assert(Mlast:mapped last).
{ destruct(evaluate_invariants _ _ _ _ Done)as(DomLast&_&_&_&_&_&CodeLast&_).
pose proof(path_mapped _ _ _ _ M Site)as Mmark;split;[rewrite CodeLast;exact(proj1 Mmark)|rewrite DomLast;exact(proj2 Mmark)]. }
apply(Yx6 last fin bo arr pl rows n bs cell Mlast Frame).
refine(YeGC sys last bs pl rows n bo arr tx log buf cell directory floor oldidx idx(w2n top)msg fence first Geo Journal Key Bs Log _ OutF Pay G C).
intros key0 Member;change(FLOOKUP(globals(Yj last))key0=FLOOKUP(globals sys)key0).
rewrite<-Frame;exact(Yenh sys fin rv Code Run key0 Member).
Qed.
End Qc3C.
Module Qc3D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QcM QG QaiF QQ Qah QJ QN QT Qab QY QU Qaw Qai Qan QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qas Qat QdO QfS Qan Qa9 QaQ QeP QZ.
Import panLang.
Import QaCw Qex QY QJ Qb3s Qc3A Qt5.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaR Qb3 QaD QLc QaU Qc3C QZ.
Theorem YhQS input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys Yn5 mark ->evaluate(Yn5,mark)=(Some(panSem.Return rv),last) ->Yj fin=Yj last ->system_builder_geometry sys bs tx arr buf floor ->YE9 sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->Ya mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->YeAg mark pl rows n bs ->YpS mark bo(w2n arr+128)[(56,arr);(64,idx)] ->w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in Y7 mark bs tx msg fence first owns ->YAv mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->YbR fin bo arr pl rows n bs cell/\Yl fin bo 64=panSem.Word idx.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0&key&j&owner&tab&_&_&_&_&_&_&_&_&_&Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as<-.
pose proof Read as(_&_&Sponge&_).
assert(Valid:Yt2 hp).
{ unfold Yt2;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(Yaa _ _ _ D)as Base.
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(YhQP start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay&OutF).
split.
- exact(YhQR input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower D U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext Tables Catalog).
- destruct OutF as(_&_&_&ReadFields).
destruct(ReadFields 64 idx(or_intror(or_introl eq_refl)))as(_&_&Count).
unfold Yl;rewrite(f_equal(@memory _ _)Frame:memory fin=memory last);exact Count.
Qed.
End Qc3D.
Module Qc3E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QcM Qag QJ QN QT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qas Qat QdO QfS Qa9 QaQ QeP QZ Qt5 QgG QJ Qab Qbb.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QfA QaR.
Theorem YhQT {F}(en mark:state 64 F)bs pl rows n bo arr tx buf floor oldidx msg fence first owns:code en=Yi ->reached body en QaCw.Yn5 mark ->system_builder_geometry en bs tx arr buf floor ->Y7 mark bs tx msg fence first owns ->YeAg en pl rows n bs ->YE9 en bo arr oldidx -> (forall a,Yf6 pl bo a ->memory mark a=memory en a) ->YeAg mark pl rows n bs/\YpS mark bo(w2n arr+128)[(56,arr);(64,oldidx)].
Proof.
intros C At[Buf Order K End Al High Floor] (hp&old&fresh&warm&H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bmark&_) (Bs&P&PE&R&RE&Row&Count) (h&key&j&owner&tab&_&_&_&_&_&_&_&_&Out&_)Keep.
split.
- split;[exact Bmark|];repeat split;try assumption;unfold Yl;rewrite Keep by(unfold Yf6;cbn[List.In];tauto);assumption.
- destruct Out as(Bo&Bound&_&Fields).
assert(Bname:FLOOKUP(globals mark)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ exact(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yoq body=true)At)). }
split;[now rewrite Bname|split;[exact Bound|split;[exists hp;split;[exact H|lia]|]]].
intros off v I;destruct(Fields off v I)as(Fit&Dom&Read);split;[exact Fit|split;[now rewrite(YbH _ _ _ _ At)|]].
unfold Yl;rewrite Keep;[exact Read|].
unfold Yf6;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto.
Qed.
End Qc3E.
Module Qc3F.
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
Import QQ QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qax Qac QhI QaB QbY Qab Qat QfS Qa9.
Import alignment.
Import QeO Qic QbX Qq9 QkI QtT QtV Qbj.
Lemma returning_ext_target {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Y80,s)=(Some(panSem.Return ret),t) ->exists target,Ya s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y80),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&u&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(YfI arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import QFe QAo.
Theorem YhQU input ctxt s0 k sys fin ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->exists mid mark after target,evaluate(Qc4.fresh_tx_call,sys)=(None,mid) /\ Ya sys(strlit "target")target/\Yj mark=Yj mid/\Ya mark(strlit "addr")target/\ evaluate(Yep 8 "addr",mark)=(None,after) /\ reached(Yh guestFn_process_unchecked_system_transaction)sys(Yoe(Yh guestFn_get_account_optional))after/\ exists result value,evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\Yd6L sys result fin target ret.
Proof.
intros D start At Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yaa _ _ _ D)as Bs0.
change(evaluate(Seq Qc4.fresh_tx_call Y80,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(YaG Qc4.fresh_tx_call _ _ _ _ eq_refl Run)as(mid&Fresh&Tail).
assert(R:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(YI _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret(proj1 Mm)Tail)as(target&Key).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Ydh sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y80),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y80 mid)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(YMU _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(Ycu2 _ _ _ _ target ev SiteEx(proj1 Mm)eq_refl Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
assert(Done:Yd6K sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs1&b1&ls1&rt1&val1&end1&last1&A1&L1&E1&T1&Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as<-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as<- <-;change(evaluate(Yml,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(Yml,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as<-;now rewrite Close.
}
assert(Cont:Yd6L sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
exists mid,mark,after,target;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact AfterAt|exists result,value;auto]]]]]].
Qed.
End Qc3F.
Module Qc3G.
Import QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QaL Qaa QG QfM.
Local Opaque guestAst Yi.
Import Qe7.
Import lemmas.
Import Qaw QU Qaa QhI Qan Qag QbY Qab Qbi Qat QfS QbV Qa0 QdY Qeg Qa9 Qj8.
Import alignment.
Import QeO QhX QbX QtT QtV Qbj QAo QyI QBM Qc7 Qc3F Q6s QjP QZ1 Qv2 Qaa QaRU QEv Qe7 Qy4 QaYa QhU.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem YhQV input ctxt s0 k sys fin lower bo off ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->exists st last rv target,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\Ya st(strlit "addr")target/\ memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w/\(exists owner tab stop,Yt6 st owner tab stop/\w2n bo+88<=w2n owner/\w2n owner+72<=w2n tab/\YaJ(w2n stop)(globals st) /\Yn sys owner/\block_prefix_frame sys st owner) /\exists result,Yj result=Yj last/\Yd6L sys result fin target ret.
Proof.
intros D start At U P Cut Run Name Small;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YhQU input ctxt s0 k sys fin ret D At Run)as(mid&mark&after&target&Fresh&Target&Frame&Addr&Mark&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.QyI.YcbH start sys mid mark after target M(Yaa _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycuf _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner));rewrite Entry;exact Ts).
assert(Hp2:Yn second hp)by(change(Yn(Yj second)hp);rewrite Entry;exact H).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ycuq start sys mid mark after second st target lower owner hp M(Yaa _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Ts2 Hp2 U P Time)as(Old&Keep).
destruct(YdJ9 _ _ start sys lower system_after_record M(Yaa _ _ _ D)U P At Time)as(b&h&G&Hp&BoLo&BoFit&Cap).
rewrite Name in G;injection G as<-;unfold Yn in Old;rewrite Old in Hp;injection Hp as<-.
assert(Sponge:112<=w2n YG)by(vm_compute;discriminate).
destruct(Keep ltac:(lia))as(_&_&_&Words).
assert(Pos:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;pose proof(w2n_lt owner);lia).
assert(Word:memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w)by(apply Words;lia).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydh second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto)ltac:(change(48<=72);lia))as(ct&limit&Row&Gap&Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(Yao(strlit "ts")setter_member(proj1(YcRv _(or_introl eq_refl))) (Yep 8 "addr",second) (proj1 Ms)eq_refl _ _ Second);exact Ts2. }
assert(Rs:YCS st owner ct limit code_row).
{ apply(YcbF second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first[change(48<=72);lia|unfold YlI;lia|change(Yan(Yj second)owner 8 src);rewrite Entry;exact Src|change(YJV(Yj second)frontier src 20 24);rewrite Entry;exact Live|change(YCS(Yj second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:YaJ(w2n limit)(globals st)).
{ apply(Ycui(w2n limit)_(proj1 mark_heap_checks)second st _ Ms ltac:(exists hp;split;[exact Hp2|lia])Second Logic.I). }
exists st,last,rv,target;split;[exact St|split;[exact Read|split;[lia|split;[exact AddrS|split;[exact Word|split]]]]].
- exists owner,ct,limit;split;[exact(conj TsS Rs)|split;[lia|split;[lia|exact(conj Credit(conj Old(Keep ltac:(lia))))]]].
- exists result;auto.
Qed.
End Qc3G.
Module Qc3H.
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
Import QG QJ Qav QQ Qan QcB QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9 Qv2 Qaf QaI.
Import Qv0 Qai ProtectedGlobal.
Import QJb Qbz Qc1 Qag Qa3C QgG Qdc QdD Qeq QdC Qahh QY QZ1 Qc7.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YhQW(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional" \/f=strlit "memeq" \/f=strlit "htab_get") |_=>false end.
Example lookup_workspace_sites:forallb(YaD YhQW Qdc.writer_family)(functions guestAst)=true/\ YhQW after_block_read=true/\YhQW(Yh guestFn_get_code)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhQX {F} p0(start sys en:state 64 F)lower bo:YhQW p0=true ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start sys_body sys ->reached sys_body sys p0 en ->lower<=clock en ->FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->YkB(YlB(w2n bo+88))en/\w2n YG<=w2n bo/\ exists key buf,w2n key+64<=w2n bo/\w2n buf+64<=w2n bo/\forall p st,reached p0 en p st ->FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)YaF=Some(ValWord buf) /\ Yb5 st YcZ YcY YG.
Proof.
intros Observe M B U P Root Visit Time Name;pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(T:lower<=clock sys)by(pose proof(Yas _ _ _ _ Visit);lia).
destruct(YS9 _ _ start sys lower system_after_record M B U P Root T)as(b&init&Bo&I&Hp&From).
rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yoq sys_body=true)Visit)),Bo in Name;injection Name as Eq;subst b.
destruct(YdJ9 _ _ start sys lower system_after_record M B U P Root T)as(b&h&G&H&Front&Room&Cap).
rewrite Bo in G;injection G as Eq;subst b.
split;[refine(Yqf YhQW sys_body sys en p0(w2n bo+88) (proj1 lookup_workspace_sites)C(proj2 ext_floor_checks)_ Visit Observe);exists h;auto|].
split;[exact Front|].
destruct(YdJC start init bo M B I Hp)as(key&KLow&K).
destruct(YdJB start init bo M B I Hp)as(buf&NLow&N).
exists key,buf;split;[exact KLow|split;[exact NLow|intros p st At]].
pose proof(QY.reached_trans _ _ _ _ _ _ From(QY.reached_trans _ _ _ _ _ _ Visit At))as Path.
exact(conj(K _ _ Path)(conj(N _ _ Path)(YdXn start init st Yaq p M B eq_refl I Path))).
Qed.
End Qc3H.
Module Qc3I.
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
Import QPP QG QQh Qow Quj QbX QaW Qaem QbB Qgi QQU Qa5 Qav QAc Qbd Qdy Qkx Qa69 QhI QbN Qbg Qbs QaI.
Example receipt_call_dominates_merge:forallb(cut_entry YRa YKe(fun _=>true))(functions guestAst)=true/\ YfA YRa YKe(fun _=>true)QG.entry_call=true/\ YfA YRa YKe(fun _=>true)YdJb=false/\ Ye1 YRa QG.entry_call=[YcT] /\ incoming_slot YKe(strlit "out")Yee=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque guestAst Yi Yee YdJb Ybk.
Theorem YhQY {F}(start before:state 64 F):code start=Yi ->reached QG.entry_call start YdJb before ->exists site ls ret out,let en:=set_locals ls(dec_clock site)in let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in reached QG.entry_call start YcT site/\ QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybk ls One/\ evaluate(Ybk,en)=(Some(panSem.Return(ValWord out)),ret) /\ reached QG.entry_call start Ybk en/\reached QG.entry_call start Yee caller/\ reached Yee caller YdJb before/\Ya before(strlit "out")out/\clock before<=clock ret.
Proof.
intros C At;destruct receipt_call_dominates_merge as(Closed&Root&Bad&Only&Slot).
destruct(Yfu _ _ _ Closed _ _ _ _ C Root Bad At)as(p&site&Tag&Seen&Path).
pose proof(Yc7 _ _ _ _ _ C Seen Tag)as In;rewrite Only in In;destruct In as[<-|[]].
pose proof(YN _ _ C _ _ Seen)as Cs.
destruct system_out_excludes_transaction as(Ex&_&Mark&_).
destruct(Ya3 _ _ _ _ Path)as[(E&_)|(q&caller&Edge&Tail)];[rewrite<-E in Mark;discriminate Mark|].
unfold YcT in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ Ex _ _ _ _ _ _ Cs H(eq_refl:YzD(strlit "process_message_call")=true))as No end.
pose proof(YaR _ _ Ex _ _ _ _(YfE _ _ _ _ Cs Edge)No Tail);congruence.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as(vs&A&L&_)end.
unfold lookup_code in L;rewrite Cs,output_wrapper_decl in L;destruct(_&&_)%bool in L;[injection L as Body Loc Shape;subst|discriminate].
destruct(YfI val ltac:(congruence))as(out& ->).
pose proof(YfE _ _ _ _ Cs Edge)as Cc.
pose proof(YX0 _ _ Ex _ receipt_spine_checked _ _ _ Cc Tail Mark)as Way.
pose proof(Yazv _ _ _ _ _ _ Way Slot)as Name.
match goal with H:QJ.entry_call _ _ _ _ ?ls _,R:evaluate(_,_)=(Some(panSem.Return _),?ret) |- _=>exists site,ls,ret,out end;cbn zeta;split;[exact Seen|split;[assumption|split;[assumption|split;[eapply reached_child;[exact Seen|eapply bound_run;eassumption]|]]]].
split;[eapply reached_child;eassumption|split;[exact Tail|split;[unfold Ya;rewrite Name;apply YaS|exact(Yas _ _ _ _ Tail)]]].
Qed.
End Qc3I.
Module Qc3J.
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
Import QN QT QaQ QiF Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qnj QG Qha QgV Qaem Qow.
Import alignment.
Import Qav QhI QaM Qdx Qha QgG QgI Qa7 QgV QkI QaX Qb9 Qbd Qdc.
Definition YhQZ(p:prog 64):=match p with|DecCall _ _ f[] (Seq(Store _(Var Global g))_) =>bool_decide(f=strlit "te_new") &&bool_decide(g=strlit "vm_system_address") |_=>false end.
Example system_environment_after_record:forallb(cut_entry YiI YhQZ YwV)(functions guestAst)=true/\ YfA YiI YhQZ YwV QG.entry_call=true/\ YfA YiI YhQZ YwV Yml=false/\ forallb(YaD YhQZ Qdc.writer_family)(functions guestAst)=true/\ excludes_site YhQZ Qdc.writer_family Yup=true/\ forallb(YaD YhQZ YRp)(functions guestAst)=true/\excludes_site YhQZ YRp Yq9=true/\ YhQZ Yaq=false/\YhQZ(Seq Yq9 Ytm)=false/\YhQZ Yml=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qc3J.
Module Qc3K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import QaB Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QyI QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg.
Theorem YhQa {F}(s t:state 64 F)hp owner tab stop buf ret a:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yt6 s owner tab stop ->88<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->w2n buf+52<=w2n a ->w2n a+8<=w2n owner ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor AfterKey Older Run;pose proof(YI _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun mg=>fst mg a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YcbK _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcbM entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz&Wz)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Hu:Yn u hp)by(change(Yn z hp);unfold Yn;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(Yt6 u owner tab stop)in Rz;destruct Rz as(Ts&Row).
destruct(ProofBatch0049.QyI.YcbG u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm&Slot&Live).
assert(Fr:=Ycv9 u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun mg=>fst mg a)All:memory t a=memory mid a).
rewrite(Fr a ltac:(left;lia));change(memory z a=memory s a);rewrite Wz by(right;lia).
exact(f_equal(fun mg=>fst mg a)Before).
Qed.
End Qc3K.
Module Qc3L.
Import Qaz Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT QaL Qaa QfM Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qdn QhI Qag QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 Qau.
Import alignment.
Import QeO Qdq QbX Qq9 QkI Qc7 Qaa Qkt QbJo QhA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QEv Qs2 QaJ Qpl Qy4 Qrz.
Definition YhQb {F}(en:state 64 F)bo owner tab:=exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yan en bs 72(Yo r) /\ Yn en hp/\w2n hp<=w2n Yy/\Ybl en hp r/\Qat.table_stride r=24/\ forall base bytes,(base=bo/\bytes=72) \/ (base=owner/\bytes=72) \/ (base=tab/\bytes=88) ->88<=w2n base/\w2n base+bytes<=w2n hp/\let ar:=table_arrays_at r in YoY base bytes(Yo r)(array_keys ar)(array_nodes ar)(array_order ar)(Yde ar)(Qat.table_stride r).
Theorem YhQc {F}(en fin:state 64 F)bo off owner tab stop val:mapped en ->Yt6 en owner tab stop ->off+8<=72 ->YhQb en bo owner tab ->evaluate(record_read,en)=(Some(panSem.Return val),fin) ->Yt6 fin owner tab stop/\memory fin(bo+n2w off)%w=memory en(bo+n2w off)%w.
Proof.
intros M(Ts&Row)Small(bs&hp&r&Bs&Slot&H&Cap&Ready&Stride&Outside)Mark.
destruct(Yp7 en fin bs(Yo r)val(proj1 M)Bs Slot Mark)as(u&z&rv&key&Entry&Exit&Addr&T&K&V&Call).
set(regions:=fun(base:word 64)(bytes:N)=>(base=bo/\bytes=72) \/ (base=owner/\bytes=72) \/ (base=tab/\bytes=88)).
assert(Ranges:forall b n,regions b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n In;destruct(Outside b n In)as(Lo&Hi&_);unfold regions in In;intuition lia. }
assert(Cells:forall b n a,regions b n ->YD b n a ->memory fin a=memory en a).
{ intros b n a In Cell;destruct(Outside b n In)as(Lo&Hi&Apart).
change(memory(Yj fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:Ybl u hp r).
{ destruct Ready as(Low&Width&Wide&Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Ymt en u hp hp(Yo r) (Yaw r) (Qat.table_stride r)3(table_arrays_at r)Content(N.le_refl _)Width Stride).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cell Seg At;change(memory(Yj u)cell=memory en cell);now rewrite Entry. }
assert(Hu:Yn u hp)by(change(Yn(Yj u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(Yj u));now rewrite Entry).
rewrite(Ylk u z hp r key(n2w 1)rv Ru Hu Cap Mu T K V Call b n a Lo(proj1(proj2(Ranges b n In)))Hi Apart Cell).
change(memory(Yj u)a=memory en a);now rewrite Entry. }
split.
- split.
+rewrite(Yao(strlit "ts")setter_member(proj1(YcRv _(or_introl eq_refl))) (record_read,en) (proj1 M)eq_refl _ _ Mark);exact Ts.
+apply(YcRx en fin owner tab stop(Build_record_table 40 52 56 8)hp regions(proj1(evaluate_invariants _ _ _ _ Mark))Row ltac:(change(48<=72);lia));unfold regions;intuition.
- assert(In:regions bo 72)by(unfold regions;auto).
destruct(Ranges _ _ In)as(_&_&Hi);apply(Cells bo 72 _ In);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc3L.
Module Qc3M.
Import Qaz QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah Qfq Qbm Qcq QeZ QaT QaL Qaa QG QfM Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qaa Qdn Qac QhI Qag QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 QcH Qau.
Import alignment.
Import QeO Qdq QbX Qq9 QkI QtT QtV Qc7 QgG Qaa Qc3H Qkt QhW Qh9 QbJo QhA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QaYa.
Import QEv QhU QgU Qrz Qc3L.
Definition YhQd {F}(en:state 64 F)target bo owner tab:=exists block bs heap owns,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yan en bs 72 block/\ YJk en heap block 20 24(Yxb owns block 24) /\ (forall base bytes,owns base bytes ->88<=w2n base/\24<=bytes/\w2n base+bytes<=w2n heap) /\ owns bo 72/\owns owner 72/\owns tab 88/\ (forall a,YcI target 20 a ->exists base bytes,owns base bytes/\YD base bytes a) /\ w2n target+20<=dimword 64/\Yn en heap/\aligned 3 heap/\w2n heap<=w2n Yy/\sourceBase<=w2n block.
Definition YhQe {F}(en:state 64 F)target bo owner tab:= (exists bs block frontier,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\ Yan en bs 72 block/\YBI en frontier block 20 24 YBT/\w2n frontier<=w2n bo) \/ (YhQd en target bo owner tab \/YhQb en bo owner tab).
Theorem YhQf input ctxt s0 k sys st last lower bo off target owner tab stop rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->Yt6 st owner tab stop ->Ya st(strlit "addr")target ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) -> (forall en,reached block_lookup_tail st record_read en ->Yj en=Yj st ->Ya en(strlit "addr")target ->YhQe en target bo owner tab) ->Yt6 last owner tab stop/\memory last(bo+n2w off)%w=memory st(bo+n2w off)%w.
Proof.
intros D start Sys At U P Time Name Small Old Gap Credit Row Addr Run Physical.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Ms.
destruct(YqK _ st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&val&MarkAt&Entry&Key&Mark&Next&_&ReadAt&Read&Exit)].
- split;[change(Yt6(Yj last)owner tab stop)|change(memory(Yj last)(bo+n2w off)%w=memory st(bo+n2w off)%w)];now rewrite Eq.
- assert(Re:Yt6 en owner tab stop)by(change(Yt6(Yj en)owner tab stop);now rewrite Entry).
pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof Credit as Floor0;destruct Floor0 as(h0&H0&Size0&Cap0).
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply Yq;pose proof(w2n_lt h0);lia).
assert(Both:Yt6 fin owner tab stop/\memory fin a=memory en a).
{ destruct(Physical en MarkAt Entry Key)as[(bs&block&frontier&Bs&Slot&Empty&Before)|Live].
- split.
+apply(YcSU en fin owner tab stop val Me Re);[|exact Mark].
exists bs,block,frontier;repeat first[exact Bs|exact Slot|exact Empty|split];try lia.
rewrite Yq by(pose proof(w2n_lt h0);lia);lia.
+destruct(YcQY en fin bs block frontier 20 24 val Me Bs Slot Empty Mark)as(_&_&Cells);apply Cells;lia.
- destruct Live as[Live|Reusable];[|exact(YhQc en fin bo off owner tab stop val Me Re Small Reusable Mark)].
destruct Live as(block&bs&heap&owns&Bs&Slot&Table&Range&Bo&Owner&Header&Query&FitK&Heap&Al&CapH&Low).
pose proof(YcRw en fin bs block heap target val owns Me Bs Slot Key Table Range Query FitK Heap Al CapH Low Mark)as(_&Gl&Cells).
split.
+destruct Re as(Ts&Empty);split;[rewrite Gl by(left;reflexivity);exact Ts|].
exact(YcRx en fin owner tab stop(Build_record_table 40 52 56 8)heap owns(proj1(evaluate_invariants _ _ _ _ Mark))Empty ltac:(change(48<=72);lia)Owner Header Range Cells).
+pose proof(Range _ _ Bo)as Span.
apply(Cells bo 72 a Bo);unfold YD;lia. }
destruct Both as(Rf&W).
assert(Ce:YaJ(w2n stop)(globals en))by(change(YaJ(w2n stop)(globals(Yj en)));now rewrite Entry).
pose proof(Ycui(w2n stop)_(proj2 mark_heap_checks)en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:YaJ(w2n stop)(globals before))by(change(YaJ(w2n stop)(globals(Yj before)));now rewrite Next).
destruct Cb as(hp&H&Bound&Cap).
assert(Rb:Yt6 before owner tab stop)by(change(Yt6(Yj before)owner tab stop);now rewrite Next).
pose proof(QY.reached_trans _ _ _ _ _ _ At ReadAt)as Here.
pose proof(YaP _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))by(rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")Yoq body=true)Here));exact Name).
destruct(YhQX after_block_read start sys before lower bo(proj1(proj2 lookup_workspace_sites))M(Yaa _ _ _ D)U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia)G)as(_&Front&buf&nib&Klo&Nlo&Live).
split.
+change(Yt6(Yj last)owner tab stop);rewrite Exit;change(Yt6 done_ owner tab stop).
exact(Ycvn input ctxt s0 k before done_ hp nib owner tab stop lower rv D(QY.reached_trans _ _ _ _ _ _ Sys Here)Rb H Cap ltac:(lia)ltac:(lia) (proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)U P Read ltac:(lia)).
+pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D(QY.reached_trans _ _ _ _ _ _ Sys Here)H Cap ltac:(lia) (proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)U P Read ltac:(lia))as Witness.
change(memory(Yj last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a).
rewrite(YkW before done_ a rv(YN _ _(proj1 Ms)_ _ ReadAt)Witness Read).
change(memory(Yj before)a=memory st a);rewrite Next;change(memory fin a=memory st a);rewrite W.
change(memory(Yj en)a=memory st a);now rewrite Entry.
Qed.
End Qc3M.
Module Qc3N.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU QaS ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW Qhy QaX Qae.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT QfM Qde.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qdn QhI QbY Qab Qaz Qat QfS Qfi Qa0 Qa9.
Import alignment.
Import QeO Qdq QbX Qq9 QkI QtT QtV Qc7 QjP Qkt QbJo QhA.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qc3M.
Definition YhQg {F}(sys:state 64 F)lower bo:=forall st last rv target owner tab stop,reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ya st(strlit "addr")target ->Yt6 st owner tab stop ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaJ(w2n stop)(globals st) ->Yn sys owner ->block_prefix_frame sys st owner ->forall en,reached block_lookup_tail st record_read en ->Yj en=Yj st ->Ya en(strlit "addr")target ->YhQe en target bo owner tab.
End Qc3N.
Module Qc3O.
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
Import QG QN QT QJ QQ Qac Qad Qae QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qc7 QaX Qag Qai Qkt QvW QNn Qah Qaf QaU.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import Qnb QaNx QaNw QaO0 QaZW QJh Qa6 Qag QnI QaYp QaZX QPX Qau.
Theorem YhQh(checked:bool)input ctxt s0 k sys st t key rv lower cap hp bs tab owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Ycxi checked)sys ->reached(Ycxi checked)sys block_lookup_tail st ->Ya sys(strlit "target")key ->Ya st(strlit "addr")key ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YzY st cap bs tab owns ->w2n cap+24<=w2n hp ->Yn st hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->forall base bytes a,owns base bytes ->YD base bytes a ->w2n bs<=w2n a ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds base bytes a Member Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Site)as Ms.
destruct(YqK block_lookup_tail st st t key rv(reached_root _ _) (proj1 Ms)Key Run)as[Frame|(en&fin&before&last&v&At&Frame&KeyE&Mark&Next&_&After&End&Exit)].
- change(memory(Yj t)a=memory(Yj st)a);rewrite Frame;reflexivity.
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact Ms).
assert(Re:YzY en cap bs tab owns)by(change(YzY(Yj en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs&Slot&Low&Gap&Fit&_).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(Ycvo input ctxt s0 k sys key D Root Target)|exact(Ycv4 input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner&Bo&Older).
pose proof(reached_trans _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")YdE(Ycxi checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 QnI.block_pointer_after_init)_ _ _ _(YN _ _(proj1 M)_ _ Root)C MarkSite)),Bo in Bs;injection Bs as<-.
destruct(YcUJ en fin hp owner tab key v owns Me(Ycub en cap hp owner tab owns Re ltac:(lia))He Al Hi Bounds KeyE(YcUC en hp tab key ltac:(lia)ltac:(lia))Mark)as(markhp&Hm&Am&Span&Rm).
destruct(Bounds base bytes Member)as(Lo&Min&Top).
pose proof(Ycuc en fin cap owner tab hp v owns Me Re ltac:(lia)He Hi Mark base bytes Member Lo Min Top a Cell)as KeepMark.
assert(Rb:YzY before markhp owner tab owns)by(change(YzY(Yj before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:Yn before markhp)by(change(Yn(Yj before)markhp);rewrite Next;exact Hm).
pose proof(YaP _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(Ycvq input ctxt s0 k sys before last markhp owner tab lower rv D Root(reached_trans _ _ _ _ _ _ Site After)Hb(proj2 Span) (YcUI _ _ _ _ _ Rb)U P End ltac:(lia))|exact(Ycxh input ctxt s0 k sys before last markhp owner tab lower rv D Root(reached_trans _ _ _ _ _ _ Site After)Hb(proj2 Span) (YcUI _ _ _ _ _ Rb)U P End ltac:(lia))]):exists stop,Yn last stop/\ w2n markhp<=w2n stop<=w2n Yy/\YG1 last stop owner tab/\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop&H&Lim&L&Ts&Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom&_&Byte&_).
assert(Rl:YzY last markhp owner tab owns)by(apply(YcUO before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
change(memory(Yj t)a=memory(Yj st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by(unfold YD in Cell;lia).
change(memory(Yj before)a=memory en a);rewrite Next;exact KeepMark.
Qed.
End Qc3O.
Module Qc3P.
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
Import QG QN QT QJ Qad Qae QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX Qai QfM Qan QP8 QT0.
Import SourceSemantics.
Local Opaque guestAst.
Import Q6s QaYf QaO0 Qnb QaNx QPX Qaa QaYs QaYc QaZX QaNd Qc3O Qau QZ.
Theorem YhQi input ctxt s0 k sys wrapper lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YcSC(Yh guestFn_process_checked_system_transaction)sys YT9 wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock wrapper ->exists lookup codefin cv ready owner addr ct ce cur,reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys/\ reached(Yh guestFn_process_checked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\ reached(Yh guestFn_process_checked_system_transaction)sys YL1 ready/\ follows_route Y7b YL1 ready YT9 wrapper/\Yj ready=Yj codefin/\ Yn sys owner/\clock wrapper<=clock sys/\ forall bs tab prior,YzY sys owner bs tab prior -> (forall b n,prior b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n owner) ->exists next,Yn lookup next/\w2n cur<=w2n next<=w2n Yy/\ Yt6 lookup owner ct ce/\YTy lookup owner addr cur ct ce/\ YzY lookup next bs tab(Ycv7 prior owner cur) /\ forall b n a,prior b n ->YD b n a ->w2n bs<=w2n a ->memory lookup a=memory sys a.
Proof.
intros D start Site Path U P Cut.
destruct(Ycvx input ctxt s0 k sys wrapper lower D Site Path U P Cut)as(st&fin&rv&lookup&codefin&cv&ready&target&owner&addr&ct&ce&cur&Root&At&Look&Code&Ready&Route&Frame&Run&Time&Ptr&Al&Hi&SysTarget&Target&Base&SysTime&Cr&Ar&FinFrame&Prefix&Carry&Slice&AM).
exists lookup,codefin,cv,ready,owner,addr,ct,ce,cur;do 8(split;[assumption|]).
intros bs tab prior Rows Bounds.
pose proof Rows as(_&_&Low&Gap&Fit&_).
assert(Floor:112<=w2n owner)by(assert(112<=w2n YG)by(vm_compute;discriminate);lia).
set(owns:=Ycv7 prior owner cur).
pose proof(Ycup sys st owner owner bs tab owns(Prefix Floor)(N.le_refl _)(Ycv8 sys owner cur bs tab prior Rows))as St.
pose proof Ar as(_&_&O&T&CE&Limit&_).
assert(Sizes:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n cur).
{ intros b n[Old|(H&S&_&E)];[destruct(Bounds b n Old)as(H&S&E)|];repeat split;lia. }
destruct(Ycxj true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia)U P St ltac:(lia)Ptr Al Hi Sizes)as(h&H&Lim&RowsF&Ts&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Af:YTy fin owner addr cur ct ce)by(apply(Ycv2 st fin owner addr cur ct ce Ar Ts Dom Byte);intros;apply Keep;lia).
assert(Cf:Yt6 fin owner ct ce).
{ apply(YcbJ st fin owner ct ce Cr Ts Dom);unfold Yl;intros;apply Keep;rewrite Yq by(pose proof(w2n_lt cur);lia);lia. }
destruct(AM h H Lim Af)as(next&Np&More&An).
destruct(Slice h h bs tab H(proj2 Lim)(N.le_refl _)(YcUI _ _ _ _ _ RowsF))as(other&Ho&_&Bl).
destruct(FinFrame h H(proj2 Lim))as(Dl&El&Ml).
exists next;split;[exact Np|split;[lia|split;[exact(Carry Cf)|split;[exact An|]]]].
split.
- apply(Ycub lookup h next bs tab owns);[|lia].
apply(YcUO fin lookup h bs tab owns RowsF);[rewrite(proj1 Bl),(proj1 RowsF);reflexivity|exact Dl|exact El|intros;apply Ml;lia].
- intros b n a Member Cell Above;destruct(Bounds b n Member)as(Blo&Bsz&Bend).
pose proof(YhQh true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia)U P St ltac:(lia)Ptr Al Hi Sizes b n a(or_introl Member)Cell Above)as W.
rewrite Ml by(unfold YD in Cell;lia);rewrite W;destruct(Prefix Floor)as(_&_&_&Words);apply Words;unfold YD in Cell;lia.
Qed.
End Qc3P.
Module Qc3Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab QoV.
Definition YhQj {F}(s:state 64 F)bo arr idx:=YLu s bo arr idx/\ forall buf bs,FLOOKUP(globals s)sk_key=Some(ValWord buf) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n bo/\w2n buf+64<=w2n bo.
End Qc3Q.
Module Qc3R.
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
Import QG QN QT QJ QQ Qac Qad Qae QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaf QaX Qag Qai QQJ Qah Qaw.
Import SourceSemantics.
Local Opaque guestAst.
Import QaYf Qnb QaYg QaO0 QQJ QaYq QaYc QaNd QaYt Qc3P Qc3K Qc3Q Qi2 QhJ QaZa Qau Qaa.
Theorem YhQk input ctxt s0 k sys wrapper lower bo arr idx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YcSC(Yh guestFn_process_checked_system_transaction)sys YT9 wrapper ->lower<=clock wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YhQj sys bo arr idx ->exists ready hp,reached(Yh guestFn_process_checked_system_transaction)sys YL1 ready/\ follows_route Y7b YL1 ready YT9 wrapper/\ YhQj ready bo arr idx/\Yn ready hp/\w2n hp<=w2n Yy.
Proof.
intros D start Root Path Cut U P((base&buf&bs&tab&Hb&K&Low&OutGap&Fields&Rows) &Ordered).
pose proof(Ordered buf bs K(proj1 Rows))as(Below&Away).
destruct(YhQi input ctxt s0 k sys wrapper lower D Root Path U P Cut)as(lookup&fin&cv&ready&owner&addr&ct&ce&cur&_&Look&Code&Visit&Route&Frame&Base&Time&Input).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ycvr start sys M(Yaa _ _ _ D)Root)as(key&actual&Ptr&Gap&Stable).
unfold Yn in Ptr,Hb,Base;rewrite Base in Ptr,Hb;injection Ptr as<-;injection Hb as<-.
pose proof(Stable _ _(reached_root _ _))as Sk;rewrite K in Sk;injection Sk as<-.
set(prior:=YLt buf bo arr)in*.
destruct Fields as(Bo&Ends& (hp0&Ptr0&Fit&High) &Cells).
rewrite Base in Ptr0;injection Ptr0 as<-.
assert(Bounds:forall b n,prior b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n owner)by(intros b n[[-> ->]|[[-> ->]|[-> ->]]];repeat split;lia).
destruct(Input bs tab prior Rows Bounds)as(next&Pn&Room&Cr&Ar&Bl&Old).
pose proof Ar as(_&_&O&T&CEnd&Limit&_).
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Look).
pose proof(Stable _ _ Look)as Key.
destruct(Ycum lookup fin next owner ct ce buf cv Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)Code)as(Post&_).
set(owns:=Ycv7 prior owner cur).
assert(Tab:owns ct(w2n ce-w2n ct))by(right;unfold YcUN;repeat split;lia).
pose proof(YcvC lookup fin next owner ct ce buf cv bs tab owns Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)Bl(or_introl(or_introl(conj eq_refl eq_refl)):owns buf 64)Tab Code)as Done.
assert(Hr:Yn ready next)by(change(Yn(Yj ready)next);rewrite Frame;exact Post).
exists ready,next;split;[exact Visit|split;[exact Route|split;[|exact(conj Hr(proj2 Room))]]].
assert(Br:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaf _ _(proj1 QaZa.output_tail_keeps_record)_ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bo")YcwF(Yh guestFn_process_checked_system_transaction)=true)Visit));exact Bo. }
assert(RowsR:YzY ready next bs tab prior).
{ change(YzY(Yj ready)next bs tab prior);rewrite Frame.
apply(Ycvy fin next bs tab owns prior);[intros;now left|exact Done]. }
pose proof(Stable _ _ Visit)as Sk.
split;[|intros buf' bs' K' B';rewrite Sk in K';injection K' as<-;rewrite(proj1 RowsR)in B';injection B' as<-;auto].
exists next,buf,bs,tab;split;[exact Hr|split;[exact Sk|split;[exact Low|split;[exact OutGap|split;[|exact RowsR]]]]].
split;[exact Br|split;[exact Ends|split;[exists next;split;[exact Hr|lia]|]]].
intros off value Member;pose proof(Cells off value Member)as(Sz&Dom&W);split;[exact Sz|split].
- rewrite(proj2(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Visit)),<-(proj2(path_mapped _ _ _ _ M Root));exact Dom.
- assert(Off:off=56 \/off=64)by(destruct Member as[E|[E|[]]];apply(f_equal fst)in E;cbn in E;auto).
assert(Addr:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;pose proof(w2n_lt owner);lia).
change(memory(Yj ready)(bo+n2w off)%w=Word value);rewrite Frame.
change(memory fin(bo+n2w off)%w=Word value).
rewrite(YhQa lookup fin next owner ct ce buf cv(bo+n2w off)%w Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)ltac:(lia)ltac:(lia)Code).
rewrite(Old bo 72(bo+n2w off)%w(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(unfold YD;lia)ltac:(lia));exact W.
Qed.
End Qc3R.
Module Qc3S.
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
Import QN QT QU Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qad Qae QaZ QPX QU QJ QoV QaO0 QZ.
Lemma YhQl {F}(s fin:state 64 F)bo arr idx rv:code s=Yi ->Ya s(strlit "n")(n2w 8) ->YLu s bo arr idx ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),fin) ->YLu fin bo arr idx.
Proof.
intros C N(hp&buf&bs&tab&H&Sk&Low&Gap& (B&BoEnd& (base&Q&Fits&Hi) &Fields) &Rows)Run.
unfold Yn in H;rewrite H in Q;injection Q as<-.
destruct(Yd8 _ _ _ _ C N Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-;set(stop:=Yac hp(n2w 8))in*.
specialize(Grow Hi);destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,buf,bs,tab;split;[unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split]].
+exists stop;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
+intros off value V;destruct(Fields _ _ V)as(Size&D&W);split;[exact Size|split;[rewrite Dom;exact D|unfold Yl in*;now rewrite Mem]].
- apply(Ycub fin hp stop bs tab _);[|lia].
apply(YcUO s fin hp bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem].
Qed.
End Qc3S.
Module Qc3T.
Import alist.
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
Import QQ QgW QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK Qai QaNd QaYu Qc3R Qc3Q QoV Qc3S QCg.
Theorem YhQm input ctxt s0 k sys wrapper lower bo arr idx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YcSC(Yh guestFn_process_checked_system_transaction)sys YT9 wrapper ->lower<=clock wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YhQj sys bo arr idx ->YLu wrapper bo arr idx.
Proof.
intros D start Root Path Cut U P Tab.
destruct(YhQk input ctxt s0 k sys wrapper lower bo arr idx D Root Path Cut U P Tab)as(ready&hp&At&Route&St&H&Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1(path_mapped _ _ _ _ M Root))_ _ At)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq Ycvz Ycw0)ready Ycw0 mid)in Step;inversion Step;subst.
match goal with H:evaluate(Ycvz,_)=(None,_) |- _=>apply Ycw1 in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YOD)ready YOD wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;assert(Se:YLu en bo arr idx)by(exact(Ye6Y ready en bo arr idx eq_refl eq_refl eq_refl eq_refl(proj1 St)));pose proof(YhQl en fin bo arr idx rv C eq_refl Se Run)as Last;exact(Ye6Y fin _ bo arr idx eq_refl eq_refl eq_refl eq_refl Last)end.
Qed.
End Qc3T.
Module Qc3U.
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
Import QN QT QU QQ QaQ Qad QiF Qef Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qnj QbU Qai QG Qha QgV Qaem Qow.
Import alignment.
Import QhI QaM Qdx Qaq Qac QaS Qha QbB Qak QgI Qel Qa7 QgV Qd7 QaX Qdc Qfv QaB Qc38 QbU QaCw Qab QaA QL6 Qqs QJZ.
Import QY.
  Theorem YhQn {F}(start sys w t:state 64 F)lower(req a msg:word 64)rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n a+8<=w2n req ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 w ->YaJ(w2n req)(globals w) ->Ya w(strlit "m")msg ->evaluate(Yh5,w)=(Some(panSem.Return rv),t) ->lower<=clock t -> (forall en z out,Yj en=Yj w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->reached QG.entry_call start Ybk en ->evaluate(Ybk,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->w2n req<=w2n out ->forall p st args pc ls sh v u,top_reached Ybk en p st ->YJ p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) -> (forall en z out,Yj en=Yj w ->forall u v,reached QG.entry_call start Ybk en ->evaluate(Ybk,en)=(Some(panSem.Return(ValWord out)),z) ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yec u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->Ya u(strlit "out")out ->w2n req<=w2n out ->evaluate(YaY,u)=(None,v) ->lower<=clock v ->memory v a=memory u a) ->memory t a=memory w a.
Proof.
intros M B U P Small Sys RootL Name Msg Run Time Wrapper Merge.
pose proof(reached_trans _ _ _ _ _ _ Sys RootL)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
change(reached QG.entry_call start YbgA w)in Root.
change(reached(Yh guestFn_process_unchecked_system_transaction)sys YbgA w)in RootL.
change(evaluate(YbgA,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:YbgA=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Ybg9)by(vm_compute;reflexivity).
pose proof(YKb start w msg lower M B Root U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Msg)as(ptr&Good&Region&Field).
rewrite Binding in Root,RootL,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ RootL Run)as(vs&body&ls&rt&val&z&last&Args&Look&En&Call&Post&Tail&Frame&Clock).
destruct route_callers as(_&_&_&_&Fn&_).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Arg:Ya(set_locals ls(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look];reflexivity. }
set(en:=set_locals ls(dec_clock w))in*.
destruct(YzA en z val C Call)as(out& -> &Heap&Room).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in*.
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(pre&Skip&Suffix).
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Here:reached(Yh guestFn_process_unchecked_system_transaction)sys Yec u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite system_incorporate_shape in Suffix.
destruct(YaG YaY _ _ _ _ eq_refl Suffix)as(v&Inc&Mark).
assert(AtMark:reached(Yh guestFn_process_unchecked_system_transaction)sys Yn5 v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct Name as(h&H&Rm&Cap).
change(Yn w out)in Heap;unfold Yn in Heap;rewrite H in Heap;injection Heap as ->.
assert(O:Ya u(strlit "out")out)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:Ya v(strlit "out")out).
{ destruct(YbP _ _ _ _ _ Inc Logic.I)as(x&q&l&sh&value&end_&_&_&_&_& ->);exact O. }
assert(Older:w2n a+8<=w2n out).
{ lia. }
pose proof(YhQK start v last lower out _ rv M B U P(reached_trans _ _ _ _ _ _ Sys AtMark)Ov Older ltac:(lia)Mark)as Clean.
change(memory t a=memory w a).
rewrite(f_equal(fun s=>memory s a)Frame:memory t a=memory last a),Clean.
rewrite(Merge en z out eq_refl u v(reached_trans _ _ _ _ _ _ Sys En)Call Here eq_refl eq_refl eq_refl O Rm Inc ltac:(lia)).
apply(YeOA en z out a msg ptr(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys En))Arg Region Field Good Call Older).
- specialize(Room ltac:(change(w2n out<=w2n Yy)in Cap;change(w2n out<=w2n Yy);exact Cap));change(w2n out+96<=18446744073709551616);unfold scratchStart in Room;lia.
- exact(Wrapper en z out eq_refl En(reached_trans _ _ _ _ _ _ Sys En)Call Tz Rm).
Qed.
End Qc3U.
Module Qc3V.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QbU QbB QU ProtectedGlobal.
Import Parameters.
Import QQ QY Qbw QgW QaX QG Qaq.
Import SourceSemantics.
Import Qac Qah QaT QG.
Import lemmas.
Import Qaw QU Qac QhI Qbw QbY Qab Qat QfS.
Import Qas Qai Qa9 QaQ.
Import alignment.
Import Qd7 QbU QbB QJZ Qc3J QSn QQx Qa9 QbX QkI QtT QgG QhA Qc3L Qc3M Qai Qc3N.
Import Qc3U.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem YhQo input ctxt s0 k sys ready last lower bo(a:word 64)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys Yml ready ->evaluate(Yml,ready)=(Some(panSem.Return rv),last) ->lower<=clock last ->FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo) ->w2n a+8<=w2n bo+72 -> (forall w,reached body sys Yh5 w -> (forall en z out,Yj en=Yj w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->reached QG.entry_call start Ybk en ->evaluate(Ybk,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->forall p st args pc ls sh v u,top_reached Ybk en p st ->YJ p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\ (forall en z out,Yj en=Yj w ->forall u v,reached QG.entry_call start Ybk en ->evaluate(Ybk,en)=(Some(panSem.Return(ValWord out)),z) ->reached body sys Yec u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->Ya u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(YaY,u)=(None,v) ->lower<=clock v ->memory v a=memory u a)) ->memory last a=memory ready a.
Proof.
intros D start Pr Sv Sys R Tail Tlast Name Small Cbs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
pose proof(evaluate_clock _ _ _ _ Tail)as Tready.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Root.
destruct(YdIy YhQZ Yml start ready lower system_environment_after_record M B Pr Sv Root ltac:(lia))as(b0&h&Hb&H&Gap&Hi);rewrite Name in Hb;injection Hb as<-.
destruct(Yd6U YIB Yml Yh5 ready last rv returning_system_constructor_path Tail)as(w&finish&Way&Eval&Memory&Time).
destruct(Y28 sys ready w h(path_mapped _ _ _ _ M Sys)(path_mapped _ _ _ _ M Root)H Hi R Way)as(msg&Msg&Low&Alloc&Earlier).
pose proof(reached_trans _ _ _ _ _ _ R(YdD _ _ _ _ _ Way))as W.
assert(Safe:w2n a+8<=w2n h)by(pose proof(w2n_lt h);lia).
rewrite(f_equal(@memory _ _)Memory:memory last=memory finish).
transitivity(memory w a);[|exact(Earlier a Safe)].
destruct(Cbs w W)as(Pm&Inc).
apply(YhQn start sys w finish lower msg a msg rv M B Pr Sv ltac:(lia)Sys W Alloc Msg Eval ltac:(lia)).
- intros en z out Same Actual Visit Call Cut Older;exact(Pm en z out Same Actual Visit Call Cut msg ltac:(lia)Older).
- intros en z out Same u v Visit Call Here Mem G Cl Out Older Inc0 Cut;exact(Inc en z out Same u v Visit Call Here Mem G Cl Out msg ltac:(lia)Older Inc0 Cut).
Qed.
End Qc3V.
Module Qc3W.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QgW QaX QG.
Import SourceSemantics.
Import Qac QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaNd QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YhQp {F} ds p:=forall(s sys:state 64 F),mapped s ->reached p s sysbody sys ->exists w,follows_route ds p s YOD w/\reached YOD w sysbody sys.
Lemma YhQq {F}:@YhQp F[]YOD.
Proof. intros s sys M R;exists s;exact(conj(conj eq_refl eq_refl)R). Qed.
Lemma YhQr {F}ds p q:Seq p q<>sysbody ->excludes_site YKa YY7 p=true -> @YhQp F ds q ->@YhQp F(seq_second::ds)(Seq p q).
Proof.
intros Diff No Next s sys M R;destruct(YZv s sys p q Diff No M R)as(u&Run&Rest&At).
destruct(Next u sys(path_mapped _ _ _ _ M At)Rest)as(w&Way&Last).
exists w;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Run|exact Way]]|exact Last].
Qed.
Lemma YhQs {F}ds name sh f args q:YY7 f=true -> @YhQp F ds q ->@YhQp F(binding_tail::ds)(DecCall name sh f args q).
Proof.
intros Allowed Next s sys M R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&E&Rest)];[discriminate Bad|];inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI YKa YY7(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaR _ _(proj1 header_excludes_system)p(set_locals ls(dec_clock s))_ _(proj1 M)No Rest)as Bad;discriminate Bad.
- lazymatch type of Rest with reached ?body ?st _ _=>destruct(Next st sys(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E))Rest)as(w&Way&Last);exists w;split;[exists body,st;exact(conj eq_refl(conj E Way))|exact Last]end.
Qed.
Lemma YhQt {F}:@YhQp F YcSC checked_body.
Proof.
apply YhQr;[discriminate|reflexivity|].
apply YhQs;[reflexivity|].
apply YhQr;[discriminate|reflexivity|].
apply YhQs;[reflexivity|apply YhQq].
Qed.
Definition YhQu:=match YOD with DecCall _ _ _ _ q=>q|_=>Skip end.
End Qc3W.
Module Qc3X.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaNd QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcL QZr Qc3W.
Definition YhQv {F} ds p:=forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->exists w z,follows_route ds p s YOD w/\evaluate(YOD,w)=(Some(panSem.Return v),z) /\ Yj t=Yj z/\clock t=clock z.
Lemma YhQw {F}:@YhQv F[]YOD.
Proof. intros s t v Run;exists s,t;exact(conj(conj eq_refl eq_refl)(conj Run(conj eq_refl eq_refl))). Qed.
Lemma YhQx {F} p q ds:falls_through p=true ->@YhQv F ds q -> @YhQv F(seq_second::ds)(Seq p q).
Proof.
intros Fall IH s t v Run;destruct(YaG p q s t v Fall Run)as(u&Pre&Next).
destruct(IH _ _ _ Next)as(w&z&Way&Out&Frame&Credit).
exists w,z;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Way]]|auto].
Qed.
Lemma YhQy {F} k sh f args q ds:@YhQv F ds q -> @YhQv F(binding_tail::ds)(DecCall k sh f args q).
Proof.
intros IH s t v Run;destruct(YcIr k sh f args q s t v Run)as(u&last&E&Tail& ->).
destruct(IH _ _ _ Tail)as(w&z&Way&Out&Frame&Credit).
exists w,z;split;[exists q,u;exact(conj eq_refl(conj E Way))|exact(conj Out(conj Frame Credit))].
Qed.
Lemma YhQz {F} g eid arg q(s t:state 64 F)v:evaluate(Seq(If g(Raise eid arg)Skip)q,s)=(Some(panSem.Return v),t) ->evaluate(If g(Raise eid arg)Skip,s)=(None,s) /\ evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _).
- rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval s arg);try discriminate;destruct(_&&_)%bool;discriminate.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];auto.
Qed.
Lemma YhR0 {F}g eid arg q ds:@YhQv F ds q -> @YhQv F(seq_second::ds)(Seq(If g(Raise eid arg)Skip)q).
Proof.
intros IH s t v Run;destruct(YhQz _ _ _ _ _ _ _ Run)as(G&Tail).
destruct(IH _ _ _ Tail)as(w&z&Way&Body&Fr&Time);exists w,z;split;[exists q,s;split;[reflexivity|split;[apply seq_right_run;exact G|exact Way]]|auto].
Qed.
Lemma YhR1 {F}:@YhQv F YcSC checked_body.
Proof.
apply YhQx;[reflexivity|apply YhQy].
apply YhR0,YhQy,YhQw.
Qed.
End Qc3X.
Module Qc3Y.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal Qbz.
Open Scope N_scope.
Import Parameters.
Import Qa6 Qak QQ QY Qbw QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdf Qac Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK Qai QaYc QaNd QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qc3W Qc3X Qc3Q QoV QaZa Qi2 QvW QeP.
Lemma YhR2 {F}(start s t:state 64 F)lower v:mapped start ->reached QG.entry_call start YOD s ->evaluate(YOD,s)=(Some(panSem.Return v),t) ->lower<=clock t ->exists en,reached YOD s sysbody en/\lower<=clock en.
Proof.
intros M At Run Cut;pose proof(path_mapped _ _ _ _ M At)as Ms.
change YOD with(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]YhQu:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(YhQu,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YhQu,cont))as[o last]eqn:Post;injection Run as -> <-.
assert(Active:reached QG.entry_call start sysbody en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]).
destruct(YhQz _ _ _(panLang.Return(Var Local(strlit "out")))cont last v Post)as(_&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate Ret].
change(lower<=clock z)in Cut.
exists en;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|pose proof(evaluate_clock _ _ _ _ Body);lia].
Qed.
Lemma YhR3 input ctxt s0 k entry w z v bo arr idx lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start checked_body entry ->follows_route YcSC checked_body entry YOD w ->evaluate(YOD,w)=(Some(panSem.Return v),z) ->lower<=clock z ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YLu entry bo arr idx ->YhQj entry bo arr idx.
Proof.
intros D start Site Way Run Cut U P State;split;[exact State|intros buf bs Key Bs].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YdD _ _ _ _ _ Way)as W.
destruct(YhR2 start w z lower v M(reached_trans _ _ _ _ _ _ Site W)Run Cut)as(en&At&Time).
pose proof(reached_trans _ _ _ _ _ _ W At)as Path.
destruct(Ycxr input ctxt s0 k en lower D(reached_trans _ _ _ _ _ _ Site Path)Time U P)as(key&b&blk&Sk&Bg&Order&Bl&Low).
destruct State as(hp&k0&bs0&tab&H&K0&L&Gap&Fields&Rows).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
rewrite(proj2(Yaf _ _(proj1 output_tail_keeps_record)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YcwF checked_body=true)Path)),(proj1 Fields)in Bg;injection Bg as<-.
destruct initialized_tail_checked as(_&_&_&_&_&Keys&_).
rewrite(proj2(Yaf _ _ Keys _ _ _ _ C(eq_refl:keeps_key sk_key YdE checked_body=true)Path)),Key in Sk;injection Sk as<-.
rewrite(proj2(Yaf _ _(proj1 QvW.block_pointer_after_init)_ _ _ _ C(eq_refl:keeps_key(strlit "bs")YdE checked_body=true)Path)),Bs in Bl;injection Bl as<-;auto.
Qed.
End Qc3Y.
Module Qc3Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QaW QgW QbN QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QaW Qbs Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QeV QaX Qd5 Qb8 Qe8 QdK Qab.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YhR4(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition YhR5:=List.hd panLang.Skip(Ye1 YhR4 checked_body).
Lemma YhR6 {F}(u sys:state 64 F):code u=Yi ->reached YhR5 u sysbody sys ->Yj sys=Yj u.
Proof.
intros Cu Path.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
set(tail:=match YhR5 with DecCall _ _ _ _ q=>q|_=>Skip end).
change(reached(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction") [Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]tail)u sysbody sys)in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst q.
pose proof(Ycu4(set_locals ls(dec_clock u))sys Cu Rest)as<-;reflexivity.
- exfalso;pose proof(YaR _ _(proj1 header_excludes_system)_ _ _ _(YfE _ _ _ _ Cu Edge) (eq_refl:excludes_site YKa YY7 tail=true)Rest)as Bad;discriminate Bad.
Qed.
End Qc3Z.
Module Qc3a.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qhy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK Qc4 QaNd QaYu Qcb QdO Qc3Z Qc3W.
Local Abbreviation catalog:=YbR.
Import Qq9 QaX Qc3Z Qc3W.
Import extra.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition YI2 {F}(s e:state 64 F):=exists mid ls rt,evaluate(Qc4.fresh_tx_call,s)=(None,mid) /\ QJ.entry_call mid(strlit "ext_code_of") [Var Local(strlit "target")]ext ls rt/\ e=set_locals ls(dec_clock mid).
End Qc3a.
Module Qc3b.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qak QJ QaA QoV QCg.
Definition YrF {F}(s:state 64 F)bo arr cap:=exists idx,w2n idx<=cap/\ YLu s bo arr idx.
Lemma YhR7 {F}(s t:state 64 F)bo arr cap g args:let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in mapped s ->cap<8 ->YrF s bo arr cap ->evaluate(If g call Skip,s)=(None,t) ->YrF t bo arr(cap+1).
Proof.
intros call M Cap(idx&Bound&Rows)Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;exists idx;split;[lia|exact Rows]].
unfold call in Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ye6Y s en bo arr idx eq_refl eq_refl eq_refl eq_refl Rows)as Before.
pose proof(Ye6Z en z bo arr idx rv M Before ltac:(lia)Body)as After.
exists(idx+n2w 1)%w;split;[|exact(Ye6Y z _ _ _ _ eq_refl eq_refl eq_refl eq_refl After)].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End Qc3b.
Module Qc3c.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYW QaI QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qp1.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import Qc3b QCg.
Section CountedPath.
Context {F}(start:state 64 F)(lower:N)(bo arr:word 64).
Local Abbreviation root:=QG.entry_call.
Definition YhR8 cap next p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->lower<=clock t ->YrF s bo arr cap ->YrF t bo arr next.
Definition YhR9(post:state 64 F->Prop)cap p:=forall s sys,reached root start p s ->reached p s sysbody sys ->lower<=clock sys ->YrF s bo arr cap ->post sys.
Definition counted_path:=YhR9 YcuZ.
Lemma counted_same(s t:state 64 F)cap:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YrF s bo arr cap ->YrF t bo arr cap.
Proof. intros W G D B(i&Small&Out);exists i;split;[exact Small|exact(Ye6Y s t _ _ _ W G D B Out)]. Qed.
Hypothesis M:mapped start.
Lemma YhRA(post:state 64 F->Prop)cap next p q:Seq p q<>sysbody ->excludes_site YKa YY7 p=true ->YhR8 cap next p ->YhR9 post next q ->YhR9 post cap(Seq p q).
Proof.
intros Diff No Write Tail s sys At R Cut T.
destruct(YZv s sys p q Diff No(path_mapped _ _ _ _ M At)R)as(mid&Run&Sub&Next).
apply(Tail _ _(reached_trans _ _ _ _ _ _ At Next)Sub Cut).
apply(Write s mid);[eapply reached_child;[exact At|apply seq_left_run]|exact Run|pose proof(Yas _ _ _ _ Sub);lia|exact T].
Qed.
Lemma counted_seq cap next p q:Seq p q<>sysbody ->excludes_site YKa YY7 p=true ->YhR8 cap next p ->counted_path next q ->counted_path cap(Seq p q).
Proof. exact(YhRA YcuZ cap next p q). Qed.
End CountedPath.
End Qc3c.
Module Qc3d.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qad Qae QaZ QU QaYw QJ QaZc Qaay QQE Qix Qbg QaC Qeu Ql3 Qr7.
Local Abbreviation var k:=(Var Local(strlit k):exp 64).
Definition YhRB:exp 64:=Op asm.Add[Panop Mul[var "dep_cap";Const(n2w 2)];Const(n2w 1024)].
Definition YhRC:prog 64:=Seq(copy_call(var "nd")(var "dep")(var "dep_n")) (Seq(Assign Local(strlit "dep")(var "nd"))(Assign Local(strlit "dep_cap")YhRB)).
Definition YhRD:=DecCall(strlit "nd")One(strlit "alloc")[YhRB]YhRC.
Definition YhRE {F}(root s:state 64 F)floor:=exists base used cap hp,Ya s(strlit "dep")base/\Ya s(strlit "dep_n")used/\Ya s(strlit "dep_cap")cap/\ deposit_buffer_bounds floor base used cap hp/\Yd3E root s floor hp/\w2n(YcyH used)<=w2n cap.
Lemma YhRF {F}(s:state 64 F)cap:Ya s(strlit "dep_cap")cap ->eval s YhRB=Some(ValWord(YcyI cap)).
Proof. intro C;unfold YhRB;cbn[eval extra.OPT_MMAP];unfold Ya in C;rewrite C;change(Some(ValWord((cap*n2w 2)+(n2w 1024+n2w 0))%w)=Some(ValWord(YcyI cap)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YhRG {F}(s t:state 64 F)key e v:eval s e=Some v ->evaluate(Assign Local key e,s)=(None,t) ->t=set_var key v s.
Proof. intros V R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite V in R;destruct(is_valid_value _ _ _ _)in R;[injection R as<-;reflexivity|discriminate R]. Qed.
Theorem YhRH {F}(root s t:state 64 F)floor:mapped s ->Yd3F root s floor ->evaluate(YhRD,s)=(None,t) ->YhRE root t floor.
Proof.
intros M(base&used&cap&hp&D&N&C&Bounds&Frame)Run.
pose proof Frame as(G&Words);assert(H:Yn s hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(YcVf s t _ _ _ _ hp M H(deposit_heap_bounded _ _ _ _ _ Bounds)(YhRF s cap C)Run)as(b&fin&Mb&L&Mem&Ptr&Grow&Hi&Tail&_&_&Gb& ->).
set(size:=YcyI cap)in*;set(next:=Yac hp size)in*.
destruct(YcyK _ _ _ _ _ next Bounds Grow Hi)as(Grown&Enough).
pose proof(Yd3H root s b floor hp next Frame Gb Mem)as Fb.
destruct(Ya5 _ _ _ _ Tail)as(u&Copy&Rest);destruct(Ya5 _ _ _ _ Rest)as(v&SetDep&Install).
assert(Nd:Ya b(strlit "nd")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Nb:Ya b(strlit "dep_n")used)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact N).
assert(Cb:Ya b(strlit "dep_cap")cap)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact C).
pose proof Bounds as[Flo Used Fits Upper];change(w2n hp<=2952790016)in Upper.
destruct(Qix.copy_call_range b u(var "nd")(var "dep")(var "dep_n")hp(w2n used)(proj1 Mb)Nd ltac:(rewrite n2w_w2n;exact Nb)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Copy)as(Lu&Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ YC2(copy_call(var "nd")(var "dep")(var "dep_n"))eq_refl b u _(proj1 Mb)Copy)).
pose proof(Yd3I root b u floor next(w2n hp)(w2n used)Fb Gu ltac:(lia)Range)as Fu.
assert(Ud:Ya u(strlit "nd")hp)by(unfold Ya;rewrite Lu;exact Nd).
assert(Un:Ya u(strlit "dep_n")used)by(unfold Ya;rewrite Lu;exact Nb).
assert(Uc:Ya u(strlit "dep_cap")cap)by(unfold Ya;rewrite Lu;exact Cb).
pose proof(YhRG u v _(var "nd")_ Ud SetDep)as ->.
pose proof(YhRG _ fin _ _ _(YhRF _ cap(Yat u(strlit "dep")(ValWord hp)(strlit "dep_cap")cap ltac:(discriminate)Uc))Install)as ->.
exists hp,used,size,next;split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply YaS]]|split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply Yat;[discriminate|exact Un]]]|split;[apply YcJ;[discriminate|apply YaS]|exact(conj Grown(conj Fu Enough))]]].
Qed.
End Qc3d.
Module Qc3e.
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
Import QT QU QN Qbe QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbe Qaj QJ Qab Qae QaID Qbt QaB Qass Qr7.
Lemma YhRI {F}(s t:state 64 F)hp:code s=Yi ->Yn s hp ->Ya s(strlit "mark")hp ->evaluate(Yc5q,s)=(None,t) ->Yx t=Yx s/\locals t=locals s.
Proof.
intros C Hp Mark Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "mark")]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "mark"))=Some(ValWord hp))in Mark;rewrite Mark in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(m&E&Arg& ->);injection E as<-.
destruct(YaG(Assign Global(strlit "heap_ptr")(Var Local(strlit "m")))_ _ _ _ eq_refl Body)as(u&Store&Ret).
rewrite(Yqg _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body eval lookup_kvar set_locals locals]in Store;rewrite Arg in Store.
destruct(is_valid_value _ _ _ _)in Store;[injection Store as<-|discriminate Store].
assert(G:globals s|+(strlit "heap_ptr",ValWord hp)=globals s).
{ apply fmap_ext;intro x;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|Ne];[subst x;symmetry;exact Hp|reflexivity]. }
split;[unfold Yx;cbn[set_locals set_global empty_locals set_globals globals memory dec_clock set_clock];rewrite G;reflexivity|reflexivity].
Qed.
Lemma YhRJ q:Ye6g q ->Ye6g(Seq Yc5q q).
Proof.
intros Next F s t hp out rv C H K O Room Run.
destruct(YaG Yc5q q s t rv eq_refl Run)as(u&Release&Tail).
destruct(YhRI s u hp C H K Release)as(Data&L).
apply(Ye6h s t u t out Data eq_refl);apply(Next F u t hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Release)C)).
- unfold Yn;rewrite(f_equal snd Data:globals u=globals s);exact H.
- unfold Ya;rewrite L;exact K.
- unfold Ya;rewrite L;exact O.
- exact Room.
- exact Tail.
Qed.
End Qc3e.
Module Qc3f.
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
Import QT QU QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbe Qeu QJ Qab Qae Qass Qasr Qr7 Ql3 Qc3e Qc3X Qax Qbg.
Definition YhRK:=match Yh guestFn_extract_deposit_data with|Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Lemma YhRL:Ye6g(Ye6d Ye6b).
Proof.
intros F s t hp out rv C Hp K O Room Run;split.
- exact(globals_check_sound _ YC2(Ye6d Ye6b)eq_refl s t _ C Run).
- apply(Ye6f Ye6b s t out rv);try assumption;repeat constructor;cbn;lia.
Qed.
Lemma YhRM:Ye6g YhRK.
Proof.
unfold YhRK;cbn[Yh guestFn_extract_deposit_data body].
repeat first[exact YhRL|apply YhRJ|apply Ye6i;[vm_compute;reflexivity|reflexivity|reflexivity|] |apply Ye6j;[discriminate|discriminate|] |apply Ye6k;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
Theorem YhRN {F}(s t:state 64 F)hp out rv:code s=Yi ->Yn s hp ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->evaluate(Yh guestFn_extract_deposit_data,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Proof.
intros C H O Room Run.
change(Yh guestFn_extract_deposit_data)with(Seq(If(Cmp NotEqual(Var Local(strlit "n"))(Const(n2w 576)))(Raise(strlit "BlockErr")(Const(n2w 60)))Skip) (DecCall(strlit "mark")One(strlit "heap_mark")[]YhRK))in Run.
destruct(YhQz _ _ _ _ _ _ _ Run)as(_&Tail).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&v&z&last&Args&Look&Call&Body& ->).
change(Some[]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Call;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?en)=_=>apply(Ye6h s _ en last out eq_refl eq_refl);apply(YhRM F en last hp out rv C H);[apply YaS| |exact Room|exact Body]end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O.
Qed.
End Qc3f.
Module Qc3g.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QU QaYw QJ QaZc Qaay QaC Qr7.
Import QBk Qd0 Qaj Qbf QaN QaC Qaay.
Definition YhRO:=map strlit["dep";"dep_n";"dep_cap"].
Definition YhRP(p:prog 64):=forall F(root s t:state 64 F)floor,mapped s ->Yd3F root s floor ->evaluate(p,s)=(None,t) ->Yd3F root t floor.
Lemma YhRQ {F}(root s t:state 64 F)floor:Yx t=Yx s -> (forall k,List.In k YhRO ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->Yd3F root s floor ->Yd3F root t floor.
Proof.
intros Eq Loc(base&used&cap&hp&D&N&C&Bounds&G&W);injection Eq as Mt Gt.
exists base,used,cap,hp;split;[unfold Ya;rewrite Loc by(cbv;auto);exact D|split;[unfold Ya;rewrite Loc by(cbv;auto);exact N|split;[unfold Ya;rewrite Loc by(cbv;auto);exact C|split;[exact Bounds|split;[congruence|intros a A;rewrite Mt;exact(W a A)]]]]].
Qed.
Lemma YhRR p:arithmetic_read_only(arithmetic_reader 8)p=true ->forallb(fun k=>framed k p)YhRO=true ->YhRP p.
Proof.
intros Check Names F root s t floor M Inv Run;apply(YhRQ root s t floor(YdJ _(Yb3 8)p Check s t _(proj1 M)Run));[|exact Inv].
intros k In;pose proof(proj1(forallb_forall _ _)Names k In)as Frame;exact(Ybg _ _ Frame s t _ Run Logic.I).
Qed.
Lemma YhRS p q:YhRP p ->YhRP q ->YhRP(Seq p q).
Proof. intros P Q F root s t floor M I Run;destruct(Ya5 _ _ _ _ Run)as(u&A&B);exact(Q F root u t floor(YI _ _ _ _ A M)(P F root s u floor M I A)B). Qed.
Lemma YhRT g p q:YhRP p ->YhRP q ->YhRP(If g p q).
Proof. intros P Q F root s t floor M I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|];try discriminate Run;destruct(negb _);[exact(P F root s t floor M I Run)|exact(Q F root s t floor M I Run)]. Qed.
Lemma YhRU g p:ordinary_with_bytes p=true ->YhRP p ->YhRP(While g p).
Proof.
intros Safe Body F root s t floor M I Run.
apply(proj2(Ybnu(fun st=>mapped st/\Yd3F root st floor)g p Safe(fun st X=>conj(proj1 X)(YhRQ root st(dec_clock st)floor eq_refl(fun _ _=>eq_refl)(proj2 X))) (fun a b X Ev=>conj(YI _ _ _ _ Ev(proj1 X))(Body F root a b floor(proj1 X)(proj2 X)Ev))s t(conj M I)Run)).
Qed.
Lemma YhRV key sh e p:~List.In key YhRO ->YhRP p ->YhRP(Dec key sh e p).
Proof.
intros Fresh P F root s t floor M I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|];[|discriminate Run];destruct(bool_decide _)eqn:Sh;[|discriminate Run].
destruct(evaluate(p,_))as[r u]eqn:Body;injection Run as -> <-.
assert(Pre:Yd3F root(set_var key v s)floor).
{ apply(YhRQ root s(set_var key v s)floor eq_refl);[|exact I];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
apply(YhRQ root u(YcX s u key)floor eq_refl);[|exact(P F root(set_var key v s)u floor M Pre Body)].
intros k K;unfold YcX;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
End Qc3g.
Module Qc3h.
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
Import QN QT QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaYw QJ QaZc Qaay QaC Qr7.
Import Qbf QaC Qaay Qc3g.
Lemma YhRW key sh f args p:~List.In key YhRO ->arithmetic_reader 8 f=true ->YhRP p ->YhRP(DecCall key sh f args p).
Proof.
intros Fresh Check P F root s t floor M I Run;destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&v&z&last&Args&Look&Call&Tail& ->).
rewrite(proj1 M)in Look.
pose proof(Yb3 8 f Check vs pc ls rt Look(set_locals ls(dec_clock s))z _(proj1 M)Call)as Eq.
set(mid:=set_var key v(set_locals(locals s)z))in*.
assert(Pre:Yd3F root mid floor).
{ apply(YhRQ root s mid floor Eq);[|exact I];intros k K;unfold mid,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Mm:mapped mid)by(exact(YI _ _ _ _ Call M)).
pose proof(P F root mid last floor Mm Pre Tail)as Res.
apply(YhRQ root last(YcX s last key)floor eq_refl);[|exact Res];intros k K;unfold YcX;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
End Qc3h.
Module Qc3i.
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
Import QN QT QU QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qae QaZ QU QaYw QJ QaA QaZc Qaay Qbg Qr7.
Import lemmas.
Import Qc3d Qc3f.
Local Abbreviation var k:=(Var Local(strlit k):exp 64).
Definition YhRX:exp 64:=Op asm.Add[var "dep_n";Const(n2w 192)].
Definition YhRY:exp 64:=Cmp asm.Lower(var "dep_cap")YhRX.
Definition YhRZ:=If YhRY YhRD Skip.
Definition YhRa data n:prog 64:=panLang.Call(Some(None,None))(strlit "extract_deposit_data") [data;n;Op asm.Add[var "dep";var "dep_n"]].
Definition YhRb data n:=Seq(YhRa data n)(Assign Local(strlit "dep_n")YhRX).
Lemma YhRc {F}(s:state 64 F)used:Ya s(strlit "dep_n")used ->eval s YhRX=Some(ValWord(YcyH used)).
Proof. intro H;unfold YhRX;cbn[eval extra.OPT_MMAP];unfold Ya in H;rewrite H;change(Some(ValWord(used+(n2w 192+n2w 0))%w)=Some(ValWord(YcyH used)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YhRd {F}(root s t:state 64 F)floor:mapped s ->Yd3F root s floor ->evaluate(YhRZ,s)=(None,t) ->YhRE root t floor.
Proof.
intros M Inv Run;pose proof Inv as(base&used&cap&hp&D&N&Cap&B&Fr).
unfold YhRZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Eval:eval s YhRY=Some(ValWord(if w2n cap<?w2n(YcyH used)then n2w 1 else n2w 0))).
{ unfold YhRY;cbn[eval];rewrite(YhRc s used N);change(FLOOKUP(locals s)(strlit "dep_cap")=Some(ValWord cap))in Cap;rewrite Cap.
cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;destruct(w2n cap<?w2n(YcyH used));reflexivity. }
rewrite Eval in Run;destruct(w2n cap<?w2n(YcyH used))eqn:Less.
- change(evaluate(YhRD,s)=(None,t))in Run;exact(YhRH root s t floor M Inv Run).
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as<-;apply N.ltb_ge in Less;exists base,used,cap,hp;auto 7.
Qed.
Theorem YhRe {F}(root s t:state 64 F)floor data n:mapped s ->YhRE root s floor ->evaluate(YhRb data n,s)=(None,t) ->Yd3F root t floor.
Proof.
intros M(base&used&cap&hp&D&N&Cap&Bounds&Fr&Enough)Run;destruct(Ya5 _ _ _ _ Run)as(u&Extract&AssignN).
pose proof(YcyL _ _ _ _ _ Bounds Enough)as(Addr&Flo&Fits&Inc).
assert(Dst:eval s(Op asm.Add[var "dep";var "dep_n"])=Some(ValWord(base+used)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in D,N;rewrite D,N;change(Some(ValWord(base+(used+n2w 0))%w)=Some(ValWord(base+used)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbP _ _ _ _ _ Extract Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[data;n;Op asm.Add[var "dep";var "dep_n"]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s data), (eval s n)in Args;try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extract_deposit_data")=Some([(strlit "data",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_extract_deposit_data,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Eout:Ya entry(strlit "out")(base+used)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(H:Yn entry hp)by(change(Yn s hp);unfold Yn;rewrite(proj1 Fr),FLOOKUP_UPDATE;reflexivity).
destruct(YhRN entry z hp(base+used)%w rv(proj1 M)H Eout ltac:(pose proof(w2n_lt hp);lia)Body)as(G&W).
pose proof(Yd3I root s z floor hp _ 192 Fr G Flo W)as Fz.
lazymatch type of AssignN with evaluate(_,?u)=_=>pose proof(YhRG u t _ _ _(YhRc u used N)AssignN)as ->end.
exists base,(YcyH used),cap,hp;split;[apply Yat;[discriminate|exact D]|split;[apply YaS|split;[apply Yat;[discriminate|exact Cap]|exact(conj Inc Fz)]]].
Qed.
End Qc3i.
Module Qc3j.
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
Import QN QT QQ Qbe Qda.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaZ QaYw QJ QaZc Qr7.
Import Qc3g Qc3h Qc3i QaYw.
Lemma YhRf data n:YhRP(Seq YhRZ(YhRb data n)).
Proof.
intros F root s t floor M Inv Run;destruct(Ya5 _ _ _ _ Run)as(u&Check&Add).
exact(YhRe root u t floor data n(YI _ _ _ _ Check M)(YhRd root s u floor M Inv Check)Add).
Qed.
Theorem YhRg:YhRP QaYw.request_loop.
Proof.
unfold QaYw.request_loop;cbn[Qda.declaration_named Yh guestFn_process_general_purpose_requests body].
repeat first[apply YhRf|apply YhRR;[vm_compute;reflexivity|reflexivity] |apply YhRU;[reflexivity|] |apply YhRS|apply YhRT|apply YhRV;[cbv;intuition discriminate|] |apply YhRW;[cbv;intuition discriminate|vm_compute;reflexivity|]].
Qed.
End Qc3j.
Module Qc3k.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qp1.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import QaYw Qc3X Qc3W Qp1 Qc3c Qda.
Definition YqX:=match declaration_named(strlit "i")Yg5 with Some(Dec _ _ _(Seq _ q))=>q|_=>Skip end.
End Qc3k.
Module Qc3l.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW QaX.
Import SourceSemantics.
Import QaT Qbs.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qp1.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import QaYw Qc3X Qc3W Qp1 Qc3c Qc3k QaZc QiE QaYF QeP.
Definition YhRh:=Seq QaYw.request_loop YqX.
Definition YhRi:prog 64:=Dec(strlit "dep_n")One(Const(n2w 0))(Dec(strlit "dep_cap")One(Const(n2w 0))(Dec(strlit "i")One(Const(n2w 0))YhRh)).
Lemma YhRj {F}key q(s sys:state 64 F):reached(Dec key One(Const(n2w 0))q)s sysbody sys ->let t:=set_var key(ValWord(n2w 0))s in reached(Dec key One(Const(n2w 0))q)s q t/\reached q t sysbody sys.
Proof.
intros R t;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|];inversion E;subst.
repeat match goal with H:eval _ _=Some ?v|- _=>progress cbn[eval]in H;injection H as<- end.
split;[eapply reached_child;[apply reached_root|exact E]|exact Next].
Qed.
End Qc3l.
Module Qc3m.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qac Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaI QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qp1.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Section Invariant.
Context {F}(start:state 64 F)(lower:N)(I:state 64 F->N->Prop).
Local Abbreviation root:=QG.entry_call.
Hypothesis stable:forall(s t:state 64 F)cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->I s cap ->I t cap.
Definition YhRk cap next p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->lower<=clock t ->I s cap ->I t next.
Definition YhRl(post:state 64 F->Prop)cap p:=forall s sys,reached root start p s ->reached p s sysbody sys ->lower<=clock sys ->I s cap ->post sys.
Hypothesis M:mapped start.
Lemma YhRm(post:state 64 F->Prop)cap next p q:Seq p q<>sysbody ->excludes_site YKa YY7 p=true ->YhRk cap next p ->YhRl post next q ->YhRl post cap(Seq p q).
Proof.
intros Diff No Write Tail s sys At R Cut T.
destruct(YZv s sys p q Diff No(path_mapped _ _ _ _ M At)R)as(mid&Run&Sub&Next).
apply(Tail _ _(reached_trans _ _ _ _ _ _ At Next)Sub Cut).
apply(Write s mid);[eapply reached_child;[exact At|apply seq_left_run]|exact Run|pose proof(Yas _ _ _ _ Sub);lia|exact T].
Qed.
Lemma YhRn(post:state 64 F->Prop)cap k sh f args q ps body rt:FLOOKUP Yi f=Some(ps,(body,rt)) ->YhRl post cap body -> (forall s ls outsh t rv,let en:=set_locals ls(dec_clock s)in reached root start(DecCall k sh f args q)s ->QJ.entry_call s f args body ls outsh ->reached root start body en ->evaluate(body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->I en cap ->I t cap) ->YhRl post cap q ->YhRl post cap(DecCall k sh f args q).
Proof.
intros Fn Within Returned Tail s sys At R Cut T;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as Ent;destruct H as(vs&Args&Look&NZ);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Fn Look)as Eq;subst end.
- lazymatch type of Next with reached _ ?st _ _=>apply(Within st sys(reached_child _ _ _ _ _ _ At Edge)Next Cut);exact(stable s st cap eq_refl eq_refl eq_refl eq_refl T)end.
- lazymatch goal with Run:evaluate(body,?en)=(Some(panSem.Return ?rv),?t),N:reached _ ?st _ _|- _=>assert(Visit:reached root start body en)by(eapply reached_child;[exact At|eapply bound_run;exact Ent]);pose proof(Yas _ _ _ _ Next)as Bound;change(clock sys<=clock t)in Bound;pose proof(Returned s _ _ t rv At Ent Visit Run ltac:(lia) (stable s en cap eq_refl eq_refl eq_refl eq_refl T))as Out;apply(Tail _ sys(reached_child _ _ _ _ _ _ At Edge)Next Cut);exact(stable t st cap eq_refl eq_refl eq_refl eq_refl Out)end.
Qed.
Lemma YhRo(post:state 64 F->Prop)cap p:excludes_site YKa YY7 p=true ->YhRl post cap p.
Proof. intros No s sys At R;pose proof(YaR _ _(proj1 header_excludes_system)p s _ _(proj1(path_mapped _ _ _ _ M At))No R)as Bad;discriminate Bad. Qed.
End Invariant.
End Qc3m.
Module Qc3n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qld QeB QeH Qqh QcM QJ Qae Qaa Qab QQ QT.
Open Scope N_scope.
Import Qau QZ Qcb QPt QUW.
Theorem YhRp {F}(s t:state 64 F)bo arr pl rows n bs cell rv:mapped s ->w2n pl+64<=w2n bo -> (forall idx,YE9 s bo arr idx ->w2n idx<8) ->YbR s bo arr pl rows n bs cell ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->YbR t bo arr pl rows n bs cell.
Proof.
intros M PlBefore Bound(Payload& (idx&Journal) &Index&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Floor&Buf&KeyEnd&Block&Cell&Buffer&KeyReg)Run.
pose proof(proj1 Dir)as H;pose proof(Bound idx Journal)as Ix.
pose proof(Ycxt _ _ _ _ Journal)as Output.
pose proof Journal as(h&key&log&bs0&tab&Old&Sk&J&Capacity&Low&Before&End&Gap&Out&Read).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Out as(Bo&Width& (q&Q&Fit&Hi) &Fields);rewrite H in Q;injection Q as<-.
destruct(YeeD s t hp bo arr idx rv M H Output Ix Run)as(top&Gl&Grow&Count&Frame).
pose proof(YeeF s t hp bo arr idx rv M H Output Ix Run)as Keep.
destruct(YeeI s t bs pl rows n bo arr idx rv M(proj1 Payload)Journal Ix Index Run)as(NewIndex&Transport).
assert(Top:Yn t top)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split.
- destruct Payload as(Bs&PlLow&PlEnd&RLo&REnd&Rows&N).
assert(PlWords:forall a,YD pl 64 a ->memory t a=memory s a)by(apply(Keep pl 64 ltac:(lia));unfold YU;left;lia).
split;[now rewrite Gl,FLOOKUP_UPDATE|split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]]].
split;unfold Yl in*;rewrite PlWords;try assumption;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exists(idx+n2w 1)%w;exact(YeeE s t bo arr idx rv M Journal Ix Run)|split;[exact NewIndex|]].
exists top,directory,parts,records,zones,keybuf,floor;split.
+refine(YqC s t hp top directory parts parts records zones Dir M D B Top ltac:(lia) (or_introl eq_refl)_ _).
*now rewrite Gl,FLOOKUP_UPDATE.
*intros base len Piece.
destruct(Yon s hp directory parts records zones Dir base len Piece)as(_&_&Last).
pose proof(Ywb s hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address base len Piece)as Begin.
apply(Keep base len Last);unfold YU;right;lia.
+split;[exact(Transport hp top parts records zones H Top Views)|].
split;[exact Address|split;[lia|split;[now rewrite Gl,FLOOKUP_UPDATE|auto]]].
Qed.
Import Qc3b Qab.
Lemma YhRq {F}(s:state 64 F)bo arr cap idx:YrF s bo arr cap ->YE9 s bo arr idx ->w2n idx<=cap.
Proof.
intros(q&Bound&hp&key&bs&tab&H&Sk&Low&Gap&Out&Read)J.
destruct(Ycxt _ _ _ _ J)as(h&k&b&t&H' &Sk' &Low' &Gap' &Out' &Read').
destruct Out as(_&_&_&Fields);destruct Out' as(_&_&_&Fields').
destruct(Fields 64 q(or_intror(or_introl eq_refl)))as(_&_&Val).
destruct(Fields' 64 idx(or_intror(or_introl eq_refl)))as(_&_&Val').
rewrite Val in Val';injection Val' as<-;exact Bound.
Qed.
End Qc3n.
Module Qc3o.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG.
Import SourceSemantics.
Import Qac QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qbs Qac.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qp1.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import QaYw Qc3X Qc3W Qp1 Qc3k QaZc QiE QaYF QeP Qc3l Qcb Qc3b Qc3c.
Local Definition YhRr {F}(s t:state 64 F)bo arr:=forall cap,YrF s bo arr cap ->YrF t bo arr cap.
  Local Lemma through_request_decl {F}(start:state 64 F)k sh expr q bo arr pl rows n bs cell:mapped start -> (forall s sys,reached QG.entry_call start q s ->reached q s sysbody sys ->YbR s bo arr pl rows n bs cell ->exists t,reached q s YqX t/\reached YqX t sysbody sys/\ YbR t bo arr pl rows n bs cell/\ YhRr s t bo arr) ->forall s sys,reached QG.entry_call start(Dec k sh expr q)s ->reached(Dec k sh expr q)s sysbody sys ->YbR s bo arr pl rows n bs cell ->exists t,reached(Dec k sh expr q)s YqX t/\reached YqX t sysbody sys/\ YbR t bo arr pl rows n bs cell/\ YhRr s t bo arr.
Proof.
intros M Tail s sys At R Cat.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _(reached_child _ _ _ _ _ _ At Edge)Next(Yx6 s(set_var k val s)bo arr pl rows n bs cell(path_mapped _ _ _ _ M At)eq_refl Cat))as(t&To&Rest&Ct&Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s(set_var k val s)cap eq_refl eq_refl eq_refl eq_refl C). }
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
End Qc3o.
Module Qc3p.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa6 QQ QY QgW QaX QG Qae.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qdf.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK Qai QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qp1.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import QaYw Qc3X Qc3W Qp1 Qc3c Qc3b Qc3l Qc3k Qc3m Qcb QdO.
Section RequestSuffix.
Context {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs cell:word 64).
Local Definition catalog(s:state 64 F):= (YbR s bo arr pl rows n bs cell).
Local Abbreviation counted s cap:=(YrF s bo arr cap).
Local Definition inv(s:state 64 F)cap:=forall t:state 64 F,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->counted t cap/\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap/\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count Cat t W G A B;split;[exact(counted_same bo arr s t cap W G A B Count)|].
pose proof Cat as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h&key&log&owner&tab&H&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H' in H,Alloc;injection Alloc as<-.
apply(YeAi s t bo arr pl rows n bs cell hp hp M H' ltac:(unfold Yn;now rewrite G) (conj(N.le_refl _)(proj2 Range))A B).
- intros a _ _;now rewrite W.
- intros k _;now rewrite G.
- exact Cat.
Qed.
End RequestSuffix.
Import Qc3o.
Import QaZa QgG.
Lemma YhRs input ctxt s0 k s sys lower bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yg5 s ->reached Yg5 s sysbody sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbR s bo arr pl rows n bs cell ->w2n pl+64<=w2n bo.
Proof.
intros D start At Reach Cut U P((Bs&_&PlEnd&_) & (idx&Journal) &_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(Ycxr input ctxt s0 k sys lower D(reached_trans _ _ _ _ _ _ At Reach)Cut U P)as(key&out&owner&_&BoSys&_&BsSys&Order).
destruct Journal as(h&buf&log&hdr&tab&_&_&_&_&_&_&_&_& (Bo&_) &_).
rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")Yoq Yg5=true)Reach)),Bo in BoSys.
rewrite(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init)_ _ _ _ C(eq_refl:keeps_key(strlit "bs")YdE Yg5=true)Reach)),Bs in BsSys.
injection BoSys as<-;injection BsSys as<-;lia.
Qed.
End Qc3p.
Module Qc3q.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qak.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qc3W Qc3T Qc3Y Qc3X Qc3a Qc3c Qcb.
Local Abbreviation catalog:=YbR.
Lemma YhRt {F}(s t:state 64 F)v:mapped s ->evaluate(YOD,s)=(Some(panSem.Return v),t) ->exists en fin rv,reached YOD s sysbody en/\ evaluate(sysbody,en)=(Some(panSem.Return rv),fin) /\Yj en=Yj s/\ Yj t=Yj fin/\clock t=clock fin.
Proof.
intros Ms Run.
change YOD with(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]YhQu:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(YhQu,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YhQu,cont))as[o last]eqn:Post;injection Run as -> <-.
destruct(YhQz _ _ _(panLang.Return(Var Local(strlit "out")))cont last v Post)as(_&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate Ret].
exists en,z,v0;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|].
split;[exact Body|repeat split;reflexivity].
Qed.
Import Qc3p.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
End Qc3q.
Module Qc3r.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcb QKd Qe2 Qc4 Qcx Qas QG QN QT QJ Qaf QQ Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qc3a Qr5 QFD QaY QaNd QbX QU.
Local Abbreviation body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Theorem YhRu {F}(start s e:state 64 F)lower bo arr pl rows n bs cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start body s ->YI2 s e ->YbR s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists tx log buf directory floor target,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya s(strlit "target")target/\Ya e(strlit "addr")target/\ Ya6 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M B U P Cut At(mid&ls&rt&Fresh& (vs&Args&Look&Tick) & ->)C CellOrder.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&buf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeEF start s mid lower bs pl rows n bo arr hp directory parts records zones buf cell floor M B Site U P Cut Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&J&Al&Low&High&Group&Active).
assert(Cm:code mid=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Fresh)(YN _ _(proj1 M)_ _ At))).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[arg|]eqn:A in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite Cm,Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[|discriminate Look].
injection Look as Local Rt;subst.
apply andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(YfI arg(eq_sym Value))as[target ->].
exists tx,log,buf,directory,floor,target;split;[exact J|split;[exact Buf|split;[exact(proj1 Bound)|split;[exact Low|split;[exact Al|split;[exact High|]]]]]].
split;[unfold Ya;rewrite(Yil _ _ _ _ Fresh)in A;exact A|split;[reflexivity|]].
lazymatch goal with|- Ya6 ?e _ _ _ _ _ _ _ _ _/\ _=>exact(YHA bs pl rows n bo arr tx log buf cell directory floor mid e eq_refl(conj Group Active))end.
Qed.
End Qc3r.
Module Qc3s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbs Qva QJ Qaf QT QN QY QaCj QvK QaCk Qav QG QQ Qak Qbj Qab QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QgW QtV Qai3 Qan Qag ProtectedGlobal QtT QuS QU QaRm.
Local Abbreviation sys:=(Yh guestFn_process_checked_system_transaction).
Local Theorem YhRv {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start sys s ->exists u v ret last,reached QG.entry_call start YCD u/\evaluate(YCD,u)=(Some(panSem.Return ret),v) /\ globals last=globals v/\reached YEb last sys s/\code last=Yi.
Proof.
intros C Path;destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(p&main&Root&More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct before_system_fork as(Closed&Spine&Shape&_).
assert(Mark:YKa sys=true)by reflexivity.
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in*end.
destruct(Ybdp _ _ 13 YpZ main sys s Closed C Spine(eq_refl:YKa sys=true)More)as(x&Prefix&To).
pose proof(YcSM 13 YpZ main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y91 YEb)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya3 _ _ _ _ To)as[(Bad&_)|(p&last&Edge&Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaR _ _ Closed Y91 _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y91,x)=(None,_) |- _=>destruct(Ydh x last None _ _ E)as(pc&l&sh&ret&v&Enter&Body&Frame&_)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(YCD,One)))by(vm_compute;reflexivity).
pose proof Enter as(values&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.
Theorem YhRw {F}(start s:state 64 F)ptr:mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start sys s ->Ya s(strlit "target")ptr ->w2n YG<=w2n ptr.
Proof.
intros M Base Root Ptr.
destruct(YcSJ true start s ptr(proj1 M)Root Ptr)as(site&caller&scope&key&rest&Visit0&Here&Good&Arg&G).
destruct scope;[discriminate Good|];pose proof(YcSK true key Good)as Member.
assert(Target:FLOOKUP(globals s)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct(YhRv start s(proj1 M)Root)as(u&v&ret&last&At&Run&Gl&From&Code).
destruct(YdYm start u v key ret Member M Base At Run)as(p&nib&K&_&_&_&Sp).
destruct sys_heap_checks as(_&_&_&_&Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check;unfold Y6M in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Code((proj1(forallb_forall _ _))Keys key Member)From)),Gl,K in Target.
injection Target as<-;exact Sp.
Qed.
End Qc3s.
Module Qc3t.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qcb Qe2 Qcx Qas Qan Qb9 QG QN QT QJ QQ QY Qai QU Qab Qah Qaw Qu4 Qba Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc3r Qc3a Qc3s QaYp QaI.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Theorem YhRx input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YI2 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->YbR s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists tx log buf directory floor target,system_builder_geometry s bs tx arr buf floor/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ Ya s(strlit "target")target/\Ya e(strlit "addr")target/\ w2n YG<=w2n target/\w2n target+24<=w2n bs/\ Ya6 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell directory floor/\ Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start Out Site U P Direct Visit Run Cut C Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(evaluate_clock _ _ _ _ Run)as Ct;pose proof(Yas _ _ _ _ Visit)as Ce.
destruct(YhRu start s e lower bo arr pl rows n bs cell M B U P ltac:(lia)Root Direct C Cell)as(tx&log&buf&dir&floor&target&J&Buf&Floor&Arr&Al&High&Target&Addr&Gr&Cat).
pose proof(YhRw start s target M B Root Target)as Sp.
destruct(Ycvo input ctxt s0 k s target D Root Target)as(hdr&Name&Near).
pose proof(proj1(proj1 C))as Bs;rewrite Bs in Name;injection Name as<-.
destruct(Yo3 input ctxt s0 k out checked s D Out Site)as(owner&Global&Sk).
rewrite Bs in Global;injection Global as<-.
pose proof(YwG input ctxt s0 k out checked s _ _ D Out Site Bs Sk)as KeyLow.
pose proof C as(_&_&_&h&d&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEnd&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YeEU bs pl rows n bo arr tx log buf cell dir floor Cell High KeyEnd ltac:(lia)input ctxt s0 k out e t target lower rv D Out(reached_trans _ _ _ _ _ _ Site Visit) (conj Gr Cat)ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P Run Cut)as(Gt&Catt).
exists tx,log,buf,dir,floor,target;split;[constructor;try assumption;unfold Yaj;lia|].
exact(conj J(conj Target(conj Addr(conj Sp(conj Near(conj Gr(conj Cat(conj Gt Catt)))))))).
Qed.
End Qc3t.
Module Qc3u.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qcb Qe2 Qcx Qas QaiF QkI Qave Qan Qb9 QG QN QT QJ Qaf QY Qai QU Qaz Qab Qu4 Qa6 Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import QawH QfA QawJ QLL Qau Qaz Qh9 QhW Qc1 QaI.
Import QaYp Qag ProtectedGlobal QgW QfE QaW Qbd QnM QkH Qd4 Qjp Qa6.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Lemma YhRy input ctxt s0 k s p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start checked s ->reached checked s p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe(eq_refl:YfA Yeg YKa YP4 checked=false)Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full)).
exact(Y3s input ctxt s0 k st D Visit).
Qed.
Theorem YhRz input ctxt s0 k out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in w2n YG<=w2n pl -> (forall nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->reached QG.entry_call start Yaq out ->reached Yaq out checked sys ->reached checked sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->YbR sys bo arr pl rows n bs cell ->Ya6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall a,Yf6 pl bo a ->memory last a=memory en a.
Proof.
intros D start Sponge NibOrder Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo3 input ctxt s0 k out checked sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(YwG input ctxt s0 k out checked sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(YeFZ pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)a Field)as(Above&Apart).
destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base&len&R&W).
refine(proj2(YeFe bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr input ctxt s0 k out en last target lower rv(fun st=>memory st a=memory en a)D Out Ext(conj Tables Cat)Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
destruct(QaYp.Ycvp input ctxt s0 k sys _ v D Root AtW)as(nibOwner&nib&Owner&Nib&NibBs).
pose proof(YhRy input ctxt s0 k sys _ v D Root AtW)as Eq;rewrite Nib in Eq.
pose proof(NibOrder nib(eq_sym Eq))as NibLow.
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold YD in W;lia).
refine(eq_trans _ Seen).
apply(YkW v z a ret(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia)ltac:(lia)U P Witness TimeZ).
Qed.
End Qc3u.
Module Qc3v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QdO Qqh QJ Qab QQ QT Qeh Qag.
Open Scope N_scope.
Import Qcb Qc3a.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition YhS0:=Eval vm_compute in call_closure 5000[] [strlit "ext_code_of"].
Definition YhS1 f:=existsb(fun k=>bool_decide(k=f))YhS0.
Example checked_ext_globals_ok:forallb(fun k=>forallb(Qag.entry_ok k YhS1)(functions guestAst) &&keeps_key k YhS1 ext)Yha=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhS2 {F}(s e t:state 64 F)rv:mapped s ->YI2 s e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->forall k,List.In k Yha ->FLOOKUP(globals e)k=FLOOKUP(globals s)k/\ FLOOKUP(globals t)k=FLOOKUP(globals e)k.
Proof.
intros M(mid&ls&rt&Fresh&Ent& ->)Run k In.
pose proof checked_fresh_catalog_globals as Fr;pose proof checked_ext_globals_ok as Ex.
rewrite List.forallb_forall in Fr,Ex;specialize(Fr k In);specialize(Ex k In).
apply Bool.andb_true_iff in Fr as(Fc&Fk);apply Bool.andb_true_iff in Ex as(Ec&Ek).
split;[exact(Yao _ _ Fc(_,s)(proj1 M)Fk _ _ Fresh)|].
exact(Yao _ _ Ec(ext,set_locals ls(dec_clock mid)) (proj1(YI _ _ _ _ Fresh M))Ek _ _ Run).
Qed.
End Qc3v.
Module Qc3w.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qcb Qas Qan Qb9 QG QN QT QJ QQ Qac QY Qai Qab Qah Qba Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc3r Qc3a.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Import Qc3t Qc3u Qc3v QXE Qev QfA Qd4 Qc1 QZ.
Theorem YhS3 input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl -> (forall nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->w2n cell+8<=w2n bs ->YbR s bo arr pl rows n bs cell ->YI2 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->YbR e bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros D start Out Site U P Sponge Order Cell C Direct Visit Run Cut Before.
destruct(YhRx input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell D Out Site U P Direct Visit Run Cut C Cell)as(tx&log&buf&dir&floor&target&Geo&Log&Arg&Addr&Sp&Near&Gr&Cat&Gt&Catt).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
pose proof(YhS2 s e t rv Ms Direct Run)as Keys.
destruct Geo as[Buf KeyOrder KeyEnd Arr Al High Floor].
assert(EGeo:system_builder_geometry e bs tx arr buf floor).
{ constructor;try assumption;unfold Ybm;rewrite(proj1(Keys(strlit "bal_key_buf")ltac:(unfold Yha;cbn[List.In];tauto)));exact Buf. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj1(Keys(strlit "journal")ltac:(unfold Yha;cbn[List.In];tauto)));exact Log. }
pose proof(proj1(proj1 Before))as Bs.
destruct(Yo3 input ctxt s0 k out ext e D Out(reached_trans _ _ _ _ _ _ Site Visit))as(owner&Be&Sk).
rewrite Bs in Be;injection Be as<-.
assert(Covers:forall a,Yf6 pl bo a ->memory t a=memory e a).
{ unfold Yaj in KeyOrder.
assert(Low:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
exact(YhRz input ctxt s0 k out s e t lower bs pl rows n bo arr tx log buf cell dir floor target rv D Sponge Order Out Site Visit Arg Addr C Gr Cat Cell High ltac:(lia)ltac:(lia)Low ltac:(lia)U P Run Cut). }
destruct Before as(Payload& (idx&Journal) &_).
pose proof Journal as(h&key&j&hdr&tab&_&_&_&_&_&_&_&_&Old&_).
pose proof Gt as(hp&os&fs&Hp&_&Limit&BsEnd&TxEnd&Bst&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_).
apply(Yenf e t bs pl rows n bo arr tx log buf cell dir floor idx idx EGeo Journal Sk Bs Je);try assumption.
- intros key0 In;exact(proj2(Keys key0 ltac:(unfold Yha;cbn[List.In]in*;tauto))).
- destruct Old as(Bo&Bound&_&Fields).
split;[rewrite(proj2(Keys(strlit "bo")ltac:(unfold Yha;cbn[List.In];tauto)));exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact Hp|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit&Mem&W).
split;[exact Fit|split;[now rewrite Dom|]].
unfold Yl;rewrite Covers;[exact W|unfold Yf6;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto].
- destruct Payload as(_&Low&End&Rows&Size&Values&Count);split;[exact Bst|].
repeat split;try assumption;unfold Yl;rewrite Covers by(unfold Yf6;cbn[List.In];tauto);assumption.
Qed.
End Qc3w.
Module Qc3x.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import Qc3W Qc3T Qc3Y Qc3X Qc3a Qc3b Qc3c Qcb.
Local Abbreviation catalog:=YbR.
Import Qc3q QZ QcM.
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Lemma YhS4 {F}(s:state 64 F)bo arr pl rows n bs cell idx:catalog s bo arr pl rows n bs cell ->Yl s bo 64=panSem.Word idx ->YrF s bo arr(w2n idx).
Proof.
intros(_& (j&J) &_)Word.
pose proof J as(h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (_&_&_&Fields) &_).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_&_&W).
rewrite Word in W;injection W as<-;exists idx;split;[lia|exact(Ycxt _ _ _ _ J)].
Qed.
End Qc3x.
Module Qc3y.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qas QaH FrameIterationWork QU QbU QfF Qab QaU QY QG QN QT Qaf QJ.
Import Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import finite_map.
Import Qaw9 Qb3s QfA Qc35 QbB QawB Qc3D Qawk Q4Z QEH Qc3E.
Import Qc3V.
    Import QaU.
Import panLang.
Import QN QT QJ Qaf QaM Qdc QbU QbB QU ProtectedGlobal.
Import Parameters.
Import Qak QY QgW QaX Qaq QaT QG.
Import lemmas.
Import QU Qak QhI QbY Qab Qat QfS.
Import Qas Qa9 QaQ.
Import alignment.
Import Qd7 QbU QbB QJZ Qa9 QbX QtT QhA Qc3L Qc3M Qak Qc3N.
Import extra.
Import asm.
Import QN QT QJ QG QbY QaX QaM Qh5 QY Qaf Qak QvP Qab QaU.
Import SourceSemantics Parameters.
Import Qaf QJc Qat Qa9 QbU Qef QN QT QU QG QJ Qak QbY QaX QPM QY QaP QaU Qab QvP Qh5.
    Definition YNk(start sys:state 64 HostMemory.HostMemory)(lower:N)(a:word 64):Prop:=forall en u v,reached(Yh guestFn_process_unchecked_system_transaction)sys QaH.Ycq en ->evaluate(QaH.Ycq,en)=(Some(panSem.Return v),u) ->lower<=clock u ->memory u a=memory en a.
Definition YhS5(start sys:state 64 HostMemory.HostMemory)(lower:N)(a:word 64):Prop:=forall w,reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 w -> (forall en z out,Yj en=Yj w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->reached QG.entry_call start Ybk en ->evaluate(Ybk,en)=(Some(panSem.Return(ValWord out)),z) ->lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->forall p st args pc ls sh v u,top_reached Ybk en p st ->YJ p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\ (forall en z out,Yj en=Yj w ->forall u v,reached QG.entry_call start Ybk en ->evaluate(Ybk,en)=(Some(panSem.Return(ValWord out)),z) ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yec u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->Ya u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(YaY,u)=(None,v) ->lower<=clock v ->memory v a=memory u a).
Import panLang.
Local Lemma YhS6:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(QaH.Ycq,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YhS7(start sys:state 64 HostMemory.HostMemory)lower(a:word 64):code sys=Yi ->YNk start sys lower a -> (forall u v,reached(Yh guestFn_process_unchecked_system_transaction)sys Yec u ->evaluate(YaY,u)=(None,v) ->memory v a=memory u a) ->YhS5 start sys lower a.
Proof.
intros C Pm Keep w W;split.
{ intros en z out Same Actual Visit Call Cut req Lo Hi p st args pc ls sh v u Path Here Enter Eval.
pose proof(YdKK Path)as Reach.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Reach Step)as Child.
pose proof(YaP _ _ _ _ Child)as T;rewrite Call,Eval in T;cbn[snd]in T.
destruct Enter as(vs&Args&Lookup&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _(reached_trans _ _ _ _ _ _ Actual Reach))YhS6 Lookup)as ->.
exact(Pm _ u v(reached_trans _ _ _ _ _ _ Actual Child)Eval ltac:(lia)). }
intros en z out Same u v Visit Call Here Mem G Cl Out req Lo Hi Inc0 Cut;exact(Keep u v Here Inc0).
Qed.
End Qc3y.
