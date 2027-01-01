From Candidate Require Import ProofBatch0111 ProofBatch0059 ProofBatch0055 ProofBatch0000 ProofBatch0121 ProofBatch0070 ProofBatch0034 ProofBatch0014 ProofBatch0007 ProofBatch0018 ProofBatch0001 ProofBatch0045 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0124 ProofBatch0063 ProofBatch0078 ProofBatch0013 ProofBatch0080 ProofBatch0086 ProofBatch0056 ProofBatch0097 ProofBatch0022 ProofBatch0067 ProofBatch0054 ProofBatch0075 ProofBatch0085 ProofBatch0120 ProofBatch0122 ProofBatch0090 ProofBatch0035 ProofBatch0083 ProofBatch0012 ProofBatch0002 ProofBatch0123 ProofBatch0084 ProofBatch0099 ProofBatch0100 ProofBatch0006 ProofBatch0081 ProofBatch0058 ProofBatch0066 ProofBatch0082 ProofBatch0062 ProofBatch0044 ProofBatch0003 ProofBatch0096 ProofBatch0021 ProofBatch0057 ProofBatch0036 ProofBatch0064 ProofBatch0065 ProofBatch0023 ProofBatch0089 ProofBatch0010 ProofBatch0040 ProofBatch0011 ProofBatch0092 ProofBatch0004 ProofBatch0077 ProofBatch0009 ProofBatch0046 ProofBatch0032 ProofBatch0073 ProofBatch0043 ProofBatch0047 ProofBatch0095 ProofBatch0103 ProofBatch0098 ProofBatch0091 ProofBatch0051 ProofBatch0093 ProofBatch0076 ProofBatch0094 ProofBatch0060 ProofBatch0072 ProofBatch0114 ProofBatch0074 ProofBatch0118 ProofBatch0020 ProofBatch0029 ProofBatch0068 ProofBatch0088 ProofBatch0052 ProofBatch0053 ProofBatch0119 ProofBatch0019 ProofBatch0026 ProofBatch0108 ProofBatch0101 ProofBatch0116 ProofBatch0104 ProofBatch0087 ProofBatch0106 ProofBatch0071 ProofBatch0105 ProofBatch0069 ProofBatch0041 ProofBatch0028 ProofBatch0038 ProofBatch0079 ProofBatch0117 ProofBatch0061 ProofBatch0005 ProofBatch0037 ProofBatch0113 ProofBatch0049.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require Lia.
Module QcRg.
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
Import HostMemory.
Import extra.
Import QGR QB4 Qlt Qqz QT QcLo Qli Qaw QaF Qap Qbl Qah QQ Qf2 Qac QWL Qai QgV Qaq QJ Q1j Qfz QpW QY Qnc QN Qkc SiteTracker Qdu QG Qos.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLQ input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->Yhc(before_mark mark body)h(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
pose proof(Yi4s input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yg4 mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxt _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMo start a Yz lower site' x args Map(Qaw.Yaa _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YI3(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YTT(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YPx(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia. }
destruct(YiKp a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz&Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first x z(conj(proj1(proj1(proj1(proj1 Ix))))Idx)_ _ Dom Byte Keep)).
+intros key I;cbn[Ynv List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(YiS a x z _ _ _ _ _ _ Pack _).
apply YhOn;[|intros b _ L;exact(Keep b L)].
intros X R;refine(Yji x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[Yzh List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End QcRg.
Module QcRh.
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
Import HostMemory.
Import extra.
Import QfZ QcA Quw Qji QkC QU Qkq Q2L Q0f QwB Q8U Qko QaF Qbl QaV QCw Qbo QaM QQ Qac Qai QJ Qab Qaj QcRf QcRg Q1j QcOg QcRX QcRU QY QN QG QSe.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yp8 YcK).
Theorem YiLR input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJh a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->YjZ en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->evaluate(Yby,en)=(r,t) ->Yah r ->let Q:=YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first in Q t \/exists h z w last v,reached Yby en YcK h/\Q h/\Yj t=Yj z/\ evaluate(YcK,h)=(r,z) /\reached YcK h YhP w/\Q w/\ evaluate(YhP,w)=(v,last) /\Yj t=Yj last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiLP input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca D U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaX v ->Q pre).
{ intros pre v Prefix Good.
refine(YiLA a e o ev rec bs pl rows n bo arr tx log builder msg fence first h pre _ v YPf YiDm Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YPf,YNK in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YiLQ input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first Yp8 YcK site args D U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Yp8(Seq YhP(panLang.Return(panLang.Const(n2w 1))))w YcK h/\ reached Yby en(Seq YhP(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq YhP(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDG _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiL5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first z t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiL5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre w Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiDn w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End QcRh.
Module QcRi.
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
Import HostMemory.
Import extra.
Import QfZ Qyi QU Qkq Q8V Q0f QwB Qko QaF Qs4 QQ Qac Qai QJ Q91 QcRh QcRO Q1j Qru QcRD Qzi QY QN QG QpF.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLS input ctxt s0 k lower(a u e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->w2n rec+104<=w2n ev ->YKs d e ev rec ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall en,reached(YfB d)e Yby en ->YJh a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152) -> (forall w last v,reached Yz a YhP w ->YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Yu0 w msg ->evaluate(YhP,w)=(v,last) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Y3w a last ev rec tail) ->YiKv a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder.
Proof.
intros D start U P Site Handler Body Low Me Gap(_&_&Setup)Journal Sender Child en t r At Run Flow Cells Words Index Pass.
destruct(YVN d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(Yho e pre en ev rec Eq(conj Banks Buffer))(conj _(conj Words(conj Index Pass)))).
intros c q Fr G Cl Hand _;exact(Cells c q Fr G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(YiLR input ctxt s0 k lower a u en e e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link Journal Init Run Flow)as[(_&Q&_&_&Pack)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ left;exact(conj Q Pack). }
assert(F:YrA r).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiEX input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1 Live)))Call Rest F)as Launch.
right;split.
- destruct Cases as[(_&Ret)|(_&Err)];auto.
- refine(YiKr a last t ev rec tail Exit(Child w last v(reached_trans _ _ _ _ _ _ Rh(reached_trans _ _ _ _ _ _ V Call))Iw Launch Test _)).
destruct Cases as[(-> &_)|(-> &Err)];auto.
Qed.
End QcRi.
Module QcRj.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdl QZ QwB QdM Qko QaF QbD Qah Qpf QQ Qbu Qac Qai QJ Qab QcRi QcRN QcRO Q1j Qru QcOx QcRD Qzi Qey QY QN QG QpF QdB Qkg Qa0 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLT root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec) ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) -> (forall d e,reached Yz a(YfB d)e ->Yj e=Yj a ->forall w last v,reached Yz a YhP w ->YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Yu0 w msg ->evaluate(YhP,w)=(v,last) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->Y3w a last ev rec tail) ->YiKS op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Child.
refine(YiKo root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready _).
intros d e t r Kind At Eq Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YiEV input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
refine(YiKw root stack l a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r Nest X Arena Chain Me Flow _).
exact(YiLS input ctxt s0 k lower a u e d ev rec tail bs pl rows n bo arr tx log msg fence first builder D U P Site At Body Low Me Gap Ctx Journal Sender(Child d e At Eq)).
Qed.
End QcRj.
Module QcRk.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qvv QGR Qdl QD8 QeA QZ QU QC1 QcLv QwB QdM Qko QaF QbD Qah Qpf QQ Qbu Qac Qai QJ Qab QGL QcRO QcRQ Q1j QcRj Qru QcRD Qzi Qey QY QN Qkc QG QpF QdB Qkg Qa0 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLU root stack tail l input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Yu0 w msg ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->Y3w a last ev rec tail.
Proof.
intros D start U P Root Rd Body Cut Nest X Arena Chain Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YRP w bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi5E w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
assert(Any:Yi5D w).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca;auto 8. }
pose proof(proj1(Yi5H input ctxt s0 k lower a u w last e ev rec ex D U P Root Rd Body Cut Fr Gap Any Bank Run))as Bz.
destruct(Yi5F msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(Ym7 w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yl s m 32=panSem.Word ca)by(unfold Yl;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
pose proof(YiL0 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as Step.
destruct(YiBH bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as(_&_&_&_&_&High).
destruct(Yft w ev rec(proj1(proj1 Bank)))as(q&Q&Low&Cap).
rewrite Sp in Q;injection Q as<-.
assert(Above:forall p,w2n rec<=w2n p ->memory last p=memory w p).
{ intros p H;rewrite(f_equal fst Data:memory last=memory z),High by lia.
now rewrite(f_equal memory Frame:memory s=memory w). }
pose proof(proj1(YiKp a e e w last ev rec Fr Gap Bank Bz Above Quiet Words))as Cells.
refine(YiKs a last ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells _).
refine(YiS a w last _ _ _ _ _ _ Pack _).
refine(YiS w s last _ _ _ _ _ _(Ypf w s _ _ _ _ _ _ Frame)_).
refine(YiS s z last _ _ _ _ _ _ Step _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
intros O R;split;[|intros;now rewrite(f_equal fst Data:memory last=memory z)].
refine(proj1(YgQD z last bs tx msg fence first Data _ _ O R)).
- now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w).
- now rewrite Bl,B,(f_equal be Frame:be s=be w).
Qed.
Lemma YiLV root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec) ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) -> (forall d e,reached Yz a(YfB d)e ->Yj e=Yj a ->forall w last,reached Yz a YhP w ->YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Yu0 w msg ->evaluate(YhP,w)=(None,last) ->Y3w a last ev rec tail) ->YiKS op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Normal.
refine(YiLT root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w last v Hit Live Launch Run[->|(ex& ->)].
- exact(Normal d e At Eq w last Hit Live Launch Run).
- exact(YiLU root stack tail l input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first ex D U P Site Hit Body Low Nest X Arena Chain Journal Live Launch Run).
Qed.
End QcRk.
Module QcRl.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ Qvv Qbg3 QGR Qdl QeA QZ Qhw QU QcLe QC1 QwB QdM Qko QaF Qaa Qap QbD Qah Qs4 QrE Qpf QQ Qbu QcOl Qac Qai QzN QJ Qab QGL QcRO QcRP QcRQ Q1j QcRk Qru QcOm QcRD Qzi Qey QY QN Qkc QG QE6 QpF QdB Qkg Qa0 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLW input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->Yu0 w msg ->evaluate(YhP,w)=(None,mid) ->exists child z last rv,reached Yz a YeQ z/\ YX6 z ev rec child(n2w 2) /\Yiz z(strlit "csnap"::YfL) /\ YZ z/\YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first z/\ Yu0 z msg/\evaluate(YeQ,z)=(Some(panSem.Return rv),last) /\Yj mid=Yj last.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiE2 w mid ev rec(proj1 Mw)(proj2(YiBG w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiE3 w s msg Frame Seed Launch)as Start.
destruct(YRP s bs pl rows n bo arr tx log builder msg fence first Start(Yfg w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi5A s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi5B input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(Yho e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YiL0 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YiBH bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yft s ev rec(proj1(proj1(Yho e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(YiKp a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q&W).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj(YWY input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ pose proof(proj1(YM0 input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
refine(conj Iz(conj Q(conj W(conj(YiKx z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(YiS a w z _ _ _ _ _ _ Pack(YiS w s z _ _ _ _ _ _(Ypf w s _ _ _ _ _ _ Frame)Step)). }
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yl;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a YeQ z _ D Root Visit(proj1 journal_globals_fixed)) (eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
Lemma YiLX root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec) ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) -> (forall d e,reached Yz a(YfB d)e ->Yj e=Yj a ->forall z child last rv,reached Yz a YeQ z ->YX6 z ev rec child(n2w 2) ->Yiz z(strlit "csnap"::YfL) ->YZ z ->YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->Yu0 z msg ->evaluate(YeQ,z)=(Some(panSem.Return rv),last) ->Y3w a last ev rec tail) ->YiKS op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Opened.
refine(YiLV root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w mid Hit Live Launch Run.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiLW input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Fr Gap Journal Live Launch Run)as(child&z&last&rv&Vis&Bind&Keys&Ga&Lz&Seed&Test&Exit).
exact(YiKr a last mid ev rec tail Exit(Opened d e At Eq z child last rv Vis Bind Keys Ga Lz Seed Test)).
Qed.
End QcRl.
Module QcRm.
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
Import QCi QfZ QGK Qzv Qc2Z Qc2a QHP QDs Qdl QD8 QbZ QqS Qas QZ QT QcS Qca QcK Qil Qaa Qap QaG Qah QbP QQ QbF Qac Qai Qy5 Qaf QJ Qab QY QN Qc5 QG Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:Qas.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Lemma YiLY input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->Ytq pre entry bs tx msg fence first ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Ycp bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Ready final/\Ytq pre final bs tx msg fence first.
Proof.
intros D start U P R Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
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
Section Start.
Context(bs pl rows n bo arr tx log:word 64).
Context(builder:Qas.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Lemma YiLZ input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Tables entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Ycp bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->Ytq entry final bs tx msg fence first.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(Id:You entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Init)))as Fields.
unfold YgC;split;apply Fields;cbn[tx_rows List.In];tauto. }
exact(proj2(YiLY entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr cm sender recipient out D U P R(Ywr entry entry _ _ _ _ _ eq_refl)Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh(conj Init Id)J From To A C)).
Qed.
End Start.
End QcRm.
Module QIG.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qbg0 Qbg1 QZ Qhw QT Qa4 QU Qc8 QQ Qnq QzN QJ Qab Qaj Qnk QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiLa {F} root(start z t:state 64 F)m ev rec ret:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->Yiz z(strlit "csnap"::YfL) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->reached root start YeQ z ->evaluate(YeQ,z)=(Some(panSem.Return ret),t) ->exists en opened child cr entry final out,reached root start(Yh guestFn_frame_open)en/\Yj en=Yj z/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\Yju entry cr ev rec(n2w 2)m/\ (forall a,~YIJ cr a ->memory entry a=memory opened a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof.
intros M Cm Kind Sc Ev Cur Reach Run.
destruct(Yghd root start z t m ret(proj1 M)Cm Kind Reach Run)as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y5o en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbQI en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite B;exact(YI _ _ _ _ Open Me)).
assert(Sr:Yiz ready(strlit "csnap"::YfL))by(unfold Yiz,Ya;rewrite L;exact Sc).
destruct(Yghe root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)as(entry&final&out&Site&Mp&Ge&Sp&O&S&A&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold Yju.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yl entry cr j=Yl opened cr j).
{ intros j J;rewrite(Links j J);unfold Yl;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yl in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj _(conj Call End)).
intros a H;rewrite(Other a H);now rewrite W.
Qed.
End QIG.
Module QcRn.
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
Import Qvv QGk QGl Qzv QbgV QbgU Qdl QD8 QbZ QeA QZ Qhw QU QC1 Qan QaF Qaa QbQ Qap Qbk Qah QQ QbF Qac Qai QzN QJ Qab QGL Q1j QcRm QIG Qzi QY QN Qau Qkc QG QE6 Qae Qbb Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLb input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log builder msg fence first m v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached Yz a YeQ z ->YX6 z ev rec m(n2w 2) ->Yiz z(strlit "csnap"::YfL) ->YZ z ->YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->Yu0 z msg ->evaluate(YeQ,z)=(Some(panSem.Return v),last) ->Ytq z last bs tx msg fence first/\ (forall q,w2n rec<=w2n q ->memory last q=memory z q).
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena(Bank&_&_&Ix&_)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(YRP z bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(Yft z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiLa Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(Ym7 z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(Yfr z op entry _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At DRun Call)).
split.
2:{ assert(Mode:Yz1 entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(Ygit input ctxt s0 k lower entry final child cr m out D U P TimeE Entry Act C Fc Bottom Gap Link Mode Call)as(_&_&Keep&_).
intros q Hi;rewrite(f_equal fst End:memory last=memory final),Keep;[apply Upper;lia|].
split;[right;lia|intro Eq;rewrite Eq,Yq in Hi by lia;lia]. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YiLZ bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out D U P Entry Call TimeE Low Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
refine(YrE z entry last _ _ _ _ _ _(YrE entry final last _ _ _ _ _ Final(YgQD final last _ _ _ _ _ End _ _))).
- intros X R;split;[exact(proj1 Switch X(Ya0 z op _ _ _ _ _ E X R))|].
intros ptr len Part _ q Cell.
destruct R as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len Part)as(_&_&Roof).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold YD in Cell;lia.
- rewrite Dl,Df,(YbH _ _ _ _ At);exact(YbH _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End QcRn.
Module QcRo.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZV Qdl QbZ1 QZ QdM Qko QaF Qaa QbD Qpf Qbu Qai QJ Qab QcRO QcRl QcRn Qru QcRD Qey QN QG QpF QdB Qkg Qa0 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLc root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec) ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) ->YiKS op Yz a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
refine(YiLX root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq z child last rv Reach Bind Sc ArenaZ Live Launch Call.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiLb input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log builder msg fence first child rv D U P Site Body Low Fr Gap Journal Reach Bind Sc ArenaZ Live Launch Call)as(Move&Above).
destruct Live as(_&Cells&_&_&Pass).
destruct(YiKs a z ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells Pass)as((Heap& (lbl&Place&Slot)) &Keep).
refine(conj(conj _(ex_intro _ lbl _))_).
- destruct Chain as(owns&R&Chain).
intros p r I b len Seg q Q.
destruct(Chain p r I b len Seg)as(Own&Floor).
rewrite(proj2(Move owns(proj1(Pass owns R)))b len Own Floor q Q).
exact(Heap p r I b len Seg q Q).
- assert(Same:forall i,i<280 ->Yl last ev i=Yl z ev i).
{ intros i Hi;apply Above.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YEY;rewrite !Same by lia;exact Place|now rewrite Same by lia].
- destruct Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
intros q Own High.
destruct(YgRR a root stack ev rec tail l hp q Nest X Hp Hi Own High)as(Cls&_).
rewrite(Above q(proj1(proj2(proj2 Cls))));exact(Keep q Own High).
Qed.
End QcRo.
Module QcRp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA Qhx Qq7 Qgd QeJ Qdl QbZ QcE QcOh QdM Qco QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QbD Qbp QaP QaH Qbu QkJ QhV Qai Qay Qb4 QJ Qab QcRo QcRD QiV QdL QjV Qpn Qim Qi4 Qey QY QkB QaR QN QG Qao QdU QkK Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Definition YiLd(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live Aux:state 64 HostMemory.HostMemory->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Live x ->Aux x ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(b:word 8),let a:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) -> ~YbS(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Ye6 a b ->List.In(w2n b)Yf2 ->(w2n b=240 \/w2n b=245) ->YZ a ->forall ev rec tail root stack l,YaC x ev rec tail ->xinv ev rec tail l a ->nested_frames root stack((ev,rec)::tail) ->Yad x ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YiKS(w2n b)Yz a a ev rec tail.
Lemma YiLe input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Ynp start lower ->YAe start lower -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yj a=Yj x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yjv head msg owns) ->YiLd start head lower bs tx msg fence first Live(fun x=>Yo4 bs tx msg fence first x/\Yp2 head bs msg x).
Proof.
intros D start U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx(Keys&Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yem x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail C Keys Saved).
- refine(YuM head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YuQ head bs msg x ev rec tail Targets C Missing). }
pose proof(Yfh bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(Yoz bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)as(_&Links&W1&W2).
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
destruct Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(CallerLinks bs tx Bs Ts)as(Fields&Rows&_).
refine(YiLc root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder(w2n op)D U P Site Lop Body Low Nest X Arena Pb Lay Targ Chain _ _ _ Jname Fields Rows).
- pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(YiDx input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq))).
- rewrite !Ybx;exact(f_equal panSem.Word(proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c&cr&r&t&_&_&_&_&_& (floor&Access) &L&H).
intros h Ptr.
destruct(YyC a bs tx h msg fence first owns c floor r t(Ya0 x a bs tx msg fence first eq_refl owns R)Ptr Access L H)as(A&_&_&_&Ra&_).
exists r;split;[rewrite A,L;apply Ybx|exact Ra].
Qed.
End QcRp.
Module QcRq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeJ QcE QdM QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QbD Qbp QaP Qbu QkJ Qay Qb4 QJ QcRD Qey QN QG Qao Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Definition YiLf(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live Aux:state 64 HostMemory.HostMemory->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Live x ->Aux x ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(b:word 8),let a:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) -> ~YbS(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Ye6 a b ->List.In(w2n b)Yf2 ->(w2n b=241 \/w2n b=242) ->YZ a ->forall ev rec tail root stack l,YaC x ev rec tail ->xinv ev rec tail l a ->nested_frames root stack((ev,rec)::tail) ->Yad x ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YiKS(w2n b)Yz a a ev rec tail.
End QcRq.
Module QcRr.
Import Qbo QGR.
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
Import SourceSemantics.
Import HostMemory.
Import QZ QT Qb1 QaF Qap Qcf QcNf Qft QbD Qah QaV Qql QQ QbF QjM Qbc Qac Qai Qaq QJ QbK Qab Qaj QcPV QcOY QcPN QaS QlI Qey Qmi QY QaR QN Qau QG QdU Qar Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiLg input ctxt s0 k lower(a u h y:S)f ev rec result bs tx msg fence first owns(q:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached Yz a(Yh f)h ->Yj h=Yj a ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Y7 a bs tx msg fence first owns ->w2n bs<=w2n q ->YaJ(w2n q+8)(globals a) -> (forall pre rr,evaluate(Ydu(Yh f),h)=(rr,pre) ->YaX rr ->launch_cell h ev rec q 0 pre) ->evaluate(Yh f,h)=(result,y) ->Yah result ->memory y q=memory a q.
Proof.
intros D start U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R Floor Alloc Writer Run Good.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(path_mapped _ _ _ _ Ma Hit)as Mh.
assert(MG:Yx h=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:YZ h).
{ unfold YZ,YaH in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
assert(Loc:YS2 ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);destruct Alloc as(hp&_&Bound&Hi).
change(w2n Yy)with scratchStart in Hi;lia. }
enough(Keep:Yl y q 0=Yl h q 0).
{ unfold Yl in Keep;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep;exact Keep. }
refine(YiG0 q 0 start h y f ev rec result Kind(proj1 M) (reached_trans _ _ _ _ _ _ Site Hit)Mh Fr Gap Loc Writer(YeG a h ev rec MG Ex) (Yem a h ev MG Pb)Ah Run Good _).
intros en mid flag Inner Live Quiet Eval Flow.
pose proof(reached_trans _ _ _ _ _ _ Hit Inner)as At.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YiFh q 0 en mid h ev rec flag Me Fr Loc Gap Live Eval Flow).
intros ->.
destruct(proj2(generic_publication_records input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Eval))Eval))as(child&cr&cm&_&_&_&_&_&_&_&Words&_).
unfold Yl;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a(proj1 Ma)Site(ex_intro _ f(ex_intro _ h(conj Kind(conj Hit Inner))))bs tx msg fence first owns R q Floor Alloc).
Qed.
Lemma YiLh input ctxt s0 k lower(a u:S)op ev rec tail bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->let body:=Yh(Yax op)in(forall h,reached Yz a body h ->Yj h=Yj a ->forall site name args,Ydz Yh4 name=true ->name<>strlit "extend_memory" ->YJ site name args ->YcR(Ydu body)h(rjbL h ev rec)site name args) -> (forall h,reached Yz a body h ->Yj h=Yj a ->forall pre rr,evaluate(Ydu body,h)=(rr,pre) ->YaX rr ->Ymb a pre bs tx msg fence first(fun b len=>exists p z,List.In(p,z)((ev,rec)::tail) /\YeY a p b len)) ->forall h y r,reached Yz a body h ->Yj h=Yj a ->evaluate(body,h)=(r,y) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,YeY a p b len ->forall q,YD b len q ->memory y q=memory a q.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Pb Arena(owns&R&Chain)body Bank Heap h y r Hit Eq Run Flow p z InP b len Seg q InQ.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
destruct(Chain p z InP b len Seg)as(Own&Floor).
pose proof R as(hp&_&_&_&Hp&_&Lim&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo&Hi).
assert(Through:YaJ(w2n q+8)(globals a))by(exists hp;split;[exact Hp|lia]).
refine(YiLg input ctxt s0 k lower a u h y _ ev rec r bs tx msg fence first owns q D U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R ltac:(lia)Through _ Run _).
- intros pre rr Pre FlowP.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx a)as MG.
split.
+refine(Yfxh start h pre h _ ev rec rr Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)Fr Gap(Bank h Hit Eq)_ Pre FlowP).
refine(conj(conj(YeG a h ev rec MG Ex)(fun _ _=>eq_refl)) (conj(Yem a h ev MG Pb)_)).
unfold YZ,YaH in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena.
+unfold Yl;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj2(Heap h Hit Eq pre rr Pre FlowP owns R)b len q Own(ex_intro _ p(ex_intro _ z(conj InP Seg)))Floor InQ).
- destruct Flow as[(v& ->)|(err& ->)];[exact Logic.I|reflexivity].
Qed.
End QcRr.
Module QcRs.
Import QaV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QDc QoG QcLq QaF Qap Qbl Qah QZp QJg Qql Qsl QQ Qac Qai QcLr Qaq QJ QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiLi input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->Yi44(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi47 input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4z input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yip(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi52 input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi41 en z ex C Body).
Qed.
End QcRs.
Module QcRt.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QOS QaB QZ QT QU QCk Qco Qap QaV Qj7 Qs4 Qsl QQ Qbc Qac Qbr Qaq QJ Qab Qbv Qbj QN Qat Qc9 Qjf Qae Qak QcU Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YiLj {F}(s t o:state 64 F)ev rec r hp addr ret:YH ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->YaT s hp r ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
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
pose proof(YeXG en fin hp r addr(n2w 1)rv(Yh6 s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiLk {F} root(start o:state 64 F)ev rec site args:mapped start ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args -> (forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))) ->forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YqP o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiLj(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcRt.
Module QcRu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb2 QT Qqq Qli Q0n QIF Qb1 QaF Qap Qcf QzY QaV QQX Qpf Qql Qsl QQ QbF QjM Qai Qaq QJ Qab Qaj QcRs QcRt QlI QY QaJ QN QG QAu QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiLl input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->YJ site f args ->forall x p ls rt r z,reached(Ydu(Yh f0))e site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(Ydu(Yh f0))e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi7C a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(YgAE input ctxt s0 k lower a u e x0 ev rec YgI _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(YiLk _ e x0 ev rec site args M Fe Gap Here Seeds x0 p0 ls0 rt0 r0 z0 At0(conj(proj1 I0)(proj1(proj2 I0)))Enter0 Run0 Fl0). }
destruct Layout as(Floor&Order&Ix&Handles).
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(YiLi input ctxt s0 k lower a u e x0 ev rec YgI _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi79 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcRu.
Module QcRv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm QbYx QT Qli Qap Qcf QbD QaV Qfp Qbo QQ QjM Qac Qaq QJ Qab Qaj Q4P QlI QN QG QdU Qar QcRI QGR Qc2G Qc2J QbcG QHf QL7 QbnH Qa7 Qb1.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiLm(start s h pre:S)f0 ev rec r bs tx msg fence first sel: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped start ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yad s ev ->YZ s ->let Layout:=fun y=>Ymb s y bs tx msg fence first sel in(forall site name args,Ydz Yh4 name=true ->name<>strlit "extend_memory" ->YJ site name args ->forall x p ls rt out z,reached(Ydu(Yh f0))h site x ->YSg s ev rec(ev+n2w 112)%w x ->Layout x ->QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yah out ->YSg s ev rec(ev+n2w 112)%w z/\Layout z) ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:Yx h=Yx s)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:YZ h).
{ unfold YZ,YaH in*;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,Qlu.Yfz s y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa7.YdI in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(YiS s x z _ _ _ _ _ sel Lx(YhOv x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YgRH s ev ev ev ev ev ev rec a Fr Gap Cls Hand Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:YSg s ev rec a z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(Yg4 YgI _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(YiKf start x z s site' ev rec args p ls rt out a(proj1 M)Root H Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(YiS s x z _ _ _ _ _ sel Lx(YhP0 sel start x z ev rec site' args p ls rt out bs tx msg fence first(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
- exact(Writers site name args W Ne Here x p ls rt out z At(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell)) (Ypf s h _ _ _ _ _ sel Eq)) (conj(Yem s h ev MG Buf)Ah)).
Qed.
End QcRv.
Module QcRw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD Qas QT QU QbIP Qan Qah Qf8 Qul QQ QbF Qba Qac Qai QJ Qec QgY Qab QY QaJ QN QG Qaz Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc2K Qc2L QGR QbYs QRs QRI Qc2M.
Theorem YiLn sel input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ymb ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run.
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
End QcRw.
Module Q07.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QXi Qas QT QU QDc Qan Qap Qah Qf8 QQX Qs4 QYc QZp Qql QDV QQ QbF Qba Qac Qai QJ Qec QgY QY QaJ QN QG QcRw QGR Qc2J Qc2G QHf Qx1 Qul Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Theorem YiLo sel input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YjG)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(YjG,ex)=(Some(panSem.Return v),ef) ->Ymb ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
refine(proj2(Y6b ex ef v(fun y=>rjbL o ev rec y/\Ymb ex y bs tx msg fence first sel)Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx&Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
refine(YiS ex x y _ _ _ _ _ sel Fx(YhOv x y _ _ _ _ _ sel(refund_memory x y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx);split;[exact(Yi42 x y o ev rec Fe Gap Step Bx)|].
exact(YiS ex x y _ _ _ _ _ sel Fx(YhOz sel x y bs tx msg fence first Step)). }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YjG ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi3y input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(YqP o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yek ex en _ _ eq_refl Idx)Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ refine(YiS ex en z _ _ _ _ _ sel(Ypf ex en _ _ _ _ _ sel eq_refl)_).
exact(YiLn sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yj5 ex en _ _ eq_refl Cache) (Yek ex en _ _ eq_refl Idx)Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body). }
exact(conj W(conj Buf(YgAD input ctxt s0 k lower en z ec _ D U P Re Yi3z Yi40 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End Q07.
Module QcRx.
Import QaV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QDc QoG QaF Qap Qbl Qah QZp QJg Qql Qsl QQ Qac Qai QcLr Qaq QJ QY QN QG Qak QKi QGR QcRw Q07 Qab.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiLp sel input ctxt s0 k lower(a u e o:S)ev rec mark body site f args bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site f args -> (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ymb x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(QY.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(target&Floor&Order& (RM&Cache&Idx) &Addr&Key).
refine(YiS x en z _ _ _ _ _ sel(Ypf x en _ _ _ _ _ _ eq_refl)_).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiLn sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor RM Cache Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(Yip(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiLo sel input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P Lz Floor Fe Gap Ien RM Cache Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi41 en z ex C Body).
Qed.
End QcRx.
Module QcRy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdT Qas Qqq QU Q0X Q6n QDc Qbg QIF Qap Qbs QQ Qac Q34 Q8t QJ Qab Qaj Qbv Qae9 QN Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Key.
Context(ev rec root bs pl rows n bo arr tx log:word 64) (builder:builder_region) (msg fence first:word 64).
Local Abbreviation LiveAt:=(fun t:S=>Ygs t ev rec root bs pl rows n bo arr tx log builder msg fence first).
Hypotheses(Fr:YH ev)(Root:YH root)(Geo:root=ev \/w2n ev+280<=w2n root).
Lemma YiLq(g x:S)val:LiveAt g ->mapped g ->YdFX g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val -> (forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->reached YW0 g delegated_warm x ->exists key,Ya x(strlit "code_address")key/\YyJ x(load_table(memory x)ev 168)key.
Proof.
intros Live M Priced Dl Project At.
destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YW0 in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>cbn[eval]in Eq;rewrite Dl in Eq;destruct Priced as[(other& ->)|(key&fee&R&Rel)]; [injection Eq as<-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as<-]end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_&Run).
destruct(YdFZ g x ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Rel Run)as(_&K&Loc).
exists key;split;[|exact K];unfold Ya;rewrite Loc;exact Word.
Qed.
Lemma YiLr suffix(mid x:S)val:LiveAt mid ->Ygb2 suffix=true ->suffix<>delegated_warm ->mapped mid ->YdFX mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->reached(after_price suffix)mid delegated_warm x ->exists key,Ya x(strlit "code_address")key/\YyJ x(load_table(memory x)ev 168)key.
Proof.
intros Live Checked Ne M Placed Dl At.
destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya3 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(YiLq g x val(Ype mid g ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)M(YZb mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaS.
- match goal with Run:evaluate(YW0,g)=(None,u)|-_=>pose proof(YI _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Ygb3 _ _ _ _ Checked Mu R eq_refl)as(Bad&_).
exact(False_rect _(Ne(eq_sym Bad))).
Qed.
End Key.
Lemma YiLs suffix main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:Ygb2 suffix=true ->suffix<>delegated_warm ->mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in YsM main start P ->reached main start(price_and_warm name suffix)s ->P s ->reached(price_and_warm name suffix)s delegated_warm x ->exists key,Ya x(strlit "code_address")key/\YyJ x(load_table(memory x)ev 168)key.
Proof.
intros Checked Ne M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;pose proof Enter as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;set(en:=set_locals ls(dec_clock s))in*.
- destruct(Ygb3 _ _ _ _(proj1(Ygb4 244(or_introl eq_refl))) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(YjG,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x0 y E;apply(Ype x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>pose proof(YdFY en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;pose proof(YdFR en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Post;refine(YiLr ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo suffix mid x rv(Same z mid eq_refl Post)Checked Ne(YI _ _ _ _ Call Ms)(YZb z mid ev rv eq_refl Placed)_ Tail)end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcRy.
Module QcRz.
Import QIP QbdT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc2N QGR QbdR QSf QbZG QbSV Qb2 QT Qqq QcM8 Q0X QIF QcM9 Qb1 QaF Qap QaV Qsl QQ QjM QGG QbSU Qac QbG1 Qaq QJ Qab QcRy QlI QaJ QN QCO Qak QAu QIk QbST Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Theorem YiLt sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->forall site x args p ls rt,reached(Ydu(Yh f0))e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Ymb x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5p op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YGQ(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YhS op)site)eqn:Mk.
- apply YgAJ in Mk;subst site;destruct Here as(_& <-).
apply(YgS1 x ev ls Fe(proj1 Px));exact(YdFF x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgS0 op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(price_setup_route op Op)z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz price_site Yfa5 price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(YiLs(YdFf op)_ z mid x(YhS op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(Ygb4 op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(YdFF x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr&Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in*.
exact(YiS x en t _ _ _ _ _ sel(Ypf x en _ _ _ _ _ sel eq_refl) (YhP4 sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx(Ype x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2F(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End QcRz.
Module QcS0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QGR Qb2 QZ QT Qli Q0n Qb1 QaF Qaa Qap QzY Qft QbD Qah QcMS Qbo Qpf Qql QQ QbF Qac Qai QJ Qab Qaj QcRu QcRv QcRx QcRz QlI QY QaJ QN QG QAu QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiLu sel input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall pre r,evaluate(Ydu(Yh(Yax op)),h)=(r,pre) ->YaX r ->Ymb a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Ygd op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7T input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiLm start a h pre _ ev rec r bs tx msg fence first sel Kind M Root Eq Fr Gap Ex Pb Arena _ Run Flow).
intros site f args W Ne Here x p ls rt out z At((Sx&Bank&Cell) &Bx&Ax)Lx Enter Eval Good.
assert(Above:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiLl input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ Above)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
refine(YiS a x z _ _ _ _ _ sel Lx _).
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiLt sel a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter out z Eval Good). }
destruct Lay as(Floor&Order&Ind&Handles).
pose proof(YJb f W Ne Nw)as Ty.
refine(YiLp sel input ctxt s0 k lower a u h x ev rec YgI _ site f args bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Fr Gap Here Ty _ x p ls rt out z At Ix Enter Eval Good).
intros y py ly rty AtY EntY.
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
rewrite<-Lf in AtY,Root,Cbk.
refine(YQD input ctxt s0 k lower op h y ev rec bs pl rows n bo arr tx log builder msg fence first site f args py ly rty D U P Lop Mh Fr Floor Order J Cbk Root AtY _ Ty Here EntY).
rewrite<-Lf in Hit.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Hit AtY Here)as(q' &Reach&_).
destruct(evaluate(q',y))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ Reach Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcS0.
Module QcS1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qb2 QZ QT Qb1 QaF Qaa Qap Qft QbD Qah QcMS Qbo Qpf Qql QQ Qac Qai QJ Qab Q4P QcRu QcRI QlI QY QaJ QN QG QAu Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiLv input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall pre r,evaluate(Ydu(Yh(Yax op)),h)=(r,pre) ->YaX r ->YOc a pre ev.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Ygd op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7T input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiKg start a h pre _ ev r Kind M Root Eq Pb Arena _ Run Flow).
intros rec' q _ _(_&_&Above&_)_ C site f args W Ne Here x p ls rt out z At((Sx&Bank&Cell) &Bx&Ax)Enter Eval Good.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 C))))as R'.
rewrite R in R';injection R' as<-.
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiLl input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &Keep).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep q Above)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
Qed.
End QcS1.
Module QcS2.
Import QcS0 QgA QhV QgY QcRr QcS1 Qey Q4P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qq7 BBCopy QeJ QcE QdM QaF Qcm FrameIterationWork Qa3 QbS Qam QbD QTa Qbp QaP QaH Qbu QkJ Qai Qay Qb4 QJ QcRD QcRE QN QG Qao QdU QkK Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Definition YiLw(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Live x ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(b:word 8),let a:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) -> ~YbS(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Ye6 a b ->List.In(w2n b)Yf2 ->(w2n b=244 \/w2n b=250) ->YZ a ->forall ev rec tail root stack l,xinv ev rec tail l a ->nested_frames root stack((ev,rec)::tail) ->Yad x ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YiKS(w2n b)Yz a a ev rec tail.
Lemma YiLx input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->Ym3 bs pl rows n bo arr tx log builder msg fence first(dec_clock x) /\YkS(dec_clock x)) ->YiLw start head lower bs tx msg fence first Live.
Proof.
intros D start U P RootAt x y j Past On Run Next Cut Lx Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l X Nest Buf Chain.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yem x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx)as(AW&Core).
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiKW tail input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 _).
intros Room Writers.
refine(YiKZ input ctxt s0 k lower a u(w2n op)ev rec root stack tail l D U P Site Body Low Lop Nest X Arena Room _).
split.
- exact(YiLv input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
- exact(YiLh input ctxt s0 k lower a u(w2n op)ev rec tail bs tx msg fence first D U P Site Body Low Lop Fr Gap Ex Pb Arena Chain Writers(YiLu _ input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2)).
Qed.
End QcS2.
Module QcS3.
Import QnU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QdN BBCopy QeJ QcE Qaw Qb1 QaF Qcm FrameIterationWork Qa3 Q4O QbS Qam QbJ QbD Qah Qj7 Qpd Qbp QaP QQ QaH Qbu QkJ Qai Qay Qb4 Qaf Qaq QJ Qor QpJ QdL QY QN QG Qao Qp3 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Definition YiLy(start head:state 64 HostMemory.HostMemory)lower:=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(b:word 8),let a:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w b)) ->evaluate(Yz,a)=(None,u) -> ~YbS(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Ye6 a b ->List.In(w2n b)Yf2 ->List.In(w2n b)Ypd ->YZ a ->forall ev rec tail root stack,YaC x ev rec tail ->YaE x ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad x ev ->Yb4 start y/\(qbb a ev rec u \/YYz start a a u ev rec tail lower).
Lemma YiLz input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->YiCM start lower ->YgA4 start lower/\payment_rejected start lower ->YiLy start head lower.
Proof.
intros D start U P At Launch(Disp&Reject)x y j Past On Run Next Cut Bank W pc u b a Pc Site Fetch Body NC End No Writer I Arena ev rec tail root stack Chain L Nest Buf.
pose proof(YBk(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[INo _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Yg59(w2n fp)(globals(Ybp(YaZ(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached Yz(Ybp(YaZ(dec_clock x))pc)p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg58 start s p lower M(Yaa _ _ _ D)U P Al(QY.reached_trans _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg5G _ u(w2n fp)lower None(YN _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
split;[exact(Disp head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)|].
destruct(classic(YiFe a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena I Not ev rec(YeG x a ev rec eq_refl L)Buf Fr Gap). }
destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\YeD(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
rewrite<-Q in I;cbn in I;do 6(destruct I as[I|I];[discriminate I|]);exact I. }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(YeG x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published&Kind)];[now left|now right].
Qed.
End QcS3.
Module QcS4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qoa Qlu QbZ9 QbWz QbSI Qgp Qhh QdM Qmj Qaa Qap QbJ QaG Qj7 Qpd Qbu QwM Qhb QBh Qab QcKu Q5b Qm4 Qk4 QIa QN Qa2 Qih Qs7.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiM0(start s t:S)lower ev rec tail root stack(Q:word 64->N->Prop):YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yu7 s ->YPU s Q -> (qbb s ev rec t \/YYz start s s t ev rec tail lower) -> (forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x) -> (~YF t ev ->~YJ3 t) ->Yu7 t/\YPU t Q.
Proof.
intros C N(Act&Full&_)Old Seg Route Cells Fresh.
assert(Obs:Yeu s t ev rec)by(destruct Route as[((St&H) &_)|(H&_)];exact H).
destruct(YaK _ _ _ N)as(((Low&Roof&Room) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YqU s t ev rec _ _(proj2(proj2 C)) (proj1(Yra _ _ _ _ _ N))Obs)as Sp.
assert(High:Yp3 s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fr:YH ev)by exact(conj Low(conj Roof Room)).
assert(Back:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF t p b len ->YcF s p b len).
{ intros p r[Pair|I].
- injection Pair as<- <-;exact(YgRk s t ev rec Fr Act Cells).
- destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fp).
exact(Y54 s t ev p r High Fp Above(Full p r I)). }
assert(Prior:packet_order t((ev,rec)::tail)).
{ refine(Yi28 s t _(Old ev rec tail C)_ Back).
intros p r[Pair|I].
- injection Pair as<- <-.
exact(Yi2B s(set_globals(globals s)t)ev rec(proj1 C)(proj1 C)Fr Act Cells).
- destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fp).
exact(Yi29 s t ev p r High Fp Above(Full p r I)). }
assert(P:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF t p b len ->Q b len).
{ intros p r I b len Item;exact(Seg ev rec tail C p r I b len(Back p r I b len Item)). }
enough(Both:forall e top rest,YaC t e top rest ->packet_order t((e,top)::rest) /\ forall p r,List.In(p,r)((e,top)::rest) ->forall b len,YcF t p b len ->Q b len).
{ split;intros e top rest K;[exact(proj1(Both e top rest K))|exact(proj2(Both e top rest K))]. }
intros e top rest(E&R&Chain).
destruct Route as[((((Et&Ct&_) &_) &_) &_) | (_&_&_&child&fresh&kind&msg&Et&Ct&_&_&Below&NZ&Link&_)].
- unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YmQ t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
exact(conj Prior P).
- assert(Diff:~YF t ev).
{ unfold YF in*;intro A;rewrite Et in A;injection A as<-;lia. }
assert(Empty:forall b len,~YcF t child b len).
{ intros b len A;apply(Fresh Diff);exists child;split;[exact Et|left;exists b,len;exact A]. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YmQ t child fresh _(spill_child t child fresh ev rec kind msg _ NZ Link Sp)_ Chain)as Eq.
injection Eq as<-.
split.
+split;[|split;[exact Prior|intros b len A;exfalso;exact(Empty b len A)]].
intros l d A B K;apply(Fresh Diff);exists child;split;[exact Et|right;exists l,d;auto].
+intros p r[Pair|I];[injection Pair as<- <-;intros b len A;exfalso;exact(Empty b len A)|exact(P p r I)].
Qed.
Lemma YiM1(start x a u y:S)lower root stack ev rec tail l bs tx msg fence first:Yj a=Yj x ->Yj y=Yj u ->YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x ->Yfz a u bs tx msg fence first -> (qbb a ev rec u \/YYz start a a u ev rec tail lower) -> (forall p,YeP a ev p ->scratchStart<=w2n p ->memory u p=memory a p) -> (~YF u ev ->~YJ3 u) ->YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y.
Proof.
intros Begin End Chain Nest(_&Pack&_)Floor Own Order Move Route Cells Fresh.
assert(C:YaC a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yhj x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Carry:forall Q:word 64->N->Prop,YPU a Q ->Yu7 u/\YPU u Q).
{ intros Q Old;exact(YiM0 start a u lower ev rec tail root stack Q C Nest Pack(YEJ x a Begin Order)Old Route Cells Fresh). }
destruct(Carry(Yi2C msg)(YzZ x a msg Begin Floor))as(O&F).
split;[exact(YzZ u y msg End F)|].
split;[|exact(YEJ u y End O)].
exact(YDa u y bs tx msg fence first End(Yi2L a u bs tx msg fence first(YDa x a bs tx msg fence first Begin Own)Move(fun Q Old=>proj2(Carry Q Old)))).
Qed.
End QcS4.
Module QcS5.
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
Import QaD Qbm Qdq QeR Qbi Qbh QaJ Qnc QaR Qae QbE Qa0 Qad.
Open Scope N_scope.
Import alignment.
  Definition YiM2(owns:word 64->N->Prop) (hp stop b:word 64) (len:N):=owns b len \/(w2n hp<=w2n b/\24<=len/\w2n b+len<=w2n stop).
Theorem YiM3 {F}(s t:state 64 F)bs tx msg fence first hp stop owns:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall old fresh warm,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first(YiM2 owns hp stop).
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split.
-- assert(Post:Ydn t stop owns((old++fresh)++warm)).
{ apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto. }
split;[|exact(proj2 Post)].
intros r I;destruct(proj1 Post r I)as(Ready&Apart).
split;[exact Ready|].
intros b len c k[Before|(Low&_)]Seg.
++exact(Apart b len c k Before Seg).
++right;pose proof(YSc s hp r c k(proj1(proj1 Gr r I))Seg);lia.
-- split;[exact Unique|intros b len[O|Fresh]].
++specialize(Bounds b len O);lia.
++lia.
Qed.
End QcS5.
Module QcS6.
Import QaR Qm4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy QbTD QbTG Qp2 Qbdk QbZ QI8 QZ Qgp QdM Qco QaF QbJ QbD QQ Qbu Qac Qhb QCW QJ Qab Qaj QcS5 QcKu Q5b Qk4 QIa Qey Qmi QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiM4(a u:S)ev rec tail l hp stop root stack(Q:word 64->N->Prop):YaC a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yeu a u ev rec ->Yn u stop ->Ygc5 a u ev rec tail l hp ->Yl a l 16<>panSem.Word(n2w 1) ->YPU a Q ->YPU u(YiM2 Q hp stop).
Proof.
intros C N(_& (_&Tl&_) &_&L)Obs Ptr((St&_&_&Slot) &Back&top&Top&Origin)Big Old.
unfold Yn in Ptr,Top;rewrite Ptr in Top;injection Top as<-.
refine(Yi2D a u ev rec tail root stack _ C N Tl _(proj1 St)Obs _).
- intros e t rest Chain p r I b len Item;left;exact(Old e t rest Chain p r I b len Item).
- intros b len[Del|(l0&c&S0&D&Cap&Small&Low& ->)].
+left;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(or_introl(Back b len Del))).
+rewrite Slot in S0;injection S0 as<-.
destruct(Origin b c D Cap Small)as[(D0&C0)|(Floor&Span&_& [Size|Tiny])];[|right;lia|contradiction].
left;apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists l,c;auto 8.
Qed.
Lemma YiM5(en u:S)root stack ev rec tail l hp bs tx msg fence first owns:YaC en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Yu7 en ->YPU en owns ->Y7 en bs tx msg fence first owns ->Yn en hp ->Yeu en u ev rec ->Ygc5 en u ev rec tail l hp ->Yu7 u.
Proof.
intros C N(_& (_&Tl&_) &_&L)Order Prefix(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Ptr Obs((St&_&_&Slot) &Back&top&Top&Origin).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Yi2A en u ev rec tail root stack C N Tl Order(proj1 St)Obs _ _).
- intros Big q d A D Cap;rewrite Slot in A;injection A as<-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Origin d 1 D Cap Small)as[(D0&C0)|(_&_&Size&_)];[exact(Big l d L D0 C0)|lia].
- intros b len[Del|(q&c&S0&D&Cap&Small&Low& ->)].
+exact(or_introl(or_introl(Back b len Del))).
+rewrite Slot in S0;injection S0 as<-.
destruct(Origin b c D Cap Small)as[(D0&C0)|(Floor&_)].
*left;right;exists l,c;auto 8.
*right;intros p r I a n W.
pose proof(Bounds a n(Prefix ev rec tail C p r(or_intror I)a n W))as B;lia.
Qed.
Theorem YiM6(start en u:S)root stack ev rec tail l op bs tx msg fence first:mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yar=Some(ValWord(n2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->YaC en ev rec tail ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yad en ev ->YZ en ->YeD en ->Ykl en bs tx msg fence first ev ->YXn en ev tail ->Yl en l 16<>panSem.Word(n2w 1) ->YtB en msg ->Ytn en bs tx msg fence first ->Yu7 en ->evaluate(Yz,en)=(None,u) ->xinv ev rec tail l u/\Yeu en u ev rec/\YtB u msg/\Ytn u bs tx msg fence first/\Yu7 u.
Proof.
intros M Site Range Fetch Men N X Chain C Buf Arena Ready Res Tail Big Floor(owns&Rt&Prefix)Order Call.
pose proof Rt as(hp&_&_&_&Ptr&_&Hi&_&_&_&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_&Pen&_&L).
destruct(Ywc en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
assert(Origin:Ygc5 en u ev rec tail l hp).
{ refine(Ygc7 start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _ M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yn x hp)by(change(Yn(Yj x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yl x ev 88=panSem.Word l)by(change(Yl(Yj x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YXn x ev tail)by(change(YXn(Yj x)ev tail);rewrite Eq;exact Tail).
exact(YgDb x ev rec tail l bs tx msg fence first hp more Px Lx(Yta en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
pose proof(YgDb en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(YgDR start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Top&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
destruct(YgDJ start en u root stack ev rec tail l op _ _ M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as((_&Obs) &_).
refine(conj(proj1 Origin)(conj Obs _));split.
- pose proof(YiM4 en u ev rec tail l hp stop root stack(Yi2C msg)Chain N X Obs Top Origin Big Floor)as More.
intros e t rest K p r I b len Item.
destruct(More e t rest K p r I b len Item)as[Prev|Fresh];[exact Prev|lia].
- split;[|exact(YiM5 en u root stack ev rec tail l hp bs tx msg fence first owns Chain N X Order Prefix Rt Ptr Obs Origin)].
exists(YiM2 owns hp stop);split.
+apply(YiM3 en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
+exact(YiM4 en u ev rec tail l hp stop root stack owns Chain N X Obs Top Origin Big Prefix).
Qed.
Theorem YiM7(start x a u y:S)root stack ev rec tail l bs tx msg fence first(op:word 8):mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)Yoi ->eval a Yar=Some(ValWord(w2w op)) ->Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x ->YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x ->xinv ev rec tail l a ->Yad x ev ->YZ x ->YeD a ->evaluate(Yz,a)=(None,u) ->Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y.
Proof.
intros M Site Hit Fetch Begin End Time Chain Nest Full Floor Own Order Xa Buf Arena Ready Call.
assert(C:YaC a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yhj x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Ygt start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya0 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeY(Yj x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yj a)ev);rewrite Begin;exact Buf).
assert(Aa:YZ a)by(change(YZ(Yj a));rewrite Begin;exact Arena).
pose proof(YEJ x a Begin Order)as Oa.
destruct(Yi27 a ev rec tail l Oa C Xa)as(Tail&Big).
destruct(YiM6 start a u root stack ev rec tail l(w2n op)bs tx msg fence first M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xa C R Ba Aa Ready(Yta x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))Tail Big(YzZ x a msg Begin Floor)(YDa x a bs tx msg fence first Begin Own)Oa Call)as(Xu&Obs&NewFloor&NewOwner&Ou).
split.
- refine(Yi3g start x y ev rec tail l Full Chain Time _(YfR u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yj y)p=memory(Yj x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(YzZ u y msg End NewFloor)(conj(YDa u y bs tx msg fence first End NewOwner)(YEJ u y End Ou))).
Qed.
End QcS6.
Module QcS7.
Import Qm4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu QbZ9 Qgp QdM QbJ Qbu QwM Qhb QCW Qab Qaj QcKu Q5b Qk4 QIa QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiM8(start x a u y:S)root stack ev rec tail l bs tx msg fence first:Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x ->YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x ->xinv ev rec tail l a ->xinv ev rec tail l u ->Yeu a u ev rec ->Yfz a u bs tx msg fence first -> (forall p,YeP a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Xu Obs Move Keep.
assert(C:YaC a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yhj x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Carry:forall Q:word 64->N->Prop,YPU a Q ->YPU u Q).
{ intros Q Old.
destruct(YaK _ _ _ Nest)as((Fe&_) &_).
pose proof Xa as(_& (Act&Tl&_) &_).
refine(Yi2D a u ev rec tail root stack Q C Nest Tl Old(proj1(proj1 Xu))Obs _).
intros b len Item;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(YgRk a u ev rec Fe Act Keep b len Item)). }
split.
- refine(Yi3g start x y ev rec tail l Full Chain Time _(YfR u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yj y)p=memory(Yj x)p);rewrite End,<-Begin;exact(Obs p L).
- split.
+exact(YzZ u y msg End(Carry(Yi2C msg) (YzZ x a msg Begin Floor))).
+split.
*exact(YDa u y bs tx msg fence first End(Yi2L a u bs tx msg fence first(YDa x a bs tx msg fence first Begin Own)Move Carry)).
*refine(YEJ u y End _).
destruct(YaK _ _ _ Nest)as((Fe&_) &_).
pose proof Xa as(_& (Act&Tl&_) &_).
exact(Yi2A a u ev rec tail root stack C Nest Tl(YEJ x a Begin Order) (proj1(proj1 Xu))Obs(Yi2B a u ev rec(proj1 C)(proj1(proj1(proj1 Xu)))Fe Act Keep) (fun b len Item=>or_introl(YgRk a u ev rec Fe Act Keep b len Item))).
Qed.
End QcS7.
Module Qn6.
Import QiV Qan QgA Qaz Qas QcRB Qdv Qcp QcRp QcRq QcRr Qey Q6B QbZ Q4P QcS2 QcRD Qhb Q6F QcRC Qac QcS3 QcS4 QbWz Qm4 QcS6 QQ Qar QkJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy Qlu QfY QeJ Qf3 QI8 QcE Qgp QdM QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QbD Qbp QaP QaH Qbu QwM QCW Qay Qb4 QJ Qab QgQ Q5b QcS7 Qk4 QIa Q6B QN QG Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiM9 {F}(head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop):=forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower+1<=clock x ->Live x ->live_history Live head x ->forall a u(op:word 8),Yj a=Yj x ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->List.In(w2n op)Yf2 ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yfz a u bs tx msg fence first/\ ((w2n op=60 \/List.In(w2n op)Yoi) ->YeD a).
  Import ListNotations.
Definition YiMA(v:N):=List.In v[49;59;60;63;71;84;85;93].
  Definition YiMB {F}(start head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop) (Covered:N->Prop):=forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a u(op:word 8),Yj a=Yj x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yfz a u bs tx msg fence first -> ((w2n op=60 \/List.In(w2n op)Yoi) ->YeD a) ->forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaC x ev rec tail ->Yw9 start x bs tx msg fence first ->xinv ev rec tail l a ->Yad x ev ->Covered(w2n op) ->xinv ev rec tail l u/\Yeu a u ev rec/\ (forall p,YeP a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Definition YiMC {F}(start head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop)pl rows n bo arr log buf:=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->live_history Live head x ->Live y ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yu7 x ->Yw9 start x bs tx msg fence first -> (forall ev rec tail,YaC x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Ykl x bs tx msg fence first p) ->YbS(dec_clock x)y j ->YiKM x y bs pl rows n bo arr tx log buf msg fence first.
Definition YiMD {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->live_history Live head x ->Live y ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yv2 start x ->YtB x msg ->Ytn x bs tx msg fence first ->Yw9 start x bs tx msg fence first -> (forall ev rec tail,YaC x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->Ykl x bs tx msg fence first p) ->Aux x -> (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~(((Ylf op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u ->reached driver head Yz a ->lower<=clock u -> ~YbS(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Ye6 a op ->List.In(w2n op)Yf2 ->Yfz a u bs tx msg fence first -> ((w2n op=60 \/List.In(w2n op)Yoi) ->YeD a) ->forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaC x ev rec tail ->xinv ev rec tail l a ->Yad x ev ->Yu7 x ->(w2n op=85 ->xinv ev rec tail l u/\Yeu a u ev rec/\ (forall p,YeP a ev p ->scratchStart<=w2n p ->memory u p=memory a p)) /\ (w2n op=255 ->Yv2 start y/\YtB y msg/\Ytn y bs tx msg fence first/\Yu7 y)).
Lemma YiME v:List.In v Yf2 ->~YiMA v -> ~List.In v Yoi ->v<>255 ->List.In v Ypd.
Proof.
intros I Fixed Logs Last.
do 8(destruct I as[Eq|I];[subst v;exfalso;apply Fixed;unfold YiMA;cbn;auto 10|]).
do 5(destruct I as[Eq|I];[subst v;exfalso;apply Logs;cbn;auto 7|]).
do 6(destruct I as[Eq|I];[subst v;cbn;auto 8|]).
destruct I as[Eq|[]];exact(False_rect _(Last(eq_sym Eq))).
Qed.
Theorem YiMF(start head:S)lower bs tx msg fence first(Live Aux:S->Prop)Covered pl rows n bo arr log buf floor: (forall x,Aux x ->Yo4 bs tx msg fence first x) ->YiKI start head lower bs tx msg fence first ->YiLy start head lower ->YiLw start head lower bs tx msg fence first Live ->YiLf start head lower bs tx msg fence first Live Aux ->YiLd start head lower bs tx msg fence first Live Aux ->YiMB start head lower bs tx msg fence first(fun x=>(Live x/\live_history Live head x) /\Aux x)Covered ->YiM9 head lower bs tx msg fence first Live ->YiMC start head lower bs tx msg fence first Live pl rows n bo arr log buf ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x) -> (forall x,Live x ->Yav x) -> (forall x,Qbp.driver_prefix head x ->mapped x) -> (forall x,Qbp.driver_prefix head x ->YbC x log) ->mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs -> (forall x,Qbp.driver_prefix head x ->lower<=clock x ->YZ x) -> (forall v,YiMA v ->Covered v \/v=85) ->YiMD start head lower bs tx msg fence first Live Aux ->Yi3k start head lower bs tx msg fence first Live Aux.
Proof.
intros Keys Pop Launch Quiet Paid Create Solved Pass Cases Geo Addr Warm Links MapHead Jx M BaseStart SpongeStart Arena Class Store x y j Past On Run Next Lx H Ly Time W Evidence Bank Full Floor Own Order.
destruct(Ygt start x bs tx msg fence first Full Floor Own)as(Res&Logs).
pose proof(Cases x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Order Res Logs)as Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
split;[intro Done;exact(Pop x y j Past On Run Next Time Bank Done Full Floor Own Order(YiKN start x y j bs pl rows n bo arr tx log buf msg fence first floor M BaseStart SpongeStart(Jx x Past) (MapHead x Past)Bank Full Own Floor(Warm x Past On ltac:(lia)Lx)Addr(Links x Lx)Geo Run Next Done(Keys x Evidence) (Clean Done)))|].
intros pc u op a Pc Site Fetch Other Call End Here Bound NC EndFull No I.
destruct(Qb7.Yfo x On)as(_&_&_&Positive).
destruct(Pass x Past On ltac:(lia)Lx H a u op eq_refl Here Fetch No I Call Bound)as(Move&Copy).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Buf&_).
pose proof(proj1 Exec)as(E&Cur&_).
assert(C:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l&X) &_).
assert(Xa:xinv ev rec tail l a)by exact(YfR x a root stack ev rec tail l Nest eq_refl eq_refl X).
pose proof(Store x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Res Logs Evidence pc u op Pc Site Fetch Other Call End Here Bound NC EndFull No I Move Copy root stack ev rec tail l Nest C Xa Buf Order)as(Write&Destruct).
destruct(classic(YiMA(w2n op)))as[Byte|OtherByte].
2:{ destruct(N.eq_dec(w2n op)255)as[Hit|Other255];[exact(Destruct Hit)|].
destruct(classic(List.In(w2n op)Yoi))as[IsLog|Skip].
2:{ pose proof(YiME _ I OtherByte Skip Other255)as Byte.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ca:YaC a ev rec tail)by exact(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill))).
assert(Handlers:YiKS(w2n op)Yz a a ev rec tail).
{
assert(Chain:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns&Rt&Ch).
exists owns;exact(conj(Ya0 x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct((N.eqb(w2n op)244||N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind(Arena x Past ltac:(lia))ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241||N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[Ypd List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr(Arena x Past ltac:(lia))ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value(Arena x Past ltac:(lia))ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YiKU(w2n op)Yz a a u ev rec tail l bs tx msg fence first Ca Xa(YDa x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites&Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte(Arena x Past ltac:(lia))ev rec tail root stack C Exec Nest Buf)as(By&Route).
pose proof(YiKR start a u ev rec tail lower(YI _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
pose proof(YiM1 start x a u y lower root stack ev rec tail l bs tx msg fence first eq_refl End C Nest Xa Floor Own Order Move Route Cells Fresh)as Post.
split;[|exact Post].
rewrite EndFull in By,Post|-*.
exact(YiKQ start x u lower root stack ev rec tail pc bs tx msg fence first(path_mapped _ _ _ _ M Site) (Arena x Past ltac:(lia))Call C Nest Res Move Route By(proj2(proj2 Post))Cells Fresh Sites). }
exact(YiM7 start x a u y root stack ev rec tail l bs tx msg fence first op M Site IsLog Fetch eq_refl End ltac:(lia)C Nest Full Floor Own Order Xa Buf(Arena x Past ltac:(lia)) (Copy(or_intror IsLog))Call). }
assert(Ready:xinv ev rec tail l u/\Yeu a u ev rec/\ (forall p,YeP a ev p ->scratchStart<=w2n p ->memory u p=memory a p)).
{ destruct(Class _ Byte)as[Hit|Hit85].
2:{
exact(Write Hit85). }
exact(Solved x Past On ltac:(lia) (conj(conj Lx H)Evidence)a u op eq_refl Site Fetch Call Bound Move Copy root stack ev rec tail l Nest C Res Xa Buf Hit). }
destruct Ready as(Xu&Obs&Keep).
exact(YiM8 start x a u y root stack ev rec tail l bs tx msg fence first eq_refl End ltac:(lia)C Nest Full Floor Own Order Xa Xu Obs Move Keep).
Qed.
End Qn6.
Module QcS8.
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
Import list.
Import Qbf QbVo QbIn Qh0 QBV Qgu QZ QT Q2L QeY QwW Qaa Qap QaK Qcf QFc QbOQ QgJ QaV Qfp QsI QV1 Qbo QpI QbOP Qj7 Qs4 QcKR QAB QQ QbF Qf2 Qac Q3r QdF Qaq QJ Qaj Qfz QN SiteTracker Qkh Qaz Qbz QcKQ Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Definition YiMG(ev p:word 64):=forall i,List.In i[64;72;96;192] ->p<>(ev+n2w i)%w.
Definition store_scratch {F}(s:state 64 F)ev rec l(x:state 64 F):=qbb s ev rec x/\placeP x ev rec l/\ forall p,Yna ev rec p ->w2n rec<=w2n p ->YiMG ev p ->cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p).
Lemma YiMH {F}(s x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->qbb s ev rec z -> (forall p,w2n rec<=w2n p ->YiMG ev p ->memory z p=memory x p) ->store_scratch s ev rec l z.
Proof.
intros Fr Gap(_& (_&Bank&Handle) &Cells)Q Keep.
pose proof(proj1(proj1 Q))as St.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Symbol:forall i,List.In i[8;88;232] ->Yl z ev i=Yl x ev i).
{ intros i K;unfold Yl;apply Keep.
- rewrite Off by(cbn in K;intuition lia);cbn in K;intuition lia.
- intros j J Eq;apply(f_equal(@w2n 64))in Eq.
rewrite !Off in Eq by(cbn in K,J;intuition lia);cbn in K,J;intuition lia. }
split;[exact Q|];split.
- split;[exact St|];split.
+intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Bank base cap B C).
+rewrite Symbol by(cbn;auto);exact Handle.
- intros p Cl Hi Clear Init.
destruct(Cells p Cl Hi Clear Init)as(_&Away&Eq).
split;[exact St|split].
+intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Away base cap B C).
+exact(eq_trans(Keep p Hi Clear)Eq).
Qed.
Lemma YiMI {F}(s x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x -> (forall k,List.In k QFc.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall p,w2n rec<=w2n p ->memory z p=memory x p) ->store_scratch s ev rec l z.
Proof.
intros Fr Gap X Keys Words.
exact(YiMH s x z ev rec l Fr Gap X(YDV s x z ev rec Fr Gap Keys Words(proj1(proj1 X))(proj2(proj1 X))) (fun p H _=>Words p H)).
Qed.
Lemma YiMJ {F}(s t o:state 64 F)ev rec stmt r writers l:Yjk refund96(YC3 writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev -> (forall site f args,writers f=true ->YJ site f args ->Yhc stmt s(store_scratch o ev rec l)site f args) ->store_scratch o ev rec l s ->evaluate(stmt,s)=(r,t) ->YaX r ->store_scratch o ev rec l t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=store_scratch o ev rec l).
assert(Data:forall x y,Yx y=Yx x ->Q x ->Q y).
{ intros x y Eq(B&Pl&Cells).
split;[exact(YqP o x y ev rec Eq B)|split;[exact(placeP_data x y ev rec l Eq Pl)|]].
intros p Cl Hi Clear Init;exact(cellP_data x y ev rec p _ Eq(Cells p Cl Hi Clear Init)). }
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _;exact(Data x y E)).
assert(Calls:forall site f args,YFY(YC3 writers)f=true ->YJ site f args ->Yhc stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytz;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YC3 in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Ytz;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YX5 stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
destruct Ptr as(Pl&Cells).
split;[exact(Y8o stmt s ev rec l M Fr Gap site f args Se Here x b ls rt r0 z At Pl En Body Fl)|].
intros p Cl Hi Clear Init.
exact(YD9 stmt s ev rec p _ M Fr Gap Cl site f args Se Here x b ls rt r0 z At(Cells p Cl Hi Clear Init)En Body Fl).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytz;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
refine(YiMH o x z ev rec l Fr Gap(conj Ix Ptr) (Yfy9 stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YHt(set_locals ls(dec_clock x))z ev _ YbOb r0(proj1 Mx)Ev(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply Ytz;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
refine(YiMH o x z ev rec l Fr Gap(conj Ix Ptr) (Yfxw stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.YfYI Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YHt(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }
refine(Yeu5 stmt s Q Data(fun p=>refund96 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(YdJ _(Yb3 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
refine(YiMH o x z ev rec l Fr Gap Ix(proj1(Yi0G x z o ev rec _ _ r0(ev+n2w 112)%w(or_introl eq_refl)Sp Fr Gap(proj1 Ix)Body Fl))_).
intros addr _ Clear.
pose proof(proj1(proj1(proj1(proj1(proj1 Ix)))))as Ev.
lazymatch type of Body with evaluate(panLang.Store ?a ?e,x)=_=>pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction)end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sp Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Body))).
apply Clear;cbn in In|-*;tauto.
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiMK {F}(s h t:state 64 F)ev rec kb bs lower r l:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yi0L s h ev rec lower ->store_scratch s ev rec l h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->store_scratch s ev rec l t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(YiMJ h t s ev rec _ r Yi0D l store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold Yi0D in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
destruct(Yxe guestFn_op_sstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(YiMI s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcS x ev rec(proj1(proj1 W)))as Floor.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
pose proof(All _ _(Y8 _ _ _ _ At))as K.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
refine(YiMI s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f YgJw)by(unfold YgJw;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G&Words).
exact(YiMI s x z ev rec l Fr Gap(conj W Ptr)G Words).
Qed.
End QcS8.
Module QcS9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import Qlu QbYz Qc8L QVS QT QhH QBS Qgp QeY QdM QaF Qaa Qap QfB QbD Qah Qzs Qyf QaV Qfp Qs4 QcKR QdJ QQ QbF Qbu QwM Qac Qai QJ Qab Qaj QcKY QcKm QcQC QcKW QcKX QcS8 QQz Qey Qmi QY QN Qau QG Qaz Qbz QoX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YiML input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yxx lower s ev rec ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfz s t bs tx msg fence first ->Yi0f start lower s ev rec msg -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeY s p base len ->forall watch,YD base len watch ->Yi0l s lower ev rec msg watch) ->xinv ev rec tail l t/\Yeu s t ev rec/\ (forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Memory Nest Buf C Move Tables Extra.
pose proof X as(St& (Act&_) &Place).
pose proof(Yi0X input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
assert(Handler:forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->store_scratch s ev rec l y).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Ykt input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
refine(YiMK s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(Yho s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yx _)E)Cell). }
destruct(Yi0K s t ev rec Fetch Ms Fr Gap St Buf(fun h At E _ _ y r Body Flow=>proj1(Handler h y r At E Body Flow))Run)as((_&Obs) &_).
pose proof(Yi1i s t ev rec l 85 _ _ sstore_route sstore_fn Fetch Ms Fr Gap(fun h y r At E Body Flow=>proj1(proj2(Handler h y r At E Body Flow)))Run)as Post.
assert(Keep:forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YGF s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
assert(Safe:YiMG ev addr).
{ intros i I Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite Off in Eq by(cbn in I;intuition lia).
destruct(YAd s ev rec hp addr(YfC s ev rec Act)Fr Hp A)as[Low|[Mid|[->| ->]]];rewrite ?Off in Eq by lia;cbn in I;intuition lia. }
refine(YhzS Yz s s t ev rec 85 _ _ _ sstore_route sstore_fn(reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros h y r At E Body Flow;exact(proj2(proj2(Handler h y r At E Body Flow))addr Clear Above Safe Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,YeY s p base len ->forall addr,YD base len addr ->memory t addr=memory s addr).
{ intros p r Member base len Seg addr Cell.
refine(YiHz input ctxt s0 k s t ev rec tail lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site Fetch Run Time St Buf Fr Gap L C Memory p r Member base len Seg addr Cell _).
refine(Yi0i input ctxt s0 k lower s ev rec msg addr D Site U P _(Yi0m start s lower ev rec msg addr Tables(Extra p r Member base len Seg addr Cell))).
rewrite Run;exact Time. }
pose proof(YhYS s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcS9.
Module QcSA.
Import QFa QkM QcKN Qat.
Import QT SiteTracker.
Import QcKZ QcQD QcQF Qm4 Qp2 Qq7 QhV QkK Qhb QgA Qpf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qdl QbZ QaF Qa3 QbJ QaG QbD Qah Qbp QaP QQ QaH Qbu Qac Qai QJ Qab QcKh QiV QgQ Qo1 QdL QcL2 Qn6 QcS9 QcKY QjV QcL4 Qpn Qim Qi4 QcQ9 QcLK Qey Qmi QaR QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiMM input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Yqx start lower -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yj a=Yj x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yjv head msg owns) ->YiI1 start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder ->let Aux:=fun x=>Yo4 bs tx msg fence first x/\Yp2 head bs msg x in YiMD start head lower bs tx msg fence first Live Aux.
Proof.
intros D start U P At Sites RootAt Heap Edges Aux x y j Past On Run Next Lx H Ly Cut W Bank Full Floor Own Res Logs(Keys&Targets)pc u b a Pc Site Fetch Other Body End Here Bound NC EndFull No Writer Move Copy root stack ev rec tail l Nest Chain X Buf Order.
pose proof(history_next Live head x y H Past On Run Lx(fun _=>Ly))as Hy.
assert(Test:YiHs a b).
{ split;[split;[exact No|unfold Yi1P;tauto]|exact Writer]. }
pose proof(Edges x y j Past On Run Next(conj Lx H)(conj Ly Hy)Cut W Bank Keys Targets pc u b(conj NC(conj Pc EndFull))Here Fetch Test Body ev rec tail Chain)as StoreCalls.
pose proof(YBk(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[I _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Entry.
assert(TimeX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia).
destruct(RootAt x Past On TimeX Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(YuM head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YuQ head bs msg x ev rec tail Targets Chain Missing). }
pose proof ActWarm as(e&r&aa&ak&_&_&_&L).
pose proof L as((E&R&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(proj1(proj1 X))as(_&R0&_).
rewrite R0 in R;injection R as<-.
assert(Eq:Yj a=Yj x)by reflexivity.
assert(C:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(region&Rt&All).
exists region;split;[exact(Ya0 x a bs tx msg fence first Eq region Rt)|].
intros p rr I base len Item;apply(All p rr I base len).
change(YeY(Yj x)p base len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yj a)ev);rewrite Eq;exact Buf).
split.
2:{ intro Byte.
pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch Byte ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yar=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
pose proof(Yoz bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Entry)as(_&Links&W1&W2).
pose proof Tables as(hp&_&_&_&Ptr&_).
assert(Ca:YaC a ev rec tail).
{ destruct Chain as(Ev&Cur&Ch);exact(conj Ev(conj Cur(Yhj x a ev rec _ eq_refl Ch))). }
destruct(YiIC input ctxt s0 k a u ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp D U P Site Fa Body Bound CallLayout Links(Yfh bs tx msg fence first x a ev eq_refl Target)Jname Fields255 LeftJ RightJ Ca Nest X Ptr Ba C(Yta x a bs tx msg fence first ev Eq(Logs ev rec tail Chain ev rec(or_introl eq_refl))) (YEJ x a Eq Order))as(Headers&J).
refine(YiI8 start x a u y root stack ev rec tail l bs tx msg fence first hp Eq End _ Chain Nest Full Floor Own Order X Ptr Move Headers J).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia. }
intro WriteOp.
destruct(StoreCalls WriteOp)as(Source&Protect).
pose proof(Protect C)as Clear.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yar=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi2u input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(Yfh bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)FloorR LeftJ RightJ(Yi3L input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks(Yfh bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)Jname ltac:(rewrite Body;exact Bound)Source))as Duties.
refine(YiML input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak D Site Fa Body X Fr Gap(proj2 L)U P Bound Cells Nest Ba C Move(Yi2k input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;exact Bound) (path_mapped _ _ _ _ M Site) (Yi2t start lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties))_).
intros p r I base len Rel watch Cell.
refine(Yi0q a lower ev rec msg watch(Yi0o input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)D Site ActWarm(proj1 Source)C Clear p r I base len Rel watch Cell)_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard C p r I base len Rel)as Away.
destruct C as(owns0&RT&Above).
destruct(Above p r I base len Rel)as(Own0&High).
exists(Yi05 base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(Yen a bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(Yc2 x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items LeftJ RightJ eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(Yfh bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(Yi2q input ctxt s0 k a h ev bs pl rows n bo arr tx log builder msg fence first D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))as(_&kb&cm&target&_&_&Kb&_&_&PtrH&CellH&_).
exact(proj2(Yi3K input ctxt s0 k lower a ev bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks Ta U P ltac:(rewrite Body;exact Bound) (path_mapped _ _ _ _ M Site)Jname Source h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QcSA.
Module QcSB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA QD4 QbZ Qa3 QaG QbD Qbp QaP Qai QJ Qab Qd3 QcLN QcKo Qn6 QcKn Qey Qmi QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiMN input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yj a=Yj x ->Ym3 bs pl rows n bo arr tx log builder msg fence first a) ->Yi1o start head lower bs pl rows n bo arr tx log builder msg fence first Live ->YiMB start head lower bs tx msg fence first Live(fun v=>v=84).
Proof.
intros D start U P Tables LoadAt x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(e&r&aa&ak&Fr&_&Gap&L).
pose proof L as((E&R&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(proj1(proj1 X))as(_&R0&_).
rewrite R0 in R;injection R as<-.
unfold w2w in Fetch;change(w2n op=84)in Byte;rewrite Byte in Fetch.
assert(C:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya0 x a bs tx msg fence first Eq owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeY(Yj x)p b len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yj a)ev);rewrite Eq;exact Buf).
destruct(LoadAt x Prefix On TimeX LiveX a u Eq Site Fetch Run Time ev rec tail Chain C)as(Owner&Apart).
destruct(Yi3R input ctxt s0 k a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D Site(proj2 L)Owner)as(Head&Recipient).
refine(Yi1l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak D Site Fetch Run X Fr Gap(proj2 L)U P Time Head Nest Ba C Move _).
refine(Yi1n input ctxt s0 k lower a ev rec tail bs pl rows n bo arr tx log builder msg fence first aa ak D Site U P _(proj1 X)Fr(proj2 L)_ Recipient C Apart).
- rewrite Run;exact Time.
- intros kb K.
destruct(Yje input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site Owner K)as(_&ws&item&_&Work&_&_&_&Pre&Sep).
exists ws,item;exact(conj Work(conj Sep(YcV a(Yj a)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre))).
Qed.
End QcSB.
Module QcSC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QAx Qfa Qbf Qtq QbIn QbTa QbIq QbIp QO8 QbCY QT QmM QeY Qb1 FirstDirectRows QKZ QD2 QKm QaF Qaa Qap QFc QaE QaV Qx8 QsI QQ Qba Qzo Qbc Qfz QaJ QN SiteTracker Qaz Qvx Qbz Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma YiMO {F}(h x z:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->YdX h x ev rec -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->YdX h z ev rec.
Proof.
intros Fr Gap(Live&Obs)Keys Words.
pose proof(YcS x ev rec Live)as Lo.
split;[exact(YKu x z ev rec Fr Gap Keys(fun a A=>Words a(N.le_trans _ _ _ Lo A))Live)|].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(YcS x ev rec Live)as Floor.
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Theorem YiMP {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->YaE h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->YdX h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfIB(Yh guestFn_op_tstore)h(fun x=>YdX h x ev rec) (fun x y H _ _ W=>YsT h x y ev rec H W)YLJ _ M tstore_checked r t(conj Live(fun _ _=>eq_refl))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At Bank En Body Flow.
exact(Yli _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YsT h x z ev rec D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YiMO h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YiMO h x z ev rec Fr Gap W).
+exact(Yfh8 x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
Theorem YiMQ {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YdX s t ev rec.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 93)))).
pose proof(YgW s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(n2w 93))=(r,z) ->Yah r ->YdX s z ev rec).
{ intros z r Step Good.
refine(YAT(Ya2 s(n2w 93))z _ _ _(fun x=>YdX s x ev rec)r tstore_route(Yx4 _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq B;exact(YsT s x y ev rec Eq B).
- intros y o Body Flow.
exact(YiMP h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o Ms Ready(proj1(proj1 Live))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
exact(Y7D s t ev rec _ Fetch Ms Fr Gap Action Run).
Qed.
End QcSC.
Module QcSD.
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
Import Qlu QbYz Qc8L Qc8K QhH Qgp QeY Qb1 QdM QKZ QD2 QKm QaF Qap QbD Qah Qzs Qyf QaE Qfp QQ Qbu Qbc QwM Qac QJ QgY Qaj QQz QcSC Qey Qmi QaJ QN Qau QG Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
  Theorem YiMR input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfz s t bs tx msg fence first -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeY s p b len ->forall x,YD b len x ->memory t x=memory s x) ->xinv ev rec tail l t/\Yeu s t ev rec/\ (forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move Heap.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&Hp&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcS s ev rec St)as Low.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
destruct(YhYR s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap(conj(conj St Place)Buf)R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(Post&_).
destruct(YiMQ s t ev rec bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap St R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(_&Obs).
assert(Keep:forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YGF s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
refine(YZu _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycu s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:YaE h ev rec)by exact(YeG s h ev rec(f_equal(@Yx _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(YhzT h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- now left. }
pose proof(YhYS s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcSD.
Module QcSE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaD Qio Qbt Qbf QaB QbZ QbIo QbFi QeS QT Q9Y Qyx QbIN Qeu FirstDirectRows QME Qwr QwW QD2 Qap QnC QgJ QaE QaV QQ Qba Qf2 Qax Qzh QdF QJV Qk2 Qaq QJ Qab QcKJ QaJ QaR QN Qau QzW SiteTracker Qaz Qbz QaT Qae QaA QanS Qad.
Import QC5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Local Example journal_parameters:sget(Qk2.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qk2.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qk2.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:Yj y=Yj x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya0 x y bs tx msg fence first Eq owns R)Rest).
Qed.
Theorem owner_jcall_packet {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:YeVy u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeVt u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YgW u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QME.YeVv)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QME.YeVw)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YJ q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeW0 e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeU g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcD u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=forall u t g args ret,lreach YAC e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Lemma transient_packet_tail {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.
Theorem transient_packet_word {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yn in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n(YE bs)+52<=w2n a/\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YD in Cell;destruct High as[H|[H _]];destruct Order;lia. }
assert(Past:w2n(YE bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YAC Yh guestFn_set_transient_storage body]in Run.
destruct(Yxm YAC e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVz)as ->.
destruct(YjU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(YrV e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:Y7 x2 bs tx msg fence first wide).
{ refine(Yff7 e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply Qio.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yed _ _ _ _ _ _ _ _ Yey D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(Yd8(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaG(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(YeTd _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply YeLJ;[lia|].
change(w2n h+8*4<dimword 64);rewrite YGa in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:Y7 x5 bs tx msg fence first wide).
{ refine(YHm x2 x5 bs tx msg fence first h(Yac h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yn;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeW8 h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(packet_word_frame y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
End QcSE.
Module QcSF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD QbFw QT QCJ QD2 Qaa Qap QpM QQ Qkm Qaq QJ QcKJ QjJ QN SiteTracker Qae.
Import QC5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Theorem tstore_packet_entry {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(Yuu ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YDg ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YJ]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply YdW in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Yfy in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeW5 x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Yfy in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeW5 x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply YdW in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeW3 x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply Ymr in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply YdW in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeW7 x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply Ymr in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply YdW in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(Yjh _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
refine(YfZx h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YDg ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
End QcSF.
Module QcSG.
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
Import Qfa Qbf Qlu Qtq QbO7 QbIn QbIq QbIp QT QhH QdX Qgp QeY Qb1 QdM QKZ QD2 QKm QaF Qap QFc QbD Qah Qzs Qyf QaE QaV Qfp QsI QQ Qba Qbu Qzo Qbc QwM Qac QJ QgY Qaj QcKJ QcSD QP3 QQz QcSE QcSF Qfz Qey QaJ QN Qau SiteTracker QG Qkh Qaz Qbz Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem transient_packet_body {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->scratchStart<=w2n rec ->YaE h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->w2n kb+32<=w2n bs ->Yna ev rec addr ->cellP h ev rec addr(memory h addr) ->journal_word h bs tx log msg fence first addr ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n bs<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YD in Cell;destruct High as[H|[H _]];destruct Order;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At Current En Body Flow.
exact(YD9 _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YKu x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(Y1d z ev rec _ _ LowWord Stack(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YKu x z ev rec Fr Gap(Yfh8 x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(Y1d z ev rec _ _ LowWord Stack(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem transient_packet_observe input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YaE s ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcS s ev rec St)as Low.
assert(Cells:Yna ev rec addr/\Yfq ev rec addr/\cellP s ev rec addr(memory s addr)).
{ apply YYo;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns&base&len& (top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold YD in Cell;lia. }
destruct Cells as(Clear&Hand&Live).
refine(YZu _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycu s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:YaE h ev rec)by exact(YeG s h ev rec(f_equal(@Yx _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yx _)E)Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
Theorem YiMS input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfz s t bs tx msg fence first ->xinv ev rec tail l t/\Yeu s t ev rec/\ (forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move.
refine(YiMR input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l D Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move _).
intros p r I b len Dseg addr Cell.
destruct C as(owns&Rt&All).
destruct(All p r I b len Dseg)as(O&Floor).
refine(transient_packet_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first addr D Site Fetch Run(proj1 X)Fr Gap R Before After J Cap _).
exists owns,b,len;exact(conj Rt(conj O(conj(or_introl Floor)Cell))).
Qed.
End QcSG.
Module QcSH.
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
Import QM7 QbYz QbTV QT QdX Qgp QeY QdM QaF QbD QaV Qfp QtB QQ QbF Qbu QwM QJ Qab QQz QY QN QJ8 Qkh Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YiMT {F} main(start a u:state 64 F)lower root stack ev rec tail l op bs tx msg fence first hp:List.In op YDf ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yn a hp ->w2n hp<=scratchStart -> (forall h y r,reached main start(Yh(YuP op))h ->reached Yz a(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->lower<=clock y -> (rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) /\ forall p,YeP a ev p ->scratchStart<=w2n p ->Yna ev rec p ->Yfq ev rec p ->YO2 ev p ->w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->xinv ev rec tail l u/\Yeu a u ev rec/\ (forall p,YeP a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Proof.
intros Byte Site Fetch M Nest X Hp Hi Body Run Low.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS a ev rec(proj1 X))as Floor.
assert(Post:forall h y r,reached Yz a(Yh(YuP op))h ->Yj h=Yj a ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r -> (rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) /\ forall p,YeP a ev p ->scratchStart<=w2n p ->Yna ev rec p ->Yfq ev rec p ->YO2 ev p ->w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)).
{ intros h y r Path Eq Eval Good.
exact(Body h y r(reached_trans _ _ _ _ _ _ Site Path)Path Eq Eval Good(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Path Run Eval))). }
destruct(YgER Yz a a u root stack ev rec tail l op bs tx msg fence first Byte(reached_root _ _)Fetch M Nest(fun h y r Path Eq Eval Good=>proj1(Post h y r Path Eq Eval Good))Run)as((Xu&_&Obs) &_).
split;[exact Xu|split;[exact Obs|]].
intros p Own High.
destruct(YGF a root stack ev rec tail l hp Nest X Hp Hi p Own High)as(C&H&U&L&Cell).
exact(YZu Yz a a u ev rec op p Byte(reached_root _ _)Fetch M Fr Gap Floor H(fun h y r Path Eq Eval Good=>proj2(Post h y r Path Eq Eval Good)p Own High C H U L Cell)Run).
Qed.
End QcSH.
Module QcSI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QiD QbZD QbTN Qgp QeY QV9 QdM Qan QaF QbD Qah Qfp Q27 QQA QcNn QdJ QQ Qba Qbu Qbc QeU QwM Qac Qai QJ Qab Qaj QcSH Qey QN QJ8 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Theorem YiMU input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l t/\Yeu s t ev rec/\ (forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Kind At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcS s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In op YDf)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YiMT _ start s t lower root stack ev rec tail l op bs tx msg fence first hp Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
split.
- split.
+destruct Kind as[->|[->| ->]].
*exact(Yfer input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfeq input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YffM input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
+assert(BufH:Yad h ev)by(change(Yad(Yj h)ev);rewrite Eq;exact Buf).
assert(Light:Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
destruct Kind as[->|[->| ->]].
*exact(proj2(proj1(YiBn input ctxt s0 k _ YBD h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)Visit Light U V Run Good Ty))).
*exact(proj2(proj1(YiBn input ctxt s0 k _ QiD.hash_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)Visit Light U V Run Good Ty))).
*destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj2(proj1(YiBq input ctxt s0 k _ YAy size_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape Ct Cc Ka Kc Order Visit Light Floor U V Run Good Ty))).
- intros addr _ _ Cls Hand Unt Rx Live.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yx _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
+destruct YzL as(Cc&Ka&Kc).
exact(YgRu false input ctxt s0 k _ Yka YBD h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+destruct YzL as(Cc&Ka&Kc).
exact(YgRu false input ctxt s0 k _ Yka QiD.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(YgRu true input ctxt s0 k _ YAy size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
Qed.
End QcSI.
Module QcSJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbZD QXo QCm Q7W QbWp QrV Qs6 Qgu QZ QT Ql5 QbIY Qaa QbD QaV Qfp Qbo QtB QQ Qbu Qfx Qac Qaq QJ QbK Qaj QN Qkc QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Clear:Ye0 ev rec addr.
Definition copy_end_inv(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).
Lemma buffer_end(x z:state 64 F)args p ls rt r:panSem.code x=Yi ->copy_end_inv x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->copy_end_inv z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yffr x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YjP x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yl;apply High;unfold Yn8 in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YOS x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High).
Qed.
Lemma copy_end(x z:state 64 F)r:mapped x ->copy_end_inv x -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_inv).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yem s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At)) (conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YuY y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ytd copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y56 copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1 Clear)K R Lf).
Qed.
End Window.
End QcSJ.
Module QcSK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QbZD QXo Qbay QbIX QbTO QbTT QbTU QCm Q7W QbZC Qas QZ QT QU Qkq QoG Qi9 QV9 Qan Qaa QbD Qah QaV Qfp QtB Qj7 QYc QQ QbF Qba Qbu Qac Qai Qaq QJ Qaj QcSJ Qbj QY QN QG QdU Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiMV input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start fb h ->YeD h ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ye0 ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Clear Lo Cell Run Good Low.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgV7 input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(proj2(proj2 Done))). }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgMc start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgRs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3x input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YA5 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
pose proof(YOS en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn) (proj1(proj1 Jz))HighZ)as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9I h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(YgEQ h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(copy_end h root stack ev rec tail l bs tx msg fence first addr N Clear u fin r(path_mapped _ _ _ _ Mh Next) (conj(Ykm z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))Span Tail Good)as(Last&_&Field).
exact(conj(Ykm fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last) (cellP_data fin t ev rec addr _(f_equal(@Yx _) (eq_trans F Ft))Field)).
Qed.
End QcSK.
Module QcSL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy QiD QbTT QbTU QbYz QVS Qgp QeY QdM Qan QaF Qaa QfB QaG QbD Qah Qfp QtB QQA QcNw QcNx QdJ QQ Qba Qbu Qbc QeU QwM Qac Qai QJ Qab Qaj QcSK QcNq QcSH Qey QN QJ8 QG QdU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Theorem YiMW input ctxt s0 k s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YeD s ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yad s ev ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l t/\Yeu s t ev rec/\ (forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Ready At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcS s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In 60 YDf)by(cbn;auto 8).
refine(YiMT _ start s t lower root stack ev rec tail l 60 bs tx msg fence first hp Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(BufH:Yad h ev)by(change(Yad(Yj h)ev);rewrite Eq;exact Buf).
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i K;apply Yq;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
change(dimword 64)with 18446744073709551616;lia. }
pose proof(proj1(proj1(proj2 X0)))as Full.
assert(Keep:forall p,YeP s ev p ->scratchStart<=w2n p ->rj_inv h ev rec tail l bs tx msg fence first y/\cellP y ev rec p(memory s p)).
{ intros p Own High.
destruct(YGF s root stack ev rec tail l hp N X0 Hp Lim p Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:p<>(ev+n2w 32)%w/\p<>(ev+n2w 40)%w).
{ destruct(YAd s ev rec hp p(YfC s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Lim;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
refine(YiMV input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p D Visit Rh Order BufH Bh Floor U V(conj Cls(conj Unt(conj Rx Skip)))Lo _ Run Good Ty).
rewrite(f_equal(@memory _ _)Eq:memory h=memory s);exact(cellP_data s h ev rec p _(f_equal(@Yx _)Eq)Cell). }
split;[split|intros p Own High _ _ _ _ _;exact(proj2(Keep p Own High))].
- refine(proj1(Keep(ev+n2w 88)%w _ _)).
+destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left].
+rewrite Off by lia;lia.
- assert(Light:Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
assert(Watch:YiC2 ev msg ev 112)by(left;auto).
destruct(YiCD input ctxt s0 k h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ev 112 Watch D Visit Order Light Floor U V Run Good Ty)as[Done|(Warm&Code&x&last&Path&Mx&Jx&Ptr&Tail&Frame)].
+exact(proj2(proj1 Done)).
+pose proof(path_mapped _ _ _ _ M Visit)as Mh.
destruct(YiCF x last h ev rec r msg ev 112 Watch Mx Fr Gap Jx Ptr(Y9I s ev rec Ms Fr Gap St Buf Ready h Eq(YgEQ h ev(proj1 Mh)Warm Code)x Path)Tail Good)as(Q&Slot).
exact(Yem last y ev(f_equal(@Yx _)Frame)(proj2 Q)).
Qed.
End QcSL.
Module QcSM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbZ Qa3 QbD QaH Qbu QJ Qab Qn6 QcSG Qmi QN QcSI Qai QhV QgA Qzs Qbp QaP Qan QaG.
Import QcSL BBCopy Qey.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YiMX(v:N):=(v=49 \/v=63 \/v=59) \/v=60.
Lemma YiMY input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yj a=Yj x ->w2n YG<=w2n bs/\Ym3 bs pl rows n bo arr tx log builder msg fence first a/\YkS a) ->YiMB start head lower bs tx msg fence first Live YiMX.
Proof.
intros D start U P Tables x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(Floor& (e&r&aa&ak&_&_&_&L) &Core).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya0 x a bs tx msg fence first Eq owns R)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeY(Yj x)p b len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yj a)ev);rewrite Eq;exact Buf).
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct Byte as[Acc|Code].
- exact(YiMU input ctxt s0 k a u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
- rewrite Code in Fetch.
exact(YiMW input ctxt s0 k a u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D(Copy(or_introl Code))Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
Qed.
End QcSM.
Module Qzq.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qc7 QgG Qb9 Qas QT QcS QU QcHR QcHE Qb4X QcHT Qav Qb3 Qan Qap QcHS QaW QaG Qah Qbd QQ Qc1 Qkj QbB QSq QyJ Qac Qai Qek QSx Qct Qaf QJ Q7q Q9K QcG QkY QY QN QG QbLB QdZ Qad.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Parameters.
  Definition Yg0 {F}(start:state 64 F)root en:=exists out,reached QG.entry_call start Yaq out/\reached Yaq out root en.
Lemma Y4J input ctxt s0 k root after p en pl:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg0 start root after ->reached root after p en ->Ybe start pl ->exists nib,FLOOKUP(globals en)YaF=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(out&R&Sub)To Bound.
pose proof(reached_trans _ _ _ _ _ _ Sub To)as Later.
destruct(YGE input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(YiY input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Theorem YiMZ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start getter en ->reached QG.entry_call start getter en -> (forall x,reached getter en after_block_read x ->YeK(w2n a)(globals x)) ->scratchStart<=w2n a ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
assert(Updates:Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter).
{ split.
- exact(Yepw getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut). }
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yepg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(Yfp0 input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhp4 en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(Y4J input ctxt s0 k getter en after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ydyt input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;lia.
+destruct ProofBatch0118.QcHT.pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaR _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
Theorem YiMa input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start getter en ->reached QG.entry_call start getter en ->YH ev ->w2n rec+104<=w2n ev ->Ya9 en ev rec ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ya9 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Ce.
pose proof St as(Ev&Cur&Empty&Stack).
pose proof Stack as(b&h&c&fp&top&_&_&_&_&_&_&_&Top&Fp&Lo&Ord&Hi).
assert(Ord0:YeK(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>Yhp9 en mid _ key Ce I Run).
split;[unfold YF in*;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w&E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(YfA2 en mid ev Stack).
+intros a Field;pose proof(proj2(YeuK ev rec a Fr Gap Field))as Above.
assert(Order:YeK(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YiMZ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>Yhp5 en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(Yhp6 en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->Yg0 start root after.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R(reached_trans _ _ _ _ _ _ Sub Path)).
Qed.
End Qzq.
Module QcSN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb49 Qc7 Qb5 QT Qag Qaw Qan Qah QQ Qc1 Qai Qaf QJ QAq Qcw QaR QN QG Qb48 Qcp QhW Qh9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem YiMb body input ctxt s0 k en last lower bs tx msg fence first nib rv(owns:word 64->N->Prop): (body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->owns(n2w 88)(w2n bs+80-88) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Y7 en bs tx msg fence first owns ->evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yav en ->Yav last.
Proof.
intros Kind Prefix D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Inv as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YFt en last x rv C);[|exact Run].
apply(YFE input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yie body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)g=FLOOKUP(globals en)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yr6 body=true)by(destruct Kind as[->| ->];assumption).
exact(Yao _ _ G(body,en)C K _ _ Run).
}
refine(YN7 en last bs tx msg fence first hp next owns hp 0 lo Inv Hp H(proj1 Span)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte L(or_intror Prefix) (fun a X Y _=>Old a X Y)).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
End QcSN.
Module Q0o.
Import Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QT QU Qb4X Qb3 Qan Qah QaV QQ Qac Qai Qek Qaq QJ QAq QcSN Q9K QcG QkY QY QaR QN QG Qby QdZ Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcHE QcHF.
Section ReadLinks.
Variable deploy:prog 64.
Definition YiMc {F}(en:state 64 F)lower bs tx msg fence first owns:=forall site args x body ls rt r z,reached deploy en site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->Y7 call bs tx msg fence first owns ->Yav call ->Yav z.
Theorem YiMd(Choice:YYH deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->w2n a+8<=w2n packet) ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy ->YiMc en lower bs tx msg fence first owns ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->Yav mid/\YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Before Updates Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcHF.pre_getter_checked])Yav mid val _ _ _ Me Run Time Updates Init Links).
- intros s t h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf2F s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
exact(Sets site args x body ls rt r z Site Args Enter Body Flow Cut(proj1 Reg)Q).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiMb child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
Qed.
Theorem YiMe(Choice:YYH deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->YiMc en lower bs tx msg fence first owns ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(YiMd Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val(fun _=>False)D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included(fun _ E=>False_rect _ E)_ Sets Init Links)).
- split.
+exact(Yepw deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)Choice Me Included(fun _ E=>False_rect _ E)Key).
+intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End ReadLinks.
End Q0o.
Module Q08.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF Q0o Qb9P QN QaT Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Theorem YiMf {F} deploy(Source:YYH deploy)(en:state 64 F)lower bs tx msg fence first(owns:word 64->N->Prop)arg:mapped en ->owns bs 80 ->owns tx 72 ->Ya en(strlit "addr")arg ->Ycg 20 owns arg ->YiMc deploy en lower bs tx msg fence first owns.
Proof.
intros M B T0 Addr Operand site args x body ls rt r z At Here Enter call Ev Flow Cut Reg Links.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(Ybz deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Yepu deploy en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y7l deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yf2X call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
- rewrite Bs in G;injection G as<-;pose proof(Y7l deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yf2X call z bs tx msg fence first owns true YaL dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
Qed.
End Q08.
Module Q4z.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas QZ QT QU QU2 Qdv QQp QcHP QcHE QcHO Qaw Qb3 Qan Qaa Qah QaE QQ QcHB QKM Qac Qai QbRY QcHr Qek QJ QaU Qab Qaj Q7P QcHN QDM QcHH QcG QPC QcHC QkY QkM Qb4Y QcHF QY QaR Qau Qgn QG Qaz QdZ QaM Qd7 QcZ.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Definition YiMg {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(seen:word 64->Prop):=let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in(forall a,seen a ->w2n a+8<=w2n packet) /\ (forall(s t:state 64 F),mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yl en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->YhoW t bs tx msg fence first owns/\reg t/\forall a,seen a ->memory t a=memory s a) /\ YhoX en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen/\ Yhof en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YiMh msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,let child:=Yh guestFn_process_create_message in let owns:=Yai base packet stop in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in Ya en(strlit "msg")msg ->YEr en bs tx log msg fence first owns ->wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->registered en ->forall target sender(YM8:word 64->N->Prop),let protected:=fun b len=>owns b len \/YM8 b len in Yl en msg 32=Word target ->Yl en msg 16=Word sender ->Y7 en bs tx msg fence first protected ->Ycg 20 protected target ->Ycg 20 protected sender ->let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in YiMg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen/\ (forall st,caller_path(Ypy(strlit "process_message"))YfG st creation_body en ->lower<=clock st ->commit_rows st tx fence).
End Creation.
Theorem YiMi input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) -> (forall a,watch a ->exists b len,base b len/\YD b len a) ->YbW bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->w2n(YE bs)+52<=w2n arr+128 -> (forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->Yhq2 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->YiMh start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid val packet stop child owns registered Named(Seed&Names&Env&Zero&Loc&SenderSeed)Origin Root Run Time Room Fit Before Init target sender YM8 protected TargetCell SenderCell TargetTables TargetQuery SenderQuery seen. unfold child in Root,Origin,Run.
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init target YM8 TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yho0 en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&H&BoArr&ArrTx&_);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YD b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YD;lia]. }
assert(BroadKey:Yho3 en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yen en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:YhoY en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(Yl8(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Yfr7 u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yx s=Yx en ->memaddrs s=memaddrs en ->be s=be en -> (forall key,Yl en msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->YhoW t bs tx msg fence first protected/\reg t/\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(Yhp2 en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b&len&O&C);exact(Keep b len a O C)]. }
assert(RouteRows:forall st,caller_path(Ypy(strlit "process_message"))YfG st creation_body en ->lower<=clock st ->commit_rows st tx fence).
{ exact((fun s Path Cut=>Yhp0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence) (path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen ltac:(intros x y E Q;change(commit_rows(Yj y)tx fence);now rewrite E)ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K&Ry&_);exact(conj K Ry))Nonce(conj TargetTables(proj2 Init)))). }
assert(Hashed:Yhok en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhoz en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Yhoi input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root Visit)Ev Cut Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+intros b len B;apply Cover,Protect;exact B.
+intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&_&_&TxEnd&_);lia].
- destruct Published as((Opened&Replay) &Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(Yhq0 input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names RouteRows Replay Opened). }
assert(Calls:Yhof en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhol en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start M(Yaa _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
split;[|exact RouteRows].
exact(conj BeforeSeen(conj Mark(conj(Yhp1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls))). Qed.
End Q4z.
Module QcSO.
Import QTx.
Import Base Classical.
Import words.
Import panSem.
Import Qby QZ Qaa.
Import alignment.
Open Scope N_scope.
Import QU2 Qek.
Definition YiMj(msg te a:word 64):=YT5 msg te a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w \/a=(msg+n2w 16)%w.
Definition YiMk {F}(s:state 64 F)msg te owns:=Yho1 s msg te/\Yl s msg 24=Word(n2w 0) /\ (exists key,Yl s msg 32=Word key/\Ycg 20 owns key) /\ Yy2 s msg/\(exists sender,Yl s msg 16=Word sender/\Ycg 20 owns sender/\aligned 3 sender/\owns sender 24).
Lemma YiMl {F}(s t:state 64 F)msg te owns:YiMk s msg te owns -> (forall a,YiMj msg te a ->memory t a=memory s a) ->YiMk t msg te owns.
Proof.
intros(E&Zero& (k&Addr&Q) &Loc&src&FromCell&Src)Keep.
split;[apply(Yho2 s t msg te E);intros a W;apply Keep;now left|].
split;[unfold Yl;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Zero|].
split.
- exists k;split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Addr|exact Q].
- split;[exact(YKr s t msg(Keep _(or_intror(or_intror(or_introl eq_refl))))Loc)|].
exists src;split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_intror eq_refl))));exact FromCell|exact Src].
Qed.
Lemma YiMm {F}(s:state 64 F)msg te owns a:YiMk s msg te owns ->YiMj msg te a ->w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros Seed[Env|Rest];[exact(Yho0 s msg te a(proj1(proj1 Seed))Env)|].
destruct(proj1(proj1 Seed))as(Cap&Gap&_).
change(w2n msg+176<=2952790016)in Cap.
destruct Rest as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiMn {F}(s t:state 64 F)msg te owns h:YiMk s msg te owns ->w2n msg+176<=w2n h ->table_heap_frame s t h h ->YiMk t msg te owns.
Proof.
intros Seed Room Frame;apply(YiMl s t msg te owns Seed).
intros a W;apply(table_older_words _ _ _ _ Frame).
pose proof(YiMm s msg te owns a Seed W);lia.
Qed.
End QcSO.
Module QcSP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL QbRb QZ QT QU QcK Qap QbP QaV QaM QQ QcHB QcZ QaH Qd7 Qac QbRY QcH8 Qaq QJ QaU Qab Qaj QFo QcG QkS QbRa QY Qae Qby Qcp QxM Qad QcHC Q4z QcSO Qup.
Open Scope N_scope.
Local Example finish_body:Ypj(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation linked s:=(reg s/\Yav s).
Definition YiMo:= (forall(s t:state 64 F),mapped s ->Yx s=Yx entry ->memaddrs s=memaddrs entry ->be s=be entry -> (forall key,Yl entry msg 32=Word key ->Ya s(strlit "target")key) ->evaluate(Yvl(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->linked s ->YhoW t bs tx msg fence first owns/\linked t).
Definition YiMp:= (forall s t,reached creation_body entry(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])s ->YhoW s bs tx msg fence first owns ->linked s ->evaluate(Yvl(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->lower<=clock t ->linked t).
Definition YiMq:= (forall q args s child ls rt r z,reached creation_body entry q s ->YJ q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args child ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yah r ->lower<=clock z ->linked call ->Yav z/\Yk4 call z).
Definition YiMr:= (forall s ls rt child z,caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->reached creation_body entry YfG s ->QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ycq ls rt ->let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->evaluate(Ycq,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->linked call ->reg z ->YiMk call msg fence owns ->linked z).
Variable watch:word 64->Prop.
Definition YiMs:= (forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->Yhoe entry msg watch site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->linked site ->linked fin).
Theorem YiMt last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->YiN entry(strlit "evm_empty") -> (forall s t fr,reached creation_body entry QaH.Ycq s ->evaluate(QaH.Ycq,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->Ya entry(strlit "msg")msg ->storage_before entry tx fence ->YiMk entry msg fence owns ->(forall a,YiMj msg fence a ->watch a) ->YiMg entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->YiMo ->YiMp ->YiMq ->YiMr ->YiMs ->linked entry ->linked last.
Proof.
intros M Run Time Owned Room Empty Place Msg Storage Fields Observed(Before&SavedMark&SavedNonce& (SavedProcess&SavedRestore) &SavedInstall)Mark Nonce Restore Process Install Init.
set(P:=fun s:state 64 F=>linked s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yj t=Yj s ->P s ->P t).
{ intros s t E((R&W) &Old);split;[split|intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(Old a K))];[exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s t E W). }
assert(Heap:forall s,P s ->exists h,Yn s h/\alignment.aligned 3 h/\w2n h<=w2n Yy).
{ intros s(((G&_) &_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I((R&W) &Old);split;[split|];[exact(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)| |].
exact(YtH s t bs tx msg fence first owns _ _(proj1 R)Fr W).
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(Old a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(proj1(YhoQ entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>YhoW s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl)))).
- intros s v Ms Ps.
destruct(Heap s Ps)as(h&Ptr&A&Lim).
assert(Names:forall k,k<>strlit "ev" ->FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Transfer s _ h Ms);[|apply Names;discriminate|apply Names;discriminate|exact Ps].
constructor;[exact Ptr|unfold Yn;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- intros q args Here s child ls rt r z At(L&Old)Enter E Flow.
pose proof(Ybz creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj L Old))as(Lc&Oc).
destruct(SavedRestore q args s child ls rt r z At Here Enter E Flow ltac:(lia)(proj1 Lc))as(Rz&Keep).
exact(conj(conj Rz(proj1(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)Lc)))(fun a K=>eq_trans(Keep a K)(Oc a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YF6 _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in*.
pose proof(Ybz creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+destruct(Yg7D P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)as(len&site&done_&Path&Narg&Small&MsgSlot&Act&ExecInit&Exec&Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(Result:reg done_/\Yav done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yf2G site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)Owned Room Before Narg Small _ Exec I(proj1(proj1 ExecInit))(proj2(proj1 ExecInit))).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex Link.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaP _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Bound:w2n msg+176<=w2n hp).
{ pose proof(proj1(proj1(proj1 ExecInit)))as(h&os&fs&ws0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as<-;pose proof(Bounds packet bytes Owned);lia. }
assert(Origin:Yhoe entry msg watch x hp).
{ exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj Bound(proj2 ExecInit))))))))).
unfold Ya;rewrite MsgSlot;exact BoundMsg. }
destruct(Install x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)(conj Rx Link))as(G&C).
exact(conj G(conj C(proj2(SavedInstall x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)Rx)))). }
exact(conj(conj(proj1 Result)(proj1(proj2 Result)))(fun a K=>eq_trans(proj2(proj2 Result)a K)(proj2 ExecInit a K))).
+change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg7I P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Ps&Old).
destruct(SavedMark s t Ms Data Dom Byte Named Eval(proj1 Ps))as(_&_&Keep).
destruct(Mark s t Ms Data Dom Byte Named Eval Ps)as(Key&Pt);exact(conj(conj Pt(fun a K=>eq_trans(Keep a K)(Old a K)))Key).
- intros s t At Key(Ps&Old)Eval;pose proof(YaP _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Yhoa entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t(path_mapped _ _ _ _ M At)At ltac:(lia)Key(proj1 Ps)Owned Room Before SavedNonce Eval)as(Rt&Keep).
exact(conj(Nonce s t At Key Ps Eval ltac:(lia))(fun a K=>eq_trans(Keep a K)(Old a K))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(Ybz creation_body entry YfG s(strlit "process_message") [Var Local(strlit "msg")]Ycq ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj R W))as(Lc&Oc).
destruct(SavedProcess s ls rt fr z Path At Enter Name Ev ltac:(lia)(proj1 Lc)Oc)as(Final&Cells).
exact(conj(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)Lc Final(YiMl entry(set_locals ls(dec_clock s))msg fence owns Fields(fun a K=>Oc a(Observed a K))))(fun a K=>eq_trans(Cells a K)(Oc a K))).
Qed.
End Registration.
End QcSP.
Module QcSQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL Qag Qb6g Qlx QbQ QaG QQ QaH Qay Qb4 Qab Qlj QFo QtD Qb6c QcG QkS Qm2 QN Qao Qae Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Lemma YiMu(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YoO,s)=(None,t) ->G s ->G t.
Proof.
intros M Owned Room Run(Reg&Links);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoO=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoO,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YO6 _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|exact(YtH s t bs tx msg fence first owns hp hp(proj1 Reg)Heap Links)].
apply(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Theorem YiMv(s t:state 64 F)rv lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s -> (~YB2 s ->~YCI s ->Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Initial Sites Run Cut.
assert(Same:forall x y,Yj y=Yj x ->G x ->G y).
{ intros x y E(R&W);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W). }
destruct(Yaz YA driver s)as(k&Work).
destruct(classic(YB2 s))as[Stopped|More].
{ destruct(proj2(Yew3 s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E(proj1 Initial)).
- assert(Me:mapped ep)by(change(mapped(Yj ep));now rewrite E).
exact(Same fin t Back(YiMu ep fin Me Owned Room Root(Same s ep E(proj1 Initial)))). }
destruct(classic(YCI s))as[Ready|Other].
2:{ exact(Yi1E bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t rv lower M Owned Room Initial(Sites More Other)Run Cut). }
refine(proj2(YewH s t rv k G M Ready Run Work Same _ _(proj1 Initial))).
- intros x y Mx Root;exact(YiMu x y Mx Owned Room Root).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yj en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yvn en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[|exact(YtH en last bs tx msg fence first owns hp hp(proj1 Re)Frame W)].
refine(YhJ en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
Qed.
End Driver.
End QcSQ.
Module QcSR.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import QfL Qgl QT Qgx QgH QFX Qcs QaV QQ Qac QaC Qb4 QJ Qab Qlj QcPo QtD QcG QkS QN QAF QaA Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Local Abbreviation move:=(YiGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).
Lemma YiMw s t:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Yyh,s)=(None,t) ->L s ->L t.
Proof.
intros Ms Owned Room Run(R&ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YYP en u ev rec err rv Ms Bz Ez Fr Cz Gap Sz eq_refl Body)as Su.
destruct(Yvn en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split.
- exact(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s(set_locals(locals s)u)hp Ms Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R).
- exists ev,rec;exact(conj Fr(conj Low(conj Gap Su))).
Qed.
Definition YiMx(ep:state 64 F)lower:=forall en r z,reached Ygx ep finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yj en=Yj ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->L z.
Lemma YiMy ep t lower:mapped ep ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Ygx,ep)=(None,t) ->lower<=clock t ->G ep ->YiMx ep lower ->L t.
Proof.
intros M Own Room Arm Cut(Reg&Links)Body.
destruct(YbN2 _ _ _ _ _ _ _ _(reached_root Ygx ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg8Y _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yj en=Yj ep)in Entry.
assert(Ge:G en).
{ split;[exact(YgR ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Reg)|exact(Ycc ep en Entry Links)]. }
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(move z(YcX ep u(strlit "err2"))Exit(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge)).
- apply(move last(YcX ep u(strlit "err2"))End).
exact(YiMw h last(path_mapped _ _ _ _ M Caught)Own Room Hand(move z h H(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge))).
Qed.
End Driver.
End QcSR.
Module QcSS.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbm QZ QlN Qaa QeR QcF QazI QN Qau Qat QaT Qae QdB QbE Qa0 Qfu QcU Qcp.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma YiMz {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns:YIA s bs tx msg fence first hp old fresh warm owns -> (forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->Yav s ->Yav t.
Proof.
intros(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yn in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r, (base=tx/\List.In spec tx_rows \/base=bs/\spec=YaL) ->Yl s base(record_offset spec)=Word(Yo r) ->YaT s hp r ->YaT t top r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\ Yl s base(record_offset spec)=Word(Yo item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybv s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Yba s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(YrR t hp top r Grow);apply(Yfc s t hp r Tr Dom Byte).
intros x len a Seg C;apply Cold;right;right;right;exists r,x,len;auto. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yl;apply Cold;right;left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yic s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists top,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yn in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists top,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yl;rewrite Cold;[exact Val|]].
left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(conj(Row bs YaL q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
Lemma YiN0 {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:YIA s bs tx msg fence first hp old fresh warm owns -> (forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a) -> (forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->Yav s ->Yav t.
Proof.
intros L Cold Keys Dom Byte.
pose proof L as(H&_&_&_&_&_&_&_&Bs&Ts&_).
refine(YiMz s t bs tx msg fence first hp hp old fresh warm owns L Cold _(N.le_refl _)_ _ Dom Byte);unfold Yn;now rewrite Keys.
Qed.
End QcSS.
Module QcST.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT Qap QJ QcG Q8q QN Qcp.
Open Scope N_scope.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Opaque evaluate Yi guestAst.
Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
End Merge.
End QcST.
Module QcSU.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Q8i QcG QN Qat QaT.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
End Rollback.
End QcSU.
Module QcSV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QpT QU QcK QbQ Qap Qaks Qakt Qam QaG QaV QQ QU4 Qka Qay QdF QbX QJ QcSS QAq Q7Q QcG Q98 Q8u QazI Qbh QN Qau QzW Qao Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@YbK F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Lemma YiN1(s t:state 64 F)ev dst cap len rv:mapped s ->w2n msg+176<=w2n packet ->YF s ev ->YH ev ->Ya s(strlit "n")len ->eval s(Ybc(strlit "ev")216)=Some(ValWord cap) ->eval s(Ybc(strlit "ev")144)=Some(ValWord dst) ->len<>n2w 0 ->w2n len<=w2n cap ->YeuP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns s dst(w2n cap) ->evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yav s ->Yav t.
Proof.
intros M Room Ev Fr Arg Cap Dst NZ Fits(After&Bounds&Separated&Catalog)Run(Tables&Original)Links.
pose proof Tables as(hp&os&fs&ws0&Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_).
pose proof(Bounds hp Ptr)as Fit.
pose proof(YdfO s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(Yaz YA(Yh guestFn_set_retdata)s)as(k&Work).
destruct(YdeX s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)as(_&Keys&_&Keep).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(Yrv ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct Tables as(h&old&fresh&warm&L).
change(YIA s bs tx msg fence first h old fresh warm owns)in L.
pose proof L as(H&_&_&_&_&_&_&_&_&_&Block&Tx&Warm&Gr&_).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
refine(YiN0 s t bs tx msg fence first hp old fresh warm owns L _ Keys Dom Byte Links).
intros a[B|[T|[MsgCell|(r&b&n0&I&Seg&Cell)]]];apply Outside;unfold YD in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide b n0 Seg)as(_&_&End);lia.
- pose proof(Separated hp old fresh warm Ptr Block Tx Warm Gr r(in_or_app _ _ _(or_introl I))b n0 Seg)as Far.
unfold YU in Far;destruct Far;[right|left];lia.
Qed.
Theorem YiN2(x z:state 64 F)args body ls rt r ev:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->YF x ev ->YH ev ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(forall len cap,Ya call(strlit "n")len ->eval call(Ybc(strlit "ev")216)=Some(ValWord cap) ->len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Ybc(strlit "ev")144)=Some(ValWord dst) /\ YeuP bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->evaluate(body,call)=(r,z) ->Yah r ->reg call/\Yav call ->reg z/\Yav z.
Proof.
intros M Owned Room Ev Fr Ew Enter call Reuse Run Flow(Reg&Links).
split.
- exact(proj1(Yg6s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun _=>False)x z args body ls rt r ev M Owned Room ltac:(intros a Bad;destruct Bad)Ev Fr Ew Enter Reuse Run Flow Reg)).
- destruct Ew as(empty&Empty).
pose proof(proj1 Reg)as(hp&os&fs&warm&Layout).
change(YIA call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&Gr&_).
pose proof(YF6 x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ypj(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QzW.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(YfI val Shape)as(len& ->).
destruct(YcD x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yrv ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(decide(len=n2w 0))as[->|Nonzero].
+destruct(Y9C call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(Yf2F call z bs tx msg fence first hp hp owns packet bytes(proj1 Reg)Ptr _(N.le_refl _)Room(or_introl Owned)_ _ Dom Byte _ Links).
*unfold Yn;now rewrite G.
*now rewrite G.
*now rewrite G.
*intros a Low _;apply W;apply Away;change(w2n hp<=scratchStart)in Max;lia.
+destruct(YEV call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(YiN1 call z ev dst cap len rv M Room Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run Reg Links). }
pose proof(YdfO call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Ydef call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydeb hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
refine(Yf2F call z bs tx msg fence first hp top owns packet bytes(proj1 Reg)Ptr _ ltac:(lia)Room(or_introl Owned)_ _ Dom Byte(fun a Bound _=>Keep a Bound)Links);unfold Yn;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
Qed.
End Retdata.
End QcSV.
Module Qne.
Import QjU Qb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgl QcK Q2V QPs Qcs FrameIterationWork QbQ Qap QaG QbP QaV QQ Qrv Qka Qac Qb4 Qaq QJ QaU Qab Qaj QcSR Qlj QcG QY QN QT5 QoD QcI Qcp.
Import Q9h Qfz SiteTracker Qzp QSA Qbxf.
Import QcKb QcKc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcST QMd QG QT QU QCR Q7Q QcSV Q7V QdF QQW.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let step:=fun s t=>G s ->G t.
Lemma YiN3(p:prog 64)x y o:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->Yetp x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M Owned Room(Keys&Words)E R.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
exact(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp M Owned Room Dom Byte Ptr Keys(fun p B=>Words p ltac:(lia))R).
Qed.
Definition YiN4(root:prog 64)(start:state 64 F)lower:=forall site args x body ls rt r z,reached root start site x ->YJ site(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->step call z.
Definition YiN5(call z:state 64 F) :=owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\ exists kid h ac sk,Ya call(strlit "child")kid/\YH kid/\ YfF call h kid ac sk/\Ybi call kid msg/\G z.
Definition YiN6(z:state 64 F) (call:state 64 F) :=G z/\forall a,w2n a+8<=w2n tx ->memory z a=memory call a.
Definition YiN7(r:option(result 64)) (x call z:state 64 F) (f:funname) (args:list(exp 64)):=if bool_decide(f=strlit "set_retdata")then G call ->exists ev,YF x ev/\YH ev/\ (args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->Yg6q bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YKQ(memory call)child 168 264/\YKQ(memory call)child 176 272) ->G call ->YiN5 call z else if bool_decide(f=strlit "incorporate_child_on_success")then G call ->exists parent,YF call parent/\YH parent/\(~YeuH call parent ->YiN6 z call)else if bool_decide(f=strlit "create_finish")then G call ->exists child,YF call child/\YH child/\ (forall v,r=Some(panSem.Return v) ->Yi0u call bs tx msg fence first child)else step call z.
Lemma YiN8 initial site x body ls rt f args r z lower:mapped initial ->reached QG.entry_call initial site x ->YJ site f args ->lower<=clock z ->mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->empty_word x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YGc call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns body ->YiN7 r x call z f args ->step call z.
Proof.
intros M0 Visit SiteName Time Mx Owned Room Empty Enter call Body End All Site R.
unfold YiN7 in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(YiN2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z args body ls rt r ev Mx Owned Room Active Placed Empty Enter _ Body End R).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(Qaru.Ye2v x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg6r bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+apply bool_decide_spec in UndoAccess;subst f.
destruct(YcD x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(YiN3 _ call z _ Mx Owned Room(Yeu8 call z child rv Mx Ch Ac St Body)Body R).
*destruct(Site Different R)as(_&_&_&_&_&_&_&_&_&_&_&Post);exact Post.
+destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ destruct(bool_decide(f=strlit "create_finish"))eqn:Create;[|exact(Site R)].
apply bool_decide_spec in Create;subst f.
destruct(Site R)as(child&Active&Placed&Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Yi0v call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z child r Mx Owned Room Active Placed Publish All Body End Time R). }
apply bool_decide_spec in Success;subst f.
destruct(Site R)as(parent&Active&Placed&Nonempty).
destruct(YcD x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(YeuH call parent))as[Zero|Other].
2:{ exact(proj1(Nonempty Other)). }
exact(YiN3 _ call z _ Mx Owned Room(proj1(YeuI call z parent rv Mx Active Placed Zero Body))Body R).
Qed.
Definition YiN9(en:state 64 F)lower:=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->match YB9 f with|finish_other=>f<>strlit "state_restore" ->f<>strlit "create_finish" ->YiN7 r x call z f args|finish_stack|finish_copy=>G call ->YRC x f args|_=>True end.
Theorem YiNA(initial en z:state 64 F)r lower:mapped initial ->reached QG.entry_call initial Qcs.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->YiN4 Qcs.finish_body en lower ->YGc en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcs.finish_body ->Yi10 en bs tx msg fence first ->YiN9 en lower ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Calls Run Flow Cut Init.
set(P:=fun x:state 64 F=>exists y,mapped y/\G y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
refine(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcs.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qfz.Yyn Qcs.finish_body en P Qcs.finish_body).
{ refine(Yeu6 Qcs.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y Lex Px E Out;pose proof(Y8 _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(YiN3 _ x y o Mx Owned Room _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Y8 _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(YiN3 _ x y o Mx Owned Room _ E).
split.
2:{ destruct(YfQo en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(Yse _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[Yec9]in H;destruct(Ykr de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YZD _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YdhM _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YEB _ _ _ _ _ _ _ Write).
rewrite(Yd9U x de k ev dst Off Ev Dst);cbn;split;[apply(Yrv ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Y8 _ _ _ _ Lex)as At.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YRC x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YB9 f)eqn:Kind.
- left;unfold YRC;rewrite Kind;exact Logic.I.
- left;unfold YRC;rewrite Kind;exact(YfQo en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(YhHF f Kind)in Here;exact(Yfsf en x site args Lex Here).
- right;destruct(decide(f=strlit "state_restore"))as[->|Diff].
+exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
+assert(Other:YiN7 o x(set_locals ls(dec_clock x))y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi0z en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
exact(YiN8 initial site x body ls rt f args o y lower M0(reached_trans _ _ _ _ _ _ Root At)Here(Time _ _ _ _ Inside Body)Mx Owned Room(Yse _ _ _ _ _ At EmptyAtEntry)Enter Body End(Yi0w en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcs.finish_body body _ Inside All)Other). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(YiN3 body(set_locals ls(dec_clock x))y o Mx Owned Room(Yeu1 x y f args body ls rt o Mx(Yse _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
Definition YiNB(ep:state 64 F)lower:=forall en r z,reached Ygx ep Qcs.finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->YiN9 en lower/\Ycs z.
Theorem YiNC initial a ep lower:mapped initial ->reached QG.entry_call initial Ybo a ->mapped a ->empty_word a ->owns packet bytes ->w2n msg+176<=w2n packet ->reached Ybo a Ygx ep ->YiN4 Ygx ep lower ->YGc ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygx -> (forall en,Yj en=Yj ep ->Yi10 en bs tx msg fence first) ->YiNB ep lower ->YiMx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M0 Root M Empty Owned Room Arm Restore All Frames Sites en r z Here Edge Entry Run Flow Time Ge.
destruct(Sites en r z Here Edge Entry Run Flow Time Ge)as(Writers&Stack).
split;[|exact Stack].
pose proof(reached_trans _ _ _ _ _ _ Arm Here)as At.
refine(YiNA initial en z r lower M0(reached_trans _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ M At) (Yse _ _ _ _ _ At Empty)Owned Room _(Yi0w ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygx _ _ Here All) (Frames en Entry)Writers Run Flow Time Ge).
intros site args x body ls rt o y Hit.
exact(Restore site args x body ls rt o y(reached_trans _ _ _ _ _ _ Here Hit)).
Qed.
End Body.
End Qne.
Module QcSW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL Qgl Qdz QKF QU Qb9W QfD QaF FrameIterationWork QQ QcZ QaH Qac Qb4 QJ QcSP Qlj QcSQ Qjx QcG QkS QcHC QY QN Qcp.
Import Qne QMd QsB Qup.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YiND(s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a ->forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->evaluate(Ygx,ep)=(None,b) ->G ep ->Yk4 a ep ->reached Ybo a Ygx ep ->YiN4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygx ep lower ->YGc ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygx ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a ->L b).
Theorem YiNE entry s lower watch:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->reached creation_body entry driver s ->Yhoc entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->YiMq entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ->YGc entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body ->YiND s lower ->Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Root Save Restore All(Child&Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga&Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(YeuV a b Done E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
assert(Post:G ep/\Yk4 a ep).
{ refine(Yf2s a ep(fun s=>G s/\Yk4 a s)lower(proj1 Ma)_ _ Epi Time(conj Ga(Ynq _ _ eq_refl))).
- intros x y Q((Rx&W) &Px);split;[|exact(YpL a x y Px(Ynq x y Q))].
split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Rx)|].
exact(Ycc x y Q W).
- intros q args x body ls rt v z Visit Here Enter call Eval Tz(Gc&Pc).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _(YhpS a Done)Visit)))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Gc)as(Lz&Pz).
split;[|exact(YpL a call z Pc Pz)].
split;[exact(proj1(Save q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz(proj1 Gc)))|exact Lz]. }
destruct Post as(Ge&Protected).
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- split;[|left;exact(YbMy ep b Run)].
exact(YiMu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b(YI _ _ _ _ Epi Ma)Owned Room Run Ge).
- apply(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path).
2:{ exact(Yi0w entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body _ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Path))All). }
intros q args x body ls rt r z Visit Here Enter call Eval Flow Tz Gc.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)))as Hit.
split;[exact(proj1(Save q args x body ls rt r z Hit Here Enter Eval Flow Tz(proj1 Gc)))|exact(proj1(Restore q args x body ls rt r z Hit Here Enter Eval Flow Tz Gc))].
Qed.
End Driver.
End QcSW.
Module QcSX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW8 QfY QcE QES Qag Qaw Qb1 Qan QaF Qa3 QaG QbD Qcj Qmq Qbp QQ QaH Qbc Qac Qai Qcc Qb4 QJ Qab QtD QY QN QG QEj Qae Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YiNF input ctxt s0 k head pre s t lower v hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->reached driver head Yz s ->Qbp.driver_prefix head pre ->lower+1<=clock pre ->Yj s=Yj pre ->Yb4 start pre ->Yn s hp ->w2n hp<=w2n Yy ->Ycs s ->Ynd s v ->eval s Yar=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) ->Ycs t/\ (forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank H Lim(child&r&Fr&Lo&Gap&E' &R' &_)Kind Fetch Call.
pose proof(Yaa guestAst _ s0 D)as Base.
destruct Bank as(ev&rec&tail&root&stack&X0&_&_&_&_&Buf0&_).
pose proof(Yme start pre Yce lower M Base U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:YZ s)by(change(YZ(Yj s));now rewrite Eq).
assert(X:YaE s ev rec)by(change(YaE(Yj s)ev rec);now rewrite Eq).
assert(Buf:Yad s ev)by(change(Yad(Yj s)ev);now rewrite Eq).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1 X)as(E&R&_);unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgEV input ctxt s0 k s t v ev rec hp D Site Kind(YVU start s M Base Site)Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St&Keys&W).
destruct memory_route_keys as(KT&KF&KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+exact(Keys key I).
+exact(Yao _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+exact(Yao _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- exact W.
Qed.
End QcSX.
Module QoU.
Import Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qlu Qas QT Qdv Qb3 Qan QaF Qah QQ Qac Qai Qb4 QJ QaU Q4y Q0o Q08 Q3F Qjx QcG QkY QY QN Qgn QG Qaz QdZ Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiNG input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start root site ->reached QG.entry_call start root site ->reached root site Yz a ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=71 ->Yny owns a ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let live:=fun x=> (YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav x) /\Ycs x in live a ->live b.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time live Live.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Live as(Ga&ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
refine((fun out=>conj(proj1 out)(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap(proj2 out))))))) (YiGl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec a b current target(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Route))Fr Small Gap Owned Room Fetch Fit Link Field _(conj Ga St)E)).
intros x z v Here Name((R&Prev) &Stack)Run.
assert(Cut:lower<=clock z)by(pose proof(YaP _ _ _ _ Here)as T;rewrite E,Run in T;exact(N.le_trans _ _ _ Time T)).
pose proof(reached_trans _ _ _ _ _ _ Route Here)as Get.
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:Yg0 start(Yh guestFn_get_account)x).
{ destruct Packet as(out&A&V);exists out;exact(conj A(reached_trans _ _ _ _ _ _ V Get)). }
split.
- exact(YiMe _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v D U P Nib Sponge Bl Floor Arr O To Run Cut Room Sub(ex_intro _ target(conj Name Query)) (YiMf _(or_intror(or_introl eq_refl))x lower bs tx msg fence first owns target(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- exact(YiMa input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v target ev rec D U P Nib Sponge Bl Arr Floor O To Fr Gap Stack Run Cut Room Sub Name Query R).
Qed.
Theorem YQP input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start root site ->reached QG.entry_call start root site ->reached root site Yz a ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->eval a Yar=Some(ValWord(w2w op)) ->w2n op=71 ->Yny owns a ->evaluate(Yz,a)=(None,b) ->lower<=clock b -> (YbK a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav a) /\Ycs a ->Yfz a b bs tx msg fence first.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live.
refine(YiGh bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b Live _).
intros wide Incl Init.
refine(YiNG input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide root site a b op D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room(fun p len H=>Incl p len(Sub p len H))KeyEnd Geo Fetch Byte _ E Time Init).
intros ev Active.
destruct(Identified ev Active)as(current&target&Fit&Link&Field&Small&Q).
exists current,target;split;[exact Fit|split;[exact Link|split;[exact Field|split;[exact Small|]]]].
intros addr Word;destruct(Q addr Word)as(p&len&R&C).
exists p,len;exact(conj(Incl p len R)C).
Qed.
End QoU.
Module QnZ.
Import Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas Qgl QT Qdz QU Qb3 QfD Qan QaF FrameIterationWork QaG Qah QmE QQ QaH Qac Qai Qb4 QJ Q4y QcSW Qjx QcG QkY QY Qaj QZ QN QG Qa2 QdZ Qcp.
Import QcPo QcPm Qgn Qf3 QcPl Qdv QcPn Qaz Qlj QcSR Qne.
Import QcSX QfY QeJ QcE BBCopy Qku QfW Qbp QaP Qa3 Qab.
Import QcKc QoU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YiNH(start s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a ->forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->evaluate(Ygx,ep)=(None,b) ->G ep -> (exists pre,Qbp.driver_prefix s pre/\Yam Yap pre=true/\ lower+1<=clock pre/\Yj a=Yj pre/\Yb4 start pre/\ Yi11 pre bs tx msg fence first) /\ YiNB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a -> (List.In(w2n op)Yf2 ->YiGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower) /\ (~List.In(w2n op)Yf2 -> (exists pre,Qbp.driver_prefix s pre/\Yam Yap pre=true/\ lower+1<=clock pre/\Yj a=Yj pre/\Yb4 start pre) /\ ((w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) ->YeD a) /\ ((w2n op=82 \/w2n op=83) ->forall ev,YF a ev ->YMF(memory a)ev=true))).
End Driver.
Theorem YiNI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start root site ->reached QG.entry_call start root site ->reached root site driver head ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall ev,YF head ev ->Ybw head ev 16=0) ->Yny owns head ->YiNH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start head lower ->YiND bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns head lower.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Head Room Sub KeyEnd Geo EmptyHead TargetHead(Finish&Other).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Head))as Mhead.
split.
{ intros a b At Done E Cut Origin Start ep Epi Kind Arm Ge Protected Path Restore All.
destruct(Finish a b At Done E Cut Origin Start ep Epi Kind Arm Ge)as((pre&_&_&_&Same&Bank&Seed) &Calls).
pose proof(YiNC bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a ep lower M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Head At)) (path_mapped _ _ _ _ Mhead At)ltac:(destruct Start as(_&ev&rec&Fr&Small&Gap&Ev&Cur&Empty&_);exact Empty) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room Path Restore All(fun en Entry=>Yi12 start pre a ep en bs tx msg fence first(proj1(path_mapped _ _ _ _ Mhead At))Same Bank Seed Epi Kind Entry Protected)Calls)as Body.
pose proof(YI _ _ _ _ Epi(path_mapped _ _ _ _ Mhead At))as Mep.
pose proof(YiMy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ep b lower Mep(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Arm Cut Ge Body)as End.
exact(conj(proj1 End)(or_intror End)). }
intros a b op At Fetch No E Time Origin Live.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Route.
destruct(classic(Ylf op))as[Ar|NotAr].
{ exact(YiGe input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op D M0(reached_trans _ _ _ _ _ _ Root Route)Ar Fetch E Digit ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)Bl Floor Arr Live). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(YiGc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a b M0(reached_trans _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))Geo Live). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(YiGg input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D M0(reached_trans _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live). }
pose proof(YgBh a op NotAr Hash Temp No)as Cases.
assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
destruct(classic(w2n op=71/\Yny owns a))as[(Byte&Identified)|Missing].
2:{ assert(Operands:forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(YerX a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Different:Yx a<>Yx head).
{
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
assert(Active:forall ev,YF a ev ->YF head ev)by(unfold YF;now rewrite Gl).
destruct Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybw,Yl;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yl in*;now rewrite Mem. }
destruct(Other a b op At Fetch No NotAr Hash Cases Missing Operands Different E Time Origin Live)as(Write&Read).
destruct(classic(List.In(w2n op)Yf2))as[Writer|Reader].
{ exact(YiGp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op lower Fetch(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Route)) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room(Write Writer)E Time Live). }
destruct(Read Reader)as((pre&Prefix&On&Cut&Eq&Bank) &Copy&Store).
assert(Kind:Ynd a(w2n op)).
{ unfold Ynd.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C(Copy C))|right;right;right;right;exact(conj S(Store S))].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
refine(YiGf input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D M0(reached_trans _ _ _ _ _ _ Root Route)_ E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live).
intros hp Ptr Max Stack.
destruct(YiNF input ctxt s0 k head pre a b lower(w2n op)hp D M0 U P(reached_trans _ _ _ _ _ _ Root Head)At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(Post&Keys&W).
split;[exact Post|split;[exact Keys|]].
intros addr Low _ End;apply W;lia. }
exact(YiNG input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns root site a b op D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live).
Qed.
End QnZ.
Module QcSY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QgA QbSb Qgd Qb2 QbCN Qa3 QaG QaI QbCX Qcj QbCg Qbp QaP QaH Qac QJ QY QaJ QN QtO QG QbSc QbCO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YiNJ(head:S)bs pl rows n bo arr tx log builder msg fence first:Yak head bs pl rows n bo arr tx log builder msg fence first -> (forall child,YF head child ->Ybi head child msg) ->forall bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ym3 bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head ->Ym3 bs pl rows n bo arr tx log builder msg fence first head.
Proof.
intros R Links bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(ev&rec&a&b&Fr&Lo&Gap&Stack&_&Rows&_).
exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(conj Stack(conj R(conj Rows(Links ev(proj1 Stack)))))))).
Qed.
Theorem YiNK input ctxt s0 k lower head bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ynp start lower ->Yhhb start lower ->reached QG.entry_call start driver head ->Yak head bs pl rows n bo arr tx log builder msg fence first -> (forall child,YF head child ->Ybi head child msg) ->forall pre,Qbp.driver_prefix head pre ->Yam Yap pre=true ->lower<=clock pre ->Ym3 bs pl rows n bo arr tx log builder msg fence first pre.
Proof.
intros D start Awh CB At R Links pre Past On Time.
assert(Th:lower<=clock head)by(pose proof(Yas _ _ _ _(Yck head pre Past));lia).
destruct(Awh head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&_).
pose proof(YiNJ head _ _ _ _ _ _ _ _ _ _ _ _ R Links _ _ _ _ _ _ _ _ _ _ _ _ Seed)as Root.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgAn start head C0 At)as(x&y&_&Cy&Rx&Sy&Fr).
pose proof(Yoz bs pl rows n bo arr tx log builder msg fence first head y(eq_sym Fr)Root)as Ly.
destruct(CB x y Rx Sy ltac:(lia)bs pl rows n bo arr tx log builder msg fence first Ly head At Fr Th)as(Fin&Oth).
apply(Yoz bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)pre eq_refl).
refine(YKi bs pl rows n bo arr tx log builder msg fence first head lower Mh Root Fin _ pre Past On Time).
intros s t op At' Fetch Res Run Low L.
pose proof(reached_trans _ _ _ _ _ _ At At')as Site.
destruct(classic(w2n op=231 \/w2n op=232))as[Sw|Nsw].
{ exact(YfHp s t(w2n op)_ _ _ _ _ _ _ _ _ _ _ _ Sw Fetch(path_mapped _ _ _ _ Mh At')L Run). }
destruct(classic(List.In(w2n op)YfI8))as[Ar|Nar].
{ exact(YfIA input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site Ar Fetch L Run). }
destruct(N.eq_dec(w2n op)92)as[E|N92].
{ exact(YfIW input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)64)as[E|N64].
{ exact(leaf64 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)74)as[E|N74].
{ exact(leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)8)as[E|N8].
{ exact(leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
apply(Oth s t op At' Fetch);[|exact Res|exact Run|exact Low|exact L].
pose proof(YfHt s op Res)as R0.
apply YgAo;[exact R0| | |rewrite N2Nat.id;exact Nar|rewrite N2Nat.id;exact N92|rewrite N2Nat.id;exact N64|rewrite N2Nat.id;exact N74|rewrite N2Nat.id;exact N8];intro E;apply Nsw;apply(f_equal N.of_nat)in E;rewrite N2Nat.id in E;cbn in E;tauto.
Qed.
End QcSY.
Module Qqt.
Import Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qlu Qdl QcE Qcm FrameIterationWork Qa3 Qbp QaP QaH Qbu Qay QJ QiV QQI QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcSY.
Definition YiNL {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->Live x ->Live y ->cut<=clock y ->source_work YA YR(dec_clock x)=Some j ->Yb4 start x ->Yo4 bs tx msg fence first x ->YbS(dec_clock x)y j ->YiFV x ->Yfz x y bs tx msg fence first.
End Qqt.
Module QoK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qj5 FrameIterationWork Qa3 Qbp QaP QaH QJ QN.
Import QgQ QCW Qk4 Qm4 QIa.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YiNM {F}(P:state 64 F->Prop)head x:live_history P head x ->live_history(fun u=>P u/\live_history P head u)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.
Definition payment_packet {F}(start:state 64 F)bs tx msg fence first x:=Yv2 start x/\YtB x msg/\Ytn x bs tx msg fence first/\Yu7 x.
  End QoK.
Module QhK.
Import QZ QpP QeK QcKo Qn6 QdN Qpn Qi4 Qb7 Qb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import BBCopy QeJ Qf3 QcE Qgl Qdz QU QfD QaF FrameIterationWork Qa3 QaG QmE Qbp QaP QaH Qb4 QJ Qaj QnZ Qlj Qne QiV QcPo Qjx QcG QN QG Qa2 Qku Qcp.
Import QgQ QaR Qgn QaD Qas Qdv Qaz Qan Q1F Qo1 Qab QdL Qh4 QQ QcPq Qmg QcPj QY Qqt Qb2 Qim QoK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiNN {F}(Live:state 64 F->Prop)head bs msg x:=payment_history Live head x/\Yp2 head bs msg x.
Definition YhM {F}(start head:state 64 F)bs pl rows n bo arr tx log buf msg fence first(Live:state 64 F->Prop)x:= (Yb4 start x/\Yo4 bs tx msg fence first x) /\ payment_packet start bs tx msg fence first x/\(Yp2 head bs msg x/\Yl x msg 32=Yl head msg 32) /\ (Qbp.driver_prefix head x ->Live x ->forall a,Yj a=Yj x ->receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Definition YiNO {F}(start:state 64 F) (lower:N) :=forall head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop),let Live:=fun s:state 64 F=>(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s) /\Ycs s in reached QG.entry_call start driver head ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,reached driver head Yce x ->YbC x log) ->Y7 head bs tx msg fence first owns ->Yjv head msg owns -> (forall child,YF head child ->Ybi head child msg) -> (Yoy(Ydf head) ->Yp2 head bs msg(Ydf head)) ->YkT head lower Live -> (YiM9 head(lower+1)bs tx msg fence first Live/\ YiMC start head(lower+1)bs tx msg fence first Live pl rows n bo arr log buf/\ Yi1o start head(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(fun x=>payment_history Live head x/\Yo4 bs tx msg fence first x/\Yp2 head bs msg x) /\ YiI1 start head(lower+1)bs tx msg fence first(payment_history Live head)pl rows n bo arr log(BuilderKeyBuffer buf)) -> (YiNL start head(lower+1)bs tx msg fence first(payment_history Live head) ->YiGw start head(lower+1)bs tx msg fence first(YiNN Live head bs msg)) /\ (((YiFf start head(lower+1)bs tx msg fence first(YiNN Live head bs msg) ->Yi1b start head(lower+1)bs tx msg fence first(YiNN Live head bs msg)) ->Yi1Y start head(lower+1)bs tx msg fence first(YiNN Live head bs msg)) ->forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x).
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YiNP(start s:state 64 F)lower:=YkT s lower L/\ (YiMC start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\ YiI4 start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\ YiNL start s(lower+1)bs tx msg fence first(payment_history L s) /\ (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a ->forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->evaluate(Ygx,ep)=(None,b) ->G ep ->YiNB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).
Lemma YiNQ(start s:state 64 F)lower:code start=Yi ->reached QG.entry_call start driver s -> (forall ev,YF s ev ->Ybw s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Yny owns s ->YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YkT s lower L -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a(lower+1) ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->YiM9 s(lower+1)bs tx msg fence first L.
Proof.
intros Code At Empty M Own Room Target Balance Fuel Dispatch.
pose proof(YiGt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Empty Target Balance Dispatch)as Regions.
assert(Pass:YiM9 s(lower+1)bs tx msg fence first L).
{ intros x Past On Time Lx Hist a u op Eq Here Fetch No Writer Call BoundU.
assert(Copy:(w2n op=60 \/List.In(w2n op)Yoi) ->YeD a).
{ intro Need;exact(proj1(YHX start a x Code(reached_trans _ _ _ _ _ _ At Here)Eq(Fuel x Past On ltac:(lia)Hist a op Eq Here Fetch(or_intror Need)))). }
split;[|exact Copy].
refine(Regions a u op Here Fetch No Writer Call ltac:(lia) (ex_intro _ x(conj Past(conj On(conj Time(conj Eq Hist))))) (YiGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a Eq Lx)_).
revert Copy Writer;generalize(w2n op);clear - a;intros v Copy Writer.
unfold YQQ.
destruct(classic(v=60 \/List.In v Yoi))as[Special|Ordinary].
- specialize(Copy Special);tauto.
- cbn in Writer,Ordinary|-*;intuition congruence. }
exact Pass.
Qed.
Lemma YiNR(start s:state 64 F)lower:YiNO start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,reached driver s Yce x ->YbC x log) ->Y7 s bs tx msg fence first owns ->Yjv s msg owns -> (Yoy(Ydf s) ->Yp2 s bs msg(Ydf s)) -> (forall child,YF s child ->Ybi s child msg) -> (forall ev,YF s ev ->Ybw s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Yny owns s ->YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YkT s lower L/\ (YiMC start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\ YiI4 start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\ YiNL start s(lower+1)bs tx msg fence first(payment_history L s) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a(lower+1) ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->YhM start s bs pl rows n bo arr tx log buf msg fence first L x.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel&Move&Step)Dispatch.
destruct Move as(Packet&Access).
destruct(YiI5 start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L At ltac:(pose proof(proj1 Geo);lia) (fun x H=>YeA x bs tx msg fence first _ owns(proj1(proj1(proj1 H)))Sub)Access)as(LoadAt&Edges).
pose proof(YiNQ start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
destruct(Seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Links0 Initial Fuel(conj Pass(conj Packet(conj LoadAt Edges))))as(Build&Prefix).
pose proof(YiH0 start s lower bs tx msg fence first L Fuel)as OldMeter.
assert(Meter:YiGZ start s(lower+1)bs tx msg fence first(YiNN L s bs msg)).
{ intros x y j Past On Run Next Lx Ly;exact(OldMeter x y j Past On Run Next(proj1 Lx) (proj1 Ly)). }
pose proof(YiGy start s(lower+1)bs tx msg fence first(YiNN L s bs msg) (fun y H=>ex_intro _ owns(proj1(proj1(proj1(proj1(proj1 H))))))Meter(Build Step))as Other.
pose proof(YiGu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower(Yp2 s bs msg)M Own Room Empty Target Balance Dispatch Other)as Ready.
assert(Reduce:(YiFf start s(lower+1)bs tx msg fence first(YiNN L s bs msg) ->Yi1b start s(lower+1)bs tx msg fence first(YiNN L s bs msg)) ->Yi1Y start s(lower+1)bs tx msg fence first(YiNN L s bs msg)).
{ intro Lift;exact(YiGa start s(lower+1)bs tx msg fence first(YiNN L s bs msg)Meter(Lift Ready)). }
exact(Prefix Reduce).
Qed.
Lemma YiNS(start s:state 64 F)lower:YiNO start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,reached driver s Yce x ->YbC x log) ->Y7 s bs tx msg fence first owns ->Yjv s msg owns -> (Yoy(Ydf s) ->Yp2 s bs msg(Ydf s)) -> (forall child,YF s child ->Ybi s child msg) -> (forall ev,YF s ev ->Ybw s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Yny owns s ->YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YiNP start s lower ->YiNH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel&Move&Step&Finish&Dispatch).
pose proof(YiNR start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj Move Step)) (fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Yms _ _ _ _ O)))as Heads.
split.
- intros a b A Done E Time Origin Live ep Ep Kind Arm Ge.
split;[|exact(Finish a b A Done E Time Origin Live ep Ep Kind Arm Ge)].
destruct Origin as(pre&Past&On&Cut&Same&History).
destruct(Heads pre History On Cut)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Cut(conj Same(conj Bank(Yi14 bs tx msg fence first pre Keys)))))).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live.
pose proof(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live)as Write.
split;[intro I;exact(Write I owns(or_introl eq_refl) (fun _ _ X=>X))|intro Reader].
destruct Origin as(pre&Past&On&Cut&Same&History).
split;[exists pre;exact(conj Past(conj On(conj Cut(conj Same(proj1(proj1(Heads pre History On Cut)))))))|].
assert(Span:List.In(w2n op)YgBV ->YeD a/\forall ev,YF a ev ->YMF(memory a)ev=true).
{ intro Range;exact(YHX start a pre Code(reached_trans _ _ _ _ _ _ At A)Same(Fuel pre Past On Cut History a op Same A Fetch(or_introl Range))). }
split;intro Byte;assert(Range:List.In(w2n op)YgBV)by(unfold YgBV;cbn[List.In];intuition congruence).
+exact(proj1(Span Range)).
+exact(proj2(Span Range)).
Qed.
End Driver.
End QhK.
Module QcSZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbsd Qbse Q9a QbjE Qas Qb2 QJn QZ QT QCd QV7 QU QDD Qaa Qap QaG QbD QrX QoL QQ QvD Qay QN Qao Qa2 Qge QPS QSt.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import QcU QEo QUO QjU Qab.
Theorem YiNT {F}(s u z:state 64 F)child parent previous k bs pl rows n bo arr tx log builder msg fence first:YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YAa u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YiJ,u)=(None,z) ->source_work YA YiJ u=Some k ->YeN z parent previous bs pl rows n bo arr tx log builder msg fence first/\ YAa z parent bs pl rows n bo arr tx log builder msg fence first/\ forall a,scratchStart<=w2n a ->memory z a=memory s a.
Proof.
intros(_& (ev&rec&a&b&Fc&_&_& (Ev&_) &_& (floor&Rows) &Links) &_)Ch Fp Low Gap M Name Active Buf Valid View Call W.
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Mem:memory u=memory s)by exact(f_equal(fun x=>fst(fst x))View).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(fun x=>snd(fst x))View).
assert(Byte:be u=be s)by exact(f_equal snd View).
assert(Ru:YfF u floor child a b).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u floor a Mem Dom Byte Ra)(conj(Yh6 s u floor b Mem Dom Byte Rb)Sep)))))). }
pose proof(YoC s u child msg Mem Links)as Lu.
destruct(YeXF u z child floor a b parent previous bs pl rows n bo arr tx log builder msg fence first M Name Fc Fp Ru Lu Active Valid Call)as(Post&Vz).
split;[exact Post|split;[exact Vz|]].
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Active))as(hp&old&fresh&warm&L).
destruct(YeXE u z child floor a b k bs pl rows n bo arr tx log builder msg fence first hp old fresh warm M Name Fc Ru Lu L Call W)as(_&_&Keep).
pose proof(proj1 L)as(_&_&Limit&_);change(w2n hp<=scratchStart)in Limit.
intros addr Hi;rewrite Keep by lia;now rewrite Mem.
Qed.
Theorem YiNU(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YmA u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjW,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->w2n child+280<=w2n parent ->spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf Bank Zero View Run Flow Above.
assert(Valid:YAa u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(Yaz YA YiJ u)as(k&W).
destruct(YiNT s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap M Name Active Buf Valid View Roll W)as(Ia&Va&High).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YdfL a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf6c a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yl c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNQ a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YC9 parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YNQ a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i J;unfold Yl;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
destruct(Yh7N bs pl rows n bo arr tx log builder msg fence first c t YAM parent previous r(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)as(Len&Pay).
rewrite Pay.
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa u a _ _(Var Local(strlit "child"))child _ Fn Name Roll)as(ret&last&Body& ->);exact Name. }
assert(Keep:forall p,YH p ->spendable a p=spendable u p).
{ intros p(Lo&Hi&_);change(w2n p+280<=2965299200)in Hi.
unfold spendable,Ybw,Yl;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(Yh7K a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite(Keep parent Fr),(Keep child Fc)in H.
Qed.
End QcSZ.
Module QcSa.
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
Import Qas QZ QU Qmt Qaa Qap QaG Qtb QbD QaQ QrX QoL QUO QQ QbAU QAJ QvD QbAh Qay Qtl QJ Qbv Q4H QN QSh Qao QdU Q74 QBa QbS1 QSt QcSZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YiNV {F}(s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n child+280<=w2n parent ->Yf7b u parent bs pl rows n bo arr tx log builder msg fence first ->Ya u(strlit "out_start")(load_table(memory s)rec 72) ->Ya u(strlit "out_size")(load_table(memory s)rec 80) -> (p=YjW \/p=YlG) ->evaluate(p,u)=(None,v) ->w2n child+280<=w2n previous ->Yad s parent ->Yyr v scratchStart(w2n previous).
Proof.
intros builder Joint Ch Fr Low Gap M Name Active Buf SO View Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero&_&Win).
assert(Valid:YAa u parent bs pl rows n bo arr tx log builder msg fence first)by(left;unfold Yl;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=YiJ \/f=Ydt) ->evaluate(f,u)=(None,z) ->YeN z parent previous bs pl rows n bo arr tx log builder msg fence first/\ YAa z parent bs pl rows n bo arr tx log builder msg fence first/\Yf6v u z parent).
{ intros f z Case Run.
assert(Post:YeN z parent previous bs pl rows n bo arr tx log builder msg fence first/\ YAa z parent bs pl rows n bo arr tx log builder msg fence first/\ (forall i,Yn8 i ->Yl z parent i=Yl u parent i)).
{ destruct Case as[->| ->].
- destruct(Yaz YA YiJ u)as(k&W).
destruct(YiNT s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap M Name Active Buf Valid View Run W)as(Iz&Vz&High).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yl;rewrite Mem;apply High;destruct Off as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Active))as(hp&old&fresh&warm&L).
destruct(Yf7c u z child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm M Fr Above Name(proj1 Active)L(Sites _ _ _ _ L)Run)as(top&_&New&St&Fields&_).
pose proof(conj St(proj2 New))as Iz.
split;[exact Iz|split].
+left;rewrite Fields by(unfold YB3;cbn;tauto);unfold Yl;rewrite Mem;exact Zero.
+intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold YB3;cbn;tauto. }
destruct Post as(Iz&Vz&B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(YjP u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(Yf6y u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields&Transfer).
assert(Pair:YeN v parent previous bs pl rows n bo arr tx log builder msg fence first/\YAa v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yg8w p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A&B&_);auto. }
destruct Pair as(((Ev&Cur&Emp&StackP) &Handles) &Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Yl4 key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(YfSj v parent previous(load_table(memory s)rec 80) (load_table(memory s)rec 72) (YI _ _ _ _ Arm M)Fr Ev _ _ _ _).
- unfold buffer_below_rec,load_table;unfold Yl in Fields.
rewrite !Fields by(unfold Yn8;auto);rewrite Mem.
destruct Original as(fp&Fp&Lo&Room&End).
destruct Joint as(_& (e&rr&aa&ak&_&_&_& (Ac&_&_&Stack0) &_) &_).
unfold YF in Ac,Ch;rewrite Ch in Ac;injection Ac as<-.
destruct Stack0 as(base&sp&cap&cursor&top&_&_&_&_&_&_&_&_&Fc&_&Ct&Bound).
rewrite Fp in Fc;injection Fc as<-.
exact(conj Lo(conj Room(N.le_trans _ _(w2n previous)End ltac:(lia)))).
- unfold Ya;rewrite Words by auto;exact Hsize.
- unfold Ya;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold load_table;unfold Yl in Fields;rewrite Fields by(unfold Yn8;auto);rewrite Mem;exact Fit.
Qed.
End QcSa.
Module QcSb.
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
Import Qbsq Qbse Q9a QbjE QbOt Qas QZ QCd QU QDD QzB Qmt Qap QfB QrX QUO QQ QAJ QbAh QY5 Qey QN Qge Q74 Qbst QbcV Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiNW(u v:state 64 HostMemory.HostMemory)child parent previous o tail bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YmA u parent previous -> ((tail=YuE/\Yl u parent 216=Word(n2w 0)) \/tail=YJJ) ->Ycx u bs tx msg fence first[(parent,previous)] ->YcG u parent previous ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->Yf7b u parent bs pl rows n bo arr tx log builder msg fence first ->evaluate(Seq Ydt tail,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Cases Cu Pu Logs Fu Site Arm Ok.
destruct(Yqn Ydt tail _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf7c u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&New&St&Fields&_).
assert(Ic:YeN c parent previous bs pl rows n bo arr tx log builder msg fence first)by exact(conj St(proj2 New)).
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YB3;cbn in Hit|- *;tauto. }
pose proof(Yh7o u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
destruct Cases as[(-> &Zero)| ->].
- assert(ZeroC:Yl c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YB3;cbn;tauto);exact Zero).
destruct(Yh7N bs pl rows n bo arr tx log builder msg fence first c v YuE parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)as(_&Same).
now rewrite Same.
- pose proof(creation_result_slots c v parent previous o(YI _ _ _ _ Succ Mu)Fr St Low Gap Bc Tail Ok)as Slots.
unfold spendable,Ybw in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End QcSb.
Module QcSc.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qgl QT Qgx QgH Qcs QaV QQ Qac Qb4 QJ Qab Qlj QcPo QtD QcG QN QAF QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiNX {F}(s t:state 64 F)p:mapped s ->w2n p<scratchStart ->evaluate(Yyh,s)=(None,t) ->Ycs s ->memory t p=memory s p.
Proof.
intros Ms Below Run(ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
exact(proj2(Yvn en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)p Below).
Qed.
Theorem YiNY {F}(ep t:state 64 F)p lower:mapped ep ->w2n p<scratchStart ->evaluate(Ygx,ep)=(None,t) ->lower<=clock t -> (forall en r z,reached Ygx ep finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yj en=Yj ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->memory z p=memory en p/\Ycs z) ->memory t p=memory ep p.
Proof.
intros M Below Arm Cut Body.
destruct(YbN2 _ _ _ _ _ _ _ _(reached_root Ygx ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg8Y _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yj en=Yj ep)in Entry.
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(eq_trans(f_equal(fun x=>memory x p)Exit) (eq_trans(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)))(f_equal(fun x=>memory x p)Entry))).
- destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia))as(Keep&Stack).
assert(Sh:Ycs h)by(change(Ycs(Yj h));now rewrite H).
change(memory u p=memory ep p).
exact(eq_trans(f_equal(fun x=>memory x p)End) (eq_trans(YiNX h last p(path_mapped _ _ _ _ M Caught)Below Hand Sh) (eq_trans(f_equal(fun x=>memory x p)H)(eq_trans Keep(f_equal(fun x=>memory x p)Entry))))).
Qed.
End QcSc.
Module QcSd.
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
Import QcD QQf QbFc Qvo QaE Qab QcF QpP Qd3 QcKZ QcLK Qey QgR Qau Qat.
Open Scope N_scope.
Import ListNotations.
Lemma YiNZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first frames byte:Yj1 s bs pl rows n bo arr tx log builder msg fence first -> (forall ws item,Yay s ws item ->forall c k,YV item c k ->YU log YP c k) -> (Ycx s bs tx msg fence first frames ->Yi0n s msg frames) -> (byte=84 ->Ycx s bs tx msg fence first frames) -> (byte=85 ->exists floor kb address lo,w2n log<=lo/\ (exists inner,YbN s bs pl rows n bo arr tx floor log kb address builder msg fence first lo inner/\ (forall q,List.In q inner ->lo<=w2n(Yo q)) /\ write_guard s bs tx msg fence first frames address inner/\ forall ws item,Yay s ws item ->forall r,List.In r inner ->forall b len c k,YV item b len ->YV r c k ->lo<w2n b+len ->YU b len c k)) ->YiI3 bs pl rows n bo arr tx log builder msg fence first s frames byte.
Proof.
intros Head Before High Read Write.
pose proof Head as(ws&item&Gaps&_&Cache&_).
right;split;intro Byte.
- split;[exact Head|].
pose proof(High(Read Byte))as GapHigh.
destruct(Read Byte)as(owns& (hp&old&fresh&warm&_&_&_&_&TF&FM&_) &Above).
intros h w q Witness b len c k(p&r&I&Rel)Seg.
pose proof(proj2(Above p r I b len Rel))as Gap.
pose proof(cache_transfer(Yj s)s h w q eq_refl eq_refl eq_refl Witness)as W.
destruct W as(K& (_&Sl) &_&_&B&V&Str&T).
pose proof Cache as(top&_&_&_&_&K' & (_&Sl') &_&_&B' &V' &Str' &T').
rewrite K in K';injection K' as<-.
assert(E:q=item).
{ refine(Yba s h top q item(conj B(conj V(conj Str(YL9 _ _ _ _ _ _ T)))) (conj B'(conj V'(conj Str'(YL9 _ _ _ _ _ _ T'))))_).
congruence. }
subst q;destruct(proj2(proj2(Gaps c k Seg)))as[New|Old].
+exact(GapHigh w item Cache p r I b len Rel c k Seg New).
+right;lia.
- split;[|exact High].
split;[exact Head|].
destruct(Write Byte)as(floor&kb&address&lo&Low&inner&Rows&Registered&OK&Clear).
exists ws,item,kb;split;[exact Cache|split].
+exact(Before ws item Cache).
+exists floor,address,lo,inner;split;[exact OK|split;[exact Rows|]].
intros r I b len c k Seg S.
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
pose proof(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(YtX s hp r c k Ready S).
pose proof(Registered r I).
destruct(N.le_gt_cases(w2n b+len)lo)as[Below|Above];[left;lia|].
exact(Clear ws item Cache r I b len c k Seg S Above).
Qed.
    End QcSd.
Module QWi.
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
Import QcD Qas QPU QzU Qvo QbRL Qyg QaE Qb50 QpP Qd3 QcKZ Q2W QcSd QcLL Qey Qmi QaJ Qau Qat Qae.
Open Scope N_scope.
Import ListNotations.
    Definition YiNa {F}(s:state 64 F)prior(region:word 64->N->Prop):=forall hp q,Yn s hp ->Ybl s hp q ->YgF prior(Yo q) ->Yau region q.
Definition YiNb {F}(s:state 64 F) (frames:list(word 64*word 64))bs tx msg fence first lo b len:= (Ycx s bs tx msg fence first frames/\exists p r,List.In(p,r)frames/\YeY s p b len) \/ (lo<w2n b+len/\exists ws item,Yay s ws item/\YV item b len).
Lemma Y7F {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo prior:YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH lo prior ->exists inner,YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner/\ (forall q,List.In q inner ->YgF prior(Yo q)).
Proof.
intros(rn&all&N&Cap&Dir&T&Rt&O&Ext&Cv)Floor.
destruct(Yg6K prior all)as(L&Spec).
exists L;split.
- exists prior;split;[|exact Floor].
exists rn;refine(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj _ _))))))).
+intros hp old fresh warm Lay;destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
split.
*refine(YxY s hp _ _ _ _ Gr);intros r J;apply in_app_or in J;apply in_or_app.
destruct J as[J|J];[left;exact(proj1(proj1(Spec r)J))|now right].
*intros r q J;exact(Ne r q(proj1(proj1(Spec r)J))).
+intros p R;destruct(Cv p R)as(q&J&Eq);exists q;split;[apply Spec;now rewrite Eq|exact Eq].
- intros r J;exact(proj2(proj1(Spec r)J)).
Qed.
Theorem YiNc {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf msg fence first byte:Yj1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall ws item,Yay s ws item ->forall c k,YV item c k ->YU log YP c k) -> (Ycx s bs tx msg fence first frames ->Yi0n s msg frames) -> (byte=84 ->Ycx s bs tx msg fence first frames) -> (byte=85 ->exists address lo prior,w2n log<=lo/\ YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\YUH lo prior/\ YiNa s prior(YiNb s frames bs tx msg fence first lo)) ->YiI3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s frames byte.
Proof.
intros Owner Loc High Read Write.
refine(YiNZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owner Loc High Read _).
intro Byte;destruct(Write Byte)as(address&lo&prior&Low&Live&Floor&Gap).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner&Rows&Reg).
exists first,(n2w 0),address,lo;split;[exact Low|].
exists inner;split;[exact Rows|split;[intros q I;exact(Floor _(Reg q I))|]].
pose proof Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
assert(Clear:forall q,List.In q inner ->Yau(YiNb s frames bs tx msg fence first lo)q).
{ intros q I;exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)). }
split.
- intro R.
intros p r I base len Rel q Hit b k c m(-> & ->)Seg.
apply(Clear q Hit base len c m);[left;split;[exact R|exists p,r;auto]|exact Seg].
- intros ws item Cache r I b len c k Seg S Above.
apply(Clear r I b len c k);[right;split;[exact Above|exists ws,item;auto]|exact S].
Qed.
Lemma YiNd {F}(s:state 64 F) (frames:list(word 64*word 64))bs pl rows n bo arr tx log buf address msg fence first lo prior:YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH lo prior ->Ycx s bs tx msg fence first frames ->YiNa s prior(YiNb s frames bs tx msg fence first lo) ->YNh s frames bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Live Floor R Gap.
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior Live Floor)as(inner&Rows&Reg).
refine(Yi3N s frames bs pl rows n bo arr tx log buf address msg fence first lo inner Rows _).
destruct Rows as(_& (_&_&_&_&_& (hp&o&f&a&Lay) &_&Ext&_) &_).
destruct(Ext hp o f a Lay)as(Group&_).
intros q I b len c k Rel Seg.
exact(Gap hp q(proj1 Lay)(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))(Reg q I)b len c k(or_introl(conj R Rel))Seg).
Qed.
End QWi.
Module QfJ.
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
Import QcD QyT QbZ Qas QZ QzU Qa3 QbJ QaE Qbp QaP Qb50 QoY Qab Qaj QpP Qd3 Qn6 QWi Qey Qmi Qpl QaJ Qau Qat Qae QgQ Qmj.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst.
Section StorageHead.
Context {F:Type}(start head:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
  Definition YiNe(s:state 64 F)frames lo b len:= (Ycx s bs tx msg fence first frames/\exists p r,List.In(p,r)frames/\YcF s p b len) \/ (lo<w2n b+len/\exists ws item,Yay s ws item/\YV item b len).
Definition Y3R(s:state 64 F) (frames:list(word 64*word 64)):=forall ws item,Yay s ws item ->forall p r,List.In(p,r)frames ->forall base len,YcF s p base len ->forall d size,YV item d size ->w2n msg+176<=w2n d ->YU base len d size.
Definition Yf9(s:state 64 F)frames:=Yj1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall ws item,Yay s ws item ->forall c k,YV item c k ->YU log YP c k) /\ (Ycx s bs tx msg fence first frames ->Y3R s frames) /\ exists address lo prior,w2n tx<=lo/\ YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\YUH lo prior/\ YiNa s prior(YiNe s frames lo).
Lemma Yf0 x y frames:Yj y=Yj x ->Yf9 x frames ->Yf9 y frames.
Proof.
intros E((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&State&Floor&Gap).
assert(Mem:memory y=memory x)by exact(f_equal(@memory _ _)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals _ _)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs _ _)E).
assert(B:be y=be x)by exact(f_equal(@be _ _)E).
assert(MG:Yx y=Yx x)by(unfold Yx;now rewrite Mem,Gl).
pose proof(fun w q H=>Ypm y x w q H(eq_sym MG)(eq_sym Dom)(eq_sym B))as Back.
pose proof(Yib y x bs tx msg fence first frames(eq_sym Mem)(eq_sym Gl)(eq_sym Dom)(eq_sym B))as R.
assert(Rel:forall p b len,YcF y p b len ->YcF x p b len).
{ unfold YcF,YeY,Yl;now rewrite Mem. }
split.
{ exists ws,item;refine(conj Gaps(conj(Ypg _ _ _ _ E Place)(conj(Ypm _ _ _ _ Cache MG Dom B)_))).
exact(Ya0 x y bs tx msg fence first E _ Tables). }
split;[intros w q H;exact(Loc w q(Back w q H))|split].
{ intros C w q H p r I b len L;exact(High(R C)w q(Back w q H)p r I b len(Rel p b len L)). }
exists address,lo,prior;refine((conj Low(conj(YLw x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E State)(conj Floor _)))).
intros h q H Ready Reg b len c k Watch Seg.
assert(Hs:Yn x h)by(unfold Yn;rewrite<-(f_equal(@globals _ _)E:globals y=globals x);exact H).
assert(Rs:Ybl x h q).
{ destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt y x h h _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl); [symmetry;exact(f_equal(@memaddrs _ _)E)|symmetry;exact(f_equal(@be _ _)E)|intros;now rewrite Mem]. }
apply(Gap h q Hs Rs Reg b len c k);[|exact Seg].
destruct Watch as[(C&p&r&I&L)|(Above&w&it&K&S)].
- left;split;[exact(R C)|exists p,r;exact(conj I(Rel p b len L))].
- right;split;[exact Above|exists w,it;exact(conj(Back w it K)S)].
Qed.
Theorem YiNf:w2n log<=w2n tx -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->live_history Live head x ->forall ev rec tail,YaC x ev rec tail ->Yf9 x((ev,rec)::tail)) ->YiMC start head lower bs tx msg fence first Live pl rows n bo arr log buf/\ YiI4 start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros LogTx Heads;split.
- intros x y j Past On Run Next L H Ly Cut Work Bank Full Stack Owner Order(_&R)Logs Clean child rec parent prev rest Chain Fp Above Startup Obs P count N Positive.
assert(Time:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(Heads x Past On Time L H child rec _ Chain)as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
pose proof(R child rec _ Chain)as All.
refine(YiNd x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor _ _).
+refine(YfHW _ _ _ _ _ _ _ _ All _);intros p I;now right.
+intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]].
- intros x Past On Time L H Keys Targets a u byte E Visit Fetch Call Low ev rec tail Chain Route.
destruct(Yf0 x a _ E(Heads x Past On Time L H ev rec tail Chain))as(Owner&Loc&High&Write).
refine(YiNc a _ bs pl rows n bo arr tx log buf msg fence first byte Owner Loc _ _ _).
+intros R w i C p r I b len Rel;exact(High R w i C p r I b len(or_introl Rel)).
+intro Byte;destruct Route as[(_&R)|(Wrong&_)];[exact R|lia].
+intros _;destruct Write as(address&lo&prior&BelowPrior&State&Floor&Gap).
exists address,lo,prior;refine(conj(N.le_trans _ _ _ LogTx BelowPrior)(conj State(conj Floor _))).
intros hp q Hp Ready Reg b len c k Watch Seg;apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(Rsv&p&r&I&Rel)|Cache];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]].
Qed.
End StorageHead.
End QfJ.
Module QcSe.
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
Import QcD QnY Qe5 Qas QZ QDW Qwr QzU QaE QnT Qx7 QcF QfJ Qey Qpl Qbh QaJ Qat Qby Qmj.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Theorem YiNg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp stop:Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->table_heap_frame s t hp stop ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcF t p b len -> (Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcF s u b len) \/w2n hp<=w2n b) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t next.
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)Frame Ws J L C Before After Step.
pose proof Frame as[Ptr Top Al(Mono&Max)Bs Ts Dom Byte Words].
pose proof Cache as(h&H&_&_&BaseWs&W).
pose proof(Ydo s hp h Ptr H)as Same;subst h.
pose proof(Yl7 s hp ws item BaseWs W)as Fit.
assert(Live:Yay t ws item).
{ exists stop;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(Yjd s t hp stop ws item W Mono Ws Dom Byte).
intros b len a Seg(_&End);apply Words;specialize(Fit b len Seg);lia. }
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(YuI s t _ _ _ _ _ _ hp stop Tables Frame)))).
destruct Place as(l&u&Min&P).
pose proof P as(tab&b&k&v&c&S&Bound&_).
pose proof W as(_& (_&Slot) &_&Span&_).
unfold Yl in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yr7 s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit(Yo item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k(or_intror Seg));lia. }
exists address,lo,prior;split;[exact Low|split].
{ exact(Yes1 s t hp stop bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior R Frame J L C Before After). }
split;[exact Fl|].
intros h r Ht Rt Registered b len c k Alloc Seg.
destruct R as(rn&rows0&_&_&_&_& (p&old&fresh&warm&Lay) &_&Ext&Cover).
pose proof(Ydo s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YE6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq&_).
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcE s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:Ybl t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s t hp stop _ _ _(table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A(_&End);apply Words;destruct(Bounds d m A)as(_&_&Bound);lia. }
assert(q=r)by exact(Yba t stop h q r Ready Rt Eq);subst q.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcSe.
Module Qux.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qfa Qhr QbWA Qag QaE QnT Qfx QJ QfJ QcSe Qey QG QbbI Qgp Qhh QeY QdM QaF QbJ QQ Qbu Qbc Qb4 Qct QN Q8y Qa2 Qih Qae QBh Qfp Qmj QcKu Qm4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.
Local Opaque Yyl YcN.
  Definition YnF(s:S) (frames:list(word 64*word 64))b len:=exists p r,List.In(p,r)frames/\YcF s p b len.
Lemma YiNh s ev rec tail:YaC s ev rec tail ->YPU s(YnF s((ev,rec)::tail)).
Proof.
intros(E&R&Chain)e top rest(E' &R' &Other).
rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(YmQ s ev rec _ Chain _ Other)as Eq;injection Eq as<-.
intros p r I b len Item;exists p,r;auto.
Qed.
Lemma YiNi(s t:S)ev rec tail root stack:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ya9 t ev rec ->Yeu s t ev rec ->YaC t ev rec tail.
Proof.
intros(_&_&Chain)N(E&R&_)Obs.
exact(conj E(conj R(YqU s t ev rec _ _ Chain(proj1(Yra _ _ _ _ _ N))Obs))).
Qed.
Theorem YiNj input ctxt s0 k(a out:S)root stack ev rec tail(op:word 8)l bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Ye6 a op ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YaC a ev rec tail ->Yu7 a ->Yf9 bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first out((ev,rec)::tail).
Proof.
intros D start Site Price Fetch M N Live Call Before After R Chain Ord Old.
pose proof R as(_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&_&_).
pose proof(YcS a ev rec Sx)as Low.
destruct(Yi2J input ctxt s0 k a out root stack ev rec tail op hp l _ D Site Price Fetch M N Live Hp Hi Chain Call(conj(YiNh a ev rec tail Chain)Ord))as(Xu&Obs&Back&_).
pose proof(YiNi a out ev rec tail root stack Chain N(proj1(proj1 Xu))Obs)as Cu.
destruct(YH0 a out ev rec hp op Price Fetch M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&K&W).
pose proof(YgKU a out ev rec op M Fe(proj1 Sx)Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YiNg a out bs pl rows n bo arr tx log buf msg fence first _ _ hp hp Old _ _(J QnT.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After _).
- constructor;[exact Hp|unfold Yn;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Call).
- intros _ p r I b len Seg;left;exact(conj R(Back ev rec tail Cu p r I b len Seg)).
Qed.
End Qux.
Module QfI.
Import Qkz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkN Q8h Qas Qgp Qj5 Qhh QdM QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG Qah Qcj QaE Qbp QaP QQ QaH Qbu Qb7 Qac Qhb QCW Qai Qay Qb4 QoY QlP QJ Qab Qaj QpP QcKu Qn6 Q5b Qm4 Qk4 QIa QfJ Qux Qb0 QY QN QG Qao Qa2.
Import QgQ QoK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Protected.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition Yim(x:state 64 F) :=forall ev rec tail,YaC x ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first x((ev,rec)::tail).
Definition YsA(x:state 64 F) :=Yv2 start x/\YtB x msg/\Ytn x bs tx msg fence first/\Yu7 x/\ Yim x.
End Protected.
  Lemma YiNk(start x a u y:S)root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first:Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x ->nested_frames root stack((ev,rec)::tail) ->spill_chain x ev rec((ev,rec)::tail) ->launch_chain start x root rec stack ->xinv ev rec tail l u ->Yeu a u ev rec ->Yf9 bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) ->Yim bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Entry End Time Nest Spill Launch Xu Obs Su.
pose proof(YfR u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)as Xy.
assert(O:Yeu x y ev rec).
{ intros addr A;rewrite(f_equal(@memory 64 _)End:memory y=memory u),<- (f_equal(@memory 64 _)Entry:memory a=memory x);exact(Obs addr A). }
pose proof(proj1(proj1 Xy))as(Ey&Cy&_).
destruct(YZa start x y root stack ev rec tail Nest Spill Launch Time O)as(Sp&_).
intros e r rest(E' &R' &C').
unfold YF in Ey;rewrite Ey in E';injection E' as<-;rewrite Cy in R';injection R' as<-.
pose proof(YmQ y ev rec _ Sp _ C')as Eq;injection Eq as<-.
exact(Yf0 bs pl rows n bo arr tx log buf msg fence first u y _ End Su).
Qed.
Theorem YiNl input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x ->Ye6 a op ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsA start bs pl rows n bo arr tx log buf msg fence first x ->Yim bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Price Fetch Call Before After(Full&Old&Owned&Order&Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l&X) &_).
assert(Ca:YaC a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaC;rewrite G;exact(conj E(conj Cur(Yhj x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(YfR x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Ygt start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yib x a bs tx msg fence first _(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
pose proof(YiNj input ctxt s0 k a u root stack ev rec tail op l bs pl rows n bo arr tx log buf msg fence first D Site Price Fetch Ma Nest Xa Call Before After Ra Ca(YEJ x a Entry Order) (Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)))as Su.
destruct(YDa x a bs tx msg fence first Entry Owned)as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&_).
pose proof(YEJ x a Entry Order)as Ord.
pose proof(fun Q=>Yi2J input ctxt s0 k a u root stack ev rec tail op hp l Q D Site Price Fetch Ma Nest Xa Hp Hi Ca Call)as Step.
destruct(Step(Yi2C msg)(conj(YzZ x a msg Entry Old)Ord))as(Xu&Obs&_).
exact(YiNk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End Time Nest Spill Launch Xu Obs Su).
Qed.
Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YsA start bs pl rows n bo arr tx log buf msg fence first.
Definition YiNm(Live:S->Prop):=forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->payment_packet start bs tx msg fence first x.
Definition YiNn(Live:S->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x -> (YbS(dec_clock x)y j ->Yim bs pl rows n bo arr tx log buf msg fence first y) /\ (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u -> ~Ye6 a op ->Yim bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
Theorem Y0x input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (lower<=clock head ->YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head)) ->YiNm start head lower bs tx msg fence first Live ->YiNn start head lower bs pl rows n bo arr tx log buf msg fence first Live ->forall z,live_history Live head z ->Yam Yap z=true ->lower<=clock z ->Yim bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros D start At Before After Seed Packets Steps z History On Time.
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(proj2(proj2(proj2(proj2(Seed Time))))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qb7.Yfo x Enabled)as(w&Guard&NZ&Cl).
destruct(Packets x Previous Enabled ltac:(lia))as(Full&Stack&Owner&Order).
assert(Old:YsA start bs pl rows n bo arr tx log buf msg fence first x)by exact(conj Full(conj Stack(conj Owner(conj Order(IH Enabled ltac:(lia)))))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(Yaz YA YR(dec_clock x))as(j&W).
destruct(Steps x y j Past Enabled Run On Time W Lx Previous(Ly On)Old)as(Clean&Other).
destruct(classic(YbS(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(Ym9 _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(Yk6 _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(classic(Ye6 a op))as[Price|Rest].
+exact(YiNl input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia)Price Fetch Call Before After Old).
+exact(Other pc u op NC Pc Site Fetch Call End Rest).
Qed.
Theorem YiNo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (lower<=clock head ->YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head)) ->YiNm start head lower bs tx msg fence first Live ->YiNn start head lower bs pl rows n bo arr tx log buf msg fence first Live ->YiMC start head lower bs tx msg fence first Live pl rows n bo arr log buf/\ YiI4 start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At Before After Seed Packets Steps.
apply(YiNf start head lower bs pl rows n bo arr tx log buf msg fence first Live);[lia|].
intros z _ On Time _ History.
exact(Y0x input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D At Before After Seed Packets Steps z History On Time).
Qed.
Theorem YiNp input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->cut<=clock head+1 ->Yoy head ->Y4h head ->YJF head -> (Yoy(Ydf head) ->YJF head ->forall ev rec tail,YaC(Ydf head)ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first(Ydf head) ((ev,rec)::tail)) ->YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head).
Proof.
intros D start At U P Low Root RootPlace Seed Head.
pose proof(YfEf start(Ydf head)Root(Ydzd input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
specialize(Head Root Seed).
split;[|split;[exact(Yi24 head msg Root Seed)|]].
2:{ split;[|exact(conj(Yi26 head Root Seed)Head)].
destruct Bank as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Head ev rec tail(conj E(conj Cur Spill)))as((ws&item&_&_&_&Tables) &_).
exact(Yi2K head bs tx msg fence first _ Root Seed Tables). }
refine(YfRg start(Ydf head)Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e&r&tail&root&stack&Exec&_).
pose proof(proj1 Exec)as(A&C&_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;rewrite Cur in C;injection C as<-.
destruct(Seed ev rec Ev Cur)as(l&Packet&Place&Slot&_).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
Qed.
End QfI.
Module Qn9.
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
Import alignment.
Import SourceSemantics.
Import extra.
Import Qas Qkk QaJ Qnc Qau Qat Qa9.
Open Scope N_scope.
  Definition Yo7(hp:word 64)item post:=forall b len,88<=w2n b ->16<=len ->w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->forall c k,YV post c k ->YU b len c k.
Lemma YKA {F}(s:state 64 F)hp r c k:Ybl s hp r ->YV r c k ->w2n(Yo r)<=w2n c/\24<=k/\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YSc s hp r c k Row Seg)as B.
destruct Row as(Base&_&Wide& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YV,YIi,Yr5 in Seg;unfold sourceBase in Base;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde,Qat.table_stride in*;nia.
Qed.
End Qn9.
Module QcSf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QaD Qml QcD QnY Qb55 QbZ Qup Qbbm Qas QZ Qdz Qag QQ Qd3 Qn9 QfJ QN Qau Qat Qo3 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YiNq {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:mapped x ->w2n bs+80<=w2n log ->88<=w2n log ->evaluate(epilogue_call,x)=(None,y) ->Yk4 x y ->YLa x y log ->Ycb x y bs tx msg fence first ->Yf9 bs pl rows n bo arr tx log buf msg fence first x frames ->Yj1 y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ exists ws item,Yay x ws item/\Yay y ws item.
Proof.
intros M Before Low Run(_&_&Dom&Mono)Pass Preserve((ws&item&Gaps&Placed&Live&Rt) &_&_&address&lo&prior&Lower&Rx&Floor&Gap).
pose proof Rt as(_&_&_&_&_&_&_&BT&_).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=YnU ws item bs pl rows n bo arr tx log builder fence first).
pose proof Live as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Id&End&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len,(b=early/\len=span) \/YoH ws item b len ->forall a,YD b len a ->memory y a=memory x a).
{ intros b len O.
refine(proj1(YgWT x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _)).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
pose proof(proj1(YKA x top r c k Ready Seg))as Above.
pose proof(Floor _ Registered)as Bottom.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+left;unfold early,span;change(w2n(n2w 88:word 64))with 88;lia.
+left;lia.
+destruct(N.le_gt_cases(w2n b+len)lo)as[Small|Large];[left;lia|].
apply(Gap top r P Ready Registered b len c k);[right;split;[exact Large|exists ws,item;auto]|exact Seg]. }
pose proof(Preserve owns Rt)as Next.
assert(New:Yay y ws item).
{ pose proof Next as(stop&os&fs&wm&Ptr&Align&Bound&_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(Yjd x y hp stop ws item Cache Grow _ Dom Byte _).
+exact(Yao _ _(proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
+intros b len a S;exact(Replay b len(or_intror S)a). }
split;[|exists ws,item;auto].
exists ws,item;refine(conj Gaps(conj _(conj New Next))).
exists l,u;split;[exact Min|].
apply(Yr7 x y ws bs l u(Yo item)Forest Id Earlier).
intros a A B;apply(Replay early span(or_introl(conj eq_refl eq_refl))).
unfold YD,span,early;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcSf.
Module QcSg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import lemmas.
Import list.
Import extra.
Import QcD QnY Qag Qlx QQF QQ Qzh Qab Qd3 Qm2 QN Qdu Qae QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiNr {F}(s t last:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped s ->evaluate(YoO,s)=(None,t) ->Yj last=Yj t ->Yj1 s bs pl rows n bo arr tx log builder msg fence first ->Yj1 last bs pl rows n bo arr tx log builder msg fence first/\ Ycb s last bs tx msg fence first/\ exists ws item,Yay s ws item/\Yay last ws item.
Proof.
intros M Run E(ws&item&Gap&Placed&Live&Tables).
pose proof(eq_trans(f_equal(@memory 64 F)E)(YO6 s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k Ynv \/k=strlit "ws" ->FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals 64 F)E:globals last=globals t).
refine(Yao k(fun _=>false)_(YoO,s)(proj1 M)_ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)YoO=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Dom:memaddrs last=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)E)D).
assert(Byte:be last=be s)by exact(eq_trans(f_equal(@be 64 F)E)B).
pose proof Live as(h&H&A&Cap&Low&Cache).
assert(Ptr:Yn last h)by(unfold Yn;rewrite Key by(cbn;tauto);exact H).
assert(New:Yay last ws item).
{ exists h;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
refine(YA4 s last h h ws item Cache(N.le_refl _)Dom Byte(Key _(or_intror eq_refl))_).
intros;now rewrite Mem. }
assert(Pass:Ycb s last bs tx msg fence first).
{ intros owns RT.
refine(YHm s last bs tx msg fence first h h _ RT H Ptr A(conj(N.le_refl _)Cap) (Key(strlit "bs")ltac:(cbn;tauto)) (Key(strlit "ts")ltac:(cbn;tauto))Dom Byte _).
intros;now rewrite Mem.
}
split;[|split;[exact Pass|exists ws,item;auto]].
exists ws,item;refine(conj Gap(conj _(conj New _))).
- destruct Placed as(lo&hi&L&Forest).
destruct Cache as(_& (_&Slot) &_&Older&_).
exists lo,hi;split;[exact L|].
refine(Yr7 s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
- exact(Pass _ Tables).
Qed.
End QcSg.
Module QcSh.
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
Import QfL QbZ Qup Qas Qdv QUD QBm Qa3 Qbp QaP QQ QaH QJ Qab Qb9T QgQ QfI QfJ Qm2 QN Qcp Qdz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiNs {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->YbW bs tx log bo arr floor ->Yav x ->Yf9 bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(Qdz.epilogue_call,x)=(None,ep) ->Yav ep/\Yk4 x ep/\Ycb x ep bs tx msg fence first.
Proof.
intros M Bounds Links H Run.
destruct(Y9Y x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(conj(Ycc x ep Eq Links)(conj(Ynq x ep Eq) (Ya0 x ep _ _ _ _ _ Eq))). }
destruct H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
destruct(YNj e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Fe Links)Bounds(Y8G x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W)as(_&End&High&Move&_).
split;[exact(Ycc last ep Fl End)|].
split.
- exact(YpL x e ep(Ynq x e Fe)(YpL e last ep High(Ynq last ep Fl))).
- exact(Yfr x e ep _ _ _ _ _(Ya0 x e _ _ _ _ _ Fe) (Yfr e last ep _ _ _ _ _ Move(Ya0 last ep _ _ _ _ _ Fl))).
Qed.
End QcSh.
Module QcSi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qb90 QZn Qbm Q0I Qb5 Qas Qmu QeX Q78 Qdq QZ QT QU Qb3 Qaa Qc2 Qb54 QQ QBC QbO QcG QcHJ Qb9B Qb43 QqA QaJ Qau Qat QhP QaT Qae Qa9 QbE Qa0 QcU Qb4U.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem YiNt(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf1P s dst key ->Yl s tx(record_offset spec)=Word dst ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yo row=dst/\YaT t hp row) /\ registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf1S s t bs tx msg fence first spec dst key value ret owns BsO TxO FenceO M Runtime Tin Supported D Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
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
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
destruct(Yf1Q s dst key hp item Supported H ltac:(congruence)RR)as(Rdy&JK).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo front)(map Yo post)(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(YesA s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&_&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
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
split.
{ exists top,new;split;[exact P|split;[change(Yo item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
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
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf1k s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yl in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yo item))in Same;congruence.
+unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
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
Lemma YiNu {F}(en fin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64) (owns:word 64->N->Prop)tab key rv: (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped en ->YbK en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) -> (exists off,List.In off[16;32;48;64] /\Yl en tx off=Word tab) ->undo_key en tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (exists old,Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YbK fin bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Proof.
intros Cover M Init(off&I&Slot)Undo T K[Delete|(old&V&Put)];destruct(YY2 off I)as(spec&Tin&Mut&Eq);rewrite<-Eq in Slot.
- destruct(Yhon en fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns spec tab rv(fun b len B=>Cover b len(or_introl B)) (proj1 Init)(proj2 Init)Tin Mut Slot M T Delete)as(G&C&_);[|exact(conj G C)].
intros _ hp row H((_&Field) &_)Ready.
exact(proj2(proj1(Yf1O en tab key hp row Undo H ltac:(congruence)Ready))).
- exact(proj1(proj2(YiNt false en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec tab key old rv owns Cover M Init Tin Mut(Yf1R en tab key Undo)Slot T K V Put))).
Qed.
End QcSi.
Module QcSj.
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
Import QaD QfL Qb55 Qup QZn Qas QZ QU QDW QzU Qx2 QnT QeR QQ Qb50 Qab QPi QN Qat Qae Qcp QT QbZ QaE Qb9R QcSi QcG QkS Qb3 Qby Qyg Qk3 QaT Qb51.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>YbK x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Let Cat:=fun x:state 64 F=>YnC x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet).
Definition YiNv(w:state 64 F)prior:=forall count en fin tab key old rv items r,FLOOKUP(globals w)journal_key=Some(ValWord count) ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->YgF prior tab ->Yv0 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items ->List.In r items ->Yo r=tab ->undo_key en tab key ->mapped en ->Reg en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->Cat fin.
Theorem YiNw(w u:state 64 F)address prior wv:let builder:=BuilderKeyBuffer buf in(forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->mapped w ->Yav w ->Reg w ->YsC w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->eval w journal_guard=Some(ValWord wv) ->wv<>n2w 0 ->evaluate(journal_body,dec_clock w)=(None,u) ->YiNv w prior ->Reg u.
Proof.
intros builder Cover Room Mw Links Init LiveW Guard Nz B Inner.
pose proof LiveW as(count&Lw&Count&CapW& (hp&outer&members&_&_&_& (_&_&_&_&_&_&Jl&_) &_) &Targets& (h&os&fs&ws&Lay) &_&Ext&Cv).
destruct(Yapn w wv Guard Nz)as(snap&m&_&Found&Pos).
rewrite Count in Found;injection Found as<-.
destruct(YeJr(dec_clock w)u log count(proj1 Mw)Jl Count ltac:(lia)B)as(en&fin&rv&T&K&FrEn&FrU&Branch).
assert(Lt:w2n(count-n2w 1)%w<w2n count)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n count);lia);change(w2n count-1<w2n count);lia).
destruct(Targets _ Lt)as(tab&key&old&Tab&Key&Val0&Known).
change(FLOOKUP(locals en)(strlit "t")=Some(Val(Yl w(YhU log(count-n2w 1)%w)0)))in T.
change(FLOOKUP(locals en)(strlit "key")=Some(Val(Yl w(YhU log(count-n2w 1)%w)8)))in K.
rewrite Tab in T;rewrite Key in K.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite FrEn;exact Mw).
pose proof Lay as(H&Al&Lim&_).
assert(Floor:YUH(w2n(n2w 0:word 64)+96)prior).
{ intros p R;destruct(Cv p R)as(q&Iq& <-).
destruct(YE6 w bs pl rows n bo arr tx log builder msg fence first Lw q Ext Iq h os fs ws Lay)as((Low&_) &_).
change(0+96<=w2n(Yo q));unfold sourceBase in Low;lia. }
pose proof(Yf22 w bs pl rows n bo arr tx log buf buf buf msg fence first 0(n2w 0) (n2w 0)address w en count prior tab key LiveW Floor Count Lt Tab Key Known FrEn)as Target.
assert(Mem:memory en=memory w)by exact(f_equal(@memory _ _)FrEn).
assert(Dom:memaddrs en=memaddrs w)by exact(f_equal(@memaddrs _ _)FrEn).
assert(Byte:be en=be w)by exact(f_equal(@be _ _)FrEn).
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)FrEn).
assert(P:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H).
assert(Bs:FLOOKUP(globals en)(strlit "bs")=FLOOKUP(globals w)(strlit "bs"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals en)(strlit "ts")=FLOOKUP(globals w)(strlit "ts"))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(ExtEn:Yv0 en bs pl rows n bo arr tx log builder msg fence first Lw).
{ intros top oldRows fresh warm E.
pose proof E as(Top&Alt&Max&_).
assert(Eq:top=h)by(unfold Yn in Top,P;rewrite P in Top;injection Top as ->;reflexivity).
subst top.
destruct(Ext h oldRows fresh warm(Ysg en w bs pl rows n bo arr tx log builder msg fence first h h oldRows fresh warm E H Al(conj(N.le_refl _)Lim)(eq_sym Bs)(eq_sym Ts)(eq_sym Dom)(eq_sym Byte)ltac:(intros;now rewrite Mem)))as(G&Ne).
exact(conj(YesD w en _ _ _ Mem Dom Byte G)Ne). }
assert(RegEn:Reg en).
{ refine(YhJ w en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _ h h Mw Init(Cover _ _(or_intror(conj eq_refl eq_refl)))Room _ _ _).
- constructor;[exact H|exact P|exact Al|exact(conj(N.le_refl _)Lim)|exact Bs|exact Ts|exact Dom|exact Byte|intros;now rewrite Mem].
- rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
apply(YgR fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FrU).
destruct Target as(h0&row&Hp&Addr&Row&Zone&Which).
assert(Undo:undo_key en tab key)by(exists h0,row;auto).
assert(Write:evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))).
{ destruct Branch as[(_&Ev)|(_&Ev&Value)];[now left|right;split;[|exact Ev]].
unfold Ya;rewrite Value;change(Yl(dec_clock w))with(Yl w);now rewrite Val0. }
destruct Which as[Slot|(Registered&_)].
- refine(YiNu en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns tab key rv Cover Men RegEn Slot Undo T K _).
destruct Write as[Del|Put];[now left|right;now exists old].
- destruct(Cv tab Registered)as(r&Ir&E).
split.
+pose proof(Yf2Z w u bs pl rows n bo arr tx log buf address msg fence first prior wv)as Move.
exact(Ya0 u fin bs tx msg fence first(eq_sym FrU)owns(proj1(proj2(Move Mw Links LiveW Guard Nz B))owns(proj1 Init))).
+exact(Inner count en fin tab key old rv Lw r Count FrEn Registered ExtEn Ir E Undo Men RegEn T K Write).
Qed.
Import Qb9T QBm QUD Qdv Qd0 QjJ.
Theorem YiNx(en last:state 64 F)address prior:let builder:=BuilderKeyBuffer buf in(forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->mapped en ->Yav en ->YbW bs tx log bo arr floor ->YsC en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->witer journal_guard journal_body en last ->Reg en -> (forall w,witer journal_guard journal_body en w ->YsC w bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YiNv w prior) ->Reg last.
Proof.
intros builder Cover Room M Links Bounds(rn&L&N&Cap&Dir&Hist&Rt&O&Ext&Cv)W Init Inner.
pose proof Bounds as(Before&After&Bo&Arr&_).
pose proof Rt as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&RegBounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(RegBounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
induction W as[|w wv r u Wi IH Guard Nz Tick B Rr].
- exact Init.
- assert(Live0:Ysf en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first).
{ exists rn,prior,L;exact(conj N(conj Cap(conj Dir(conj Hist(conj Rt(conj O(conj Ext Cv))))))). }
destruct(YNj en w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds Live0 Wi)as(Mw&Lw&_).
pose proof(Yes5 en w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Regs Before ltac:(lia)Rt O Ext Cv Wi)as Live.
assert(Rn:r=None).
{ destruct Rr as[->| ->];[reflexivity|exfalso;pose proof(YfU journal_body eq_refl _ _ _ B)as Flow;cbn in Flow;contradiction]. }
subst r.
exact(YiNw w u address prior wv Cover Room Mw Lw IH Live Guard Nz B(Inner w Wi Live)).
Qed.
Import Qdz QfJ QfL.
Definition YiNy(a ep:state 64 F) :=forall e last,Yj e=Yj a ->Yj ep=Yj last ->witer journal_guard journal_body e last ->exists address prior,YsC e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ forall w,witer journal_guard journal_body e w ->YsC w bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YiNv w prior.
Theorem YiNz(a ep:state 64 F)frames: (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->mapped a ->Yav a ->YbW bs tx log bo arr floor ->Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->YiNy a ep ->Reg a ->Reg ep.
Proof.
intros Cover Room Ma Links Bounds Head Epi Replay Init.
destruct(Y9Y a ep(proj1 Ma)Epi)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ exact(YgR a ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq Init). }
destruct(Replay e last Fe Fl W)as(address&prior&Live&Steps).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
apply(YgR last ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl).
exact(YiNx e last address prior Cover Room Me(Ycc a e Fe Links)Bounds Live W(YgR a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Init)Steps).
Qed.
End Journal.
End QcSj.
Module QcSk.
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
Import alignment.
Import QdO QaD QeK QZn Qb5 Qas Qld QiL QT Qa4 QU QeB QDW QzU Qk3 Qyg QnT QQ QBC QbLM Qab QcSj Qb9K Qb9L QTb QcG Qm5 Qs2 QjJ QaR QN Qau Qat Qae Qa9 QeX QoW QH0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
    Definition YiO0 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling:=YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcP parts records zones packet bytes/\ Y9y s hp dir parts records zones ceiling).
Theorem YiO1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes ceiling:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in mapped s ->Y7 s bs tx msg fence first base ->YiO0 s bs pl rows n bo arr tx log buf cell dir floor packet bytes ceiling ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->Yf2H s t bs tx base -> (forall hp parts records zones index,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->YaB s hp index ->YcW s hp dir parts records zones ->Y9y s hp dir parts records zones ceiling ->forall b len,YeW s hp dir parts records zones b len \/YV index b len ->forall x,YD b len x ->memory t x=memory s x) ->YnC t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros base M(h&os&fs&ws&Lay)Cat Dom Byte Accounts Index Peer Keep.
refine(YfpW s t bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _ Cat Dom Byte Index _).
intros hp parts records zones old fresh index Hp Name Ready Sep Away Block Dir Regions Tx Rows Safe(Protected&Reads).
pose proof Lay as(H&_&_&_&_&_&_&_&_&_&Bo&To&_&Group&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Ob:old=os).
{ apply(Yxk s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Yxk s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
destruct(Peer hp old fresh Hp Block Tx(YDc s hp base _ _(fun r I=>in_or_app _ _ _(or_introl I))Group))as(top&Pt&Grow&Words).
specialize(Keep hp parts records zones index Hp Name Ready Dir Reads).
exists top,parts,records,zones;split;[exact Grow|split;[apply Y7t|split]].
- refine(YqC s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow(or_introl eq_refl)Accounts _).
intros b len Seg;exact(Keep b len(or_introl Seg)).
- split;[|exact Protected].
intros b len x[(-> & ->)|[(-> & ->)|(r& [->|I] &Seg)]]Within.
+apply(Words bs 80 x);[left;unfold base;left;left;left;auto|exact Within].
+apply(Words tx 72 x);[left;unfold base;left;right;auto|exact Within].
+exact(Keep b len(or_intror Seg)x Within).
+exact(Words b len x(or_intror(ex_intro _ r(conj I Seg)))Within).
Qed.
Section Journal.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Reg:=fun x:state 64 F=>YbK x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet).
Definition YiO2(w:state 64 F)prior:=forall count en fin tab key old rv items r,FLOOKUP(globals w)journal_key=Some(ValWord count) ->Yj en=Yj(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->YgF prior tab ->Yv0 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items ->List.In r items ->Yo r=tab ->undo_key en tab key ->mapped en ->Reg en ->Ya en(strlit "t")tab ->Ya en(strlit "key")key -> (evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/ (Ya en(strlit "value")old/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->YiO0 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) (w2n tab).
Theorem YiO3 w prior: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YiO2 w prior ->YiNv bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w prior.
Proof.
intros Cover BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run.
pose proof(BoundAt count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo M Init T K Run)as Bounded.
pose proof(YeA en bs tx msg fence first _ owns(proj1 Init)Cover)as R.
pose proof R as(h&os&fs&ws&Lay).
pose proof Lay as(H&Al&Lim&_).
destruct(YE6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first items r Ext I h os fs ws Lay)as(Ready&_).
assert(Arg:Ya en(strlit "t")(Yo r))by(now rewrite Addr).
assert(Names:forall k,k=strlit "bal_accounts" \/k=Yag false ->FLOOKUP(globals fin)k=FLOOKUP(globals en)k).
{ intros k Cases;destruct Run as[Del|(_&Put)].
- exact(YbU k _(YbM k 10)(Yh guestFn_htab_del)ltac:(destruct Cases as[->| ->];vm_compute;reflexivity)en fin _(proj1 M)Del).
- exact(YbU k _(YbM k 10)(Yh guestFn_htab_set)ltac:(destruct Cases as[->| ->];vm_compute;reflexivity)en fin _(proj1 M)Put). }
assert(Inv:memaddrs fin=memaddrs en/\be fin=be en).
{ destruct Run as[Ev|(_&Ev)];destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_);auto. }
refine(YiO1 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ _ M R Bounded(proj1 Inv)(proj2 Inv)(Names _(or_introl eq_refl))(Names _(or_intror eq_refl))_ _).
- destruct Run as[Del|(V&Put)].
+refine(Yf2L en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M(or_intror eq_refl)_ Del).
exists items,r;split;[exact Ext|split;[exact I|split;[exact Arg|intro Bad;discriminate Bad]]].
+refine(Yf2L en fin bs pl rows n bo arr tx log _ msg fence first _ rv R M(or_introl eq_refl)_ Put).
exists items,r;exact(conj Ext(conj I(conj Arg(fun _=>ex_intro _ key(ex_intro _ old(conj K V)))))).
- intros hp parts records zones index Hp Name Live Dir(Pieces&Index)b len Part x Cell.
unfold Yn in H;rewrite Hp in H;injection H as<-.
assert(Gap:Yau(fun d k=>YeW en hp dir parts records zones d k \/YV index d k)r).
{ intros d k c size P Target;left.
pose proof(Ymk en hp r c size Ready Target)as Start.
rewrite Addr in Start;apply N.le_trans with(w2n tab);[|exact Start].
destruct P as[D|J];[exact(Pieces d k D)|exact(Index index Name Live d k J)]. }
destruct Run as[Del|(V&Put)].
+apply(Ywu en fin r hp rv Ready(proj1 M)Arg Del).
intros(c&size&Target&Within).
pose proof(Gap b len c size Part Target);unfold YU in*;unfold YD in*;lia.
+assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ destruct Part as[Piece|Seg];[exact(Yon en hp dir parts records zones Dir b len Piece)|].
destruct Live as(L&W&Wide&Content);exact(Yh1 _ _ _ _ _ _ Content L Wide b len Seg). }
destruct Fit as(Low&Width&Bound).
exact(Ylk en fin hp r key old rv Ready Hp Lim M Arg K V Put b len x Low Width Bound(proj1(YfV _ r)Gap b len Part)Cell).
Qed.
Definition YiO4(a ep:state 64 F) :=forall e last,Yj e=Yj a ->Yj ep=Yj last ->witer journal_guard journal_body e last ->exists address prior,YsC e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ forall w,witer journal_guard journal_body e w ->YsC w bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YiO2 w prior.
Lemma YiO5 a ep: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YiO4 a ep ->YiNy bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Cover Sep e last Start End Run.
destruct(Sep e last Start End Run)as(address&prior&Seed&Steps).
exists address,prior;split;[exact Seed|intros w Prefix Live].
exact(YiO3 w prior Cover(Steps w Prefix Live)).
Qed.
End Journal.
End QcSk.
Module QcSl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qb55 Qb9S Qb90 QZ QT QzU Qx2 Qb50 QH0 Qcp.
Open Scope N_scope.
Import alignment.
Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior b len:YsC x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YUH(w2n tx)prior ->Yav x ->w2n b+len<=w2n tx ->YesC x log b len.
Proof.
intros Live Floor Links End.
pose proof Live as(count&inner&Name&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&Rt&_).
pose proof Rt as(top&os&fs&ws&_&_&_&BT&_&_&_&_&Bs&Ts&_).
assert(Above:forall i tab,w2n i<w2n count ->Yl x(YhU log i)0=Word tab ->w2n tx<=w2n tab).
{ intros i tab Lt T.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
assert(Field:forall off,List.In off[16;32;48;64] ->Yl x tx off=Word tab ->w2n tx<=w2n tab).
{ intros off I E;destruct(YY2 off I)as(spec&Tin&_&Eq);subst off.
pose proof(proj1(Links bs tx Bs Ts)spec tab Tin E);lia. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- apply(Field off);[cbn in Io|-*;tauto|exact S].
- apply(Field 32);[cbn;auto|congruence].
- exact(Floor tab Reg). }
assert(Base:YesC x log bs 80).
{ refine(Yf2c x bs pl rows n bo arr tx log address builder msg fence first(w2n tx) (YS bs pl rows n bo arr tx log builder fence first)bs 80(ex_intro _ prior(conj Live Floor))Rt _ _).
- left;left;left;auto.
- intros rn i h r N Lt T H Ready No c k Seg.
rewrite Name in N;injection N as<-;left.
pose proof(Above i _ Lt T);pose proof(Ymk x h r c k Ready Seg);lia. }
destruct Base as(hp&allrows&rn&H&Al&Lim&N&Gr&_&Targets&_).
rewrite Name in N;injection N as<-.
set(P:=fun tab=>exists i,w2n i<w2n count/\Yl x(YhU log i)0=Word tab).
destruct(Yf2a P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj Name(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&i&Lt&T).
destruct(proj1 Gr r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|Log]Seg.
*left;pose proof(Above i _ Lt T);pose proof(Ymk x hp r c k R Seg);lia.
*exact(Apart d l c k(or_intror Log)Seg).
+intros r q Ir Iq;exact(proj2 Gr r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split;[intros i tab Lt T;apply Cover;[exists i;auto|exact(Targets i tab Lt T)]|intros t Bad;contradiction].
Qed.
End QcSl.
Module QcSm.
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
Import alignment.
Import QfL Qb5 Qas Qa4 Qdv QeB QzU Qk3 QnT QQ Qb50 Qab Qe9 QcSk QcSl Qb9T QjJ QN Qae Qa9 Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Replay.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let Frozen:=fun s:state 64 F=>exists parts records zones index,Yr9 s dir(w2n tx)parts records zones index.
Lemma YiO6 e w address prior:mapped e ->Yav e ->YbW bs tx log bo arr floor ->YsC e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH(w2n tx)prior ->Frozen e ->witer journal_guard journal_body e w ->Frozen w.
Proof.
intros M Links Bounds Live Floor(parts&records&zones&index&Seed)W.
destruct(YNj e w bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YXP e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_& (_&_&Dom&Mono) &_&Pass).
assert(Keys:forall k,k=strlit "bal_accounts" \/k=Yag false ->FLOOKUP(globals w)k=FLOOKUP(globals e)k).
{ clear Pass Dom Mono;intros k Cases;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
pose proof(YNj e x bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YXP e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Path)as(Mx&_).
transitivity(FLOOKUP(globals x)k);[|exact IH].
exact(YbU k _(YbM k 10)journal_body ltac:(destruct Cases as[->| ->];vm_compute;reflexivity) (dec_clock x)u _(proj1 Mx)B). }
assert(Byte:be w=be e).
{ clear Pass Dom Mono Keys;induction W as[|x v r u Path IH G Nz Tick B Exit];[reflexivity|].
exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ B))))IH). }
pose proof Seed as(hp&Dir& (Pieces&Idx) &Name&Ready).
pose proof(proj1 Dir)as H.
pose proof Live as(_&_&_&_&_&_& (p&_&_&_&Ptr&_&Limit&_) &_).
assert(E:p=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst p.
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Limit))))as(top&Pt&Grow&_).
exists parts,records,zones,index.
refine(YPL e w dir _ _ _ _ _ hp top Seed M H Pt Grow Dom Byte(Keys _(or_introl eq_refl))(Keys _(or_intror eq_refl))_).
intros b len Part.
assert(Fit:88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n b+len<=w2n tx).
{ destruct Part as[P|S].
- destruct(Yon _ _ _ _ _ _ Dir b len P)as(L&Size&End).
exact(conj L(conj Size(conj End(Pieces b len P)))).
- destruct Ready as(L&Width&Wide&Content).
destruct(Yh1 _ _ _ _ _ _ Content L Wide b len S)as(U&Size&End).
exact(conj U(conj Size(conj End(Idx index Name(conj L(conj Width(conj Wide Content)))b len S)))). }
destruct Fit as(L&Size&End&Before).
refine(proj2(Pass b len(fun _=>False)L Size _(journal_before_transaction e bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))).
intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;exact End.
Qed.
Lemma frozen_same(a e:state 64 F):mapped a ->Frozen a ->memory e=memory a ->memaddrs e=memaddrs a ->be e=be a ->FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr") ->FLOOKUP(globals e)(strlit "bal_accounts")=FLOOKUP(globals a)(strlit "bal_accounts") ->FLOOKUP(globals e)(Yag false)=FLOOKUP(globals a)(Yag false) ->Frozen e.
Proof.
intros M(parts&records&zones&index&Seed)Mem Dom Byte Ptr Ac Key.
pose proof Seed as(hp& (H&_) &_).
assert(He:Yn e hp)by(unfold Yn;now rewrite Ptr).
exists parts,records,zones,index.
refine(YPL a e dir _ _ _ _ _ hp hp Seed M H He(N.le_refl _)Dom Byte Ac Key _).
intros;now rewrite Mem.
Qed.
Theorem YiO7(a ep:state 64 F)address:mapped a ->Yav a ->YbW bs tx log bo arr floor ->Yks a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->YnC a bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->YAP a dir(w2n tx) ->YiO4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns a ep.
Proof.
intros Ma Links Bounds(prior&State&TxFloor)Packet Limit e last Fe Fl Loop.
assert(Start:Frozen a).
{ destruct Packet as(hp&p&r&z&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_).
destruct Limit as(top&parts&records&zones&Dir&Reads).
pose proof(proj1 Dir)as A;unfold Yn in A,H;rewrite H in A;injection A as<-.
exists parts,records,zones,index,hp;exact(conj Dir(conj Reads(conj Name Ready))). }
assert(M:mapped e)by(change(mapped(Yj e));now rewrite Fe).
pose proof(YLw a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe State)as Live.
assert(Seed:Frozen e).
{ refine(frozen_same a e Ma Start(f_equal(@memory _ _)Fe)(f_equal(@memaddrs _ _)Fe)(f_equal(@be _ _)Fe)_ _ _);rewrite(f_equal(@globals _ _)Fe:globals e=globals a);reflexivity. }
exists address,prior;split;[exact Live|].
intros w Path AtW count en fin tab key old rv items r Count Frame Registered Ext I Addr Undo Men Init T K Run.
pose proof(Ycc a e Fe Links)as L.
pose proof(YiO6 e w address prior M L Bounds Live TxFloor Seed Path)as At.
pose proof(proj1(YNj e w bs pl rows n bo arr tx log buf address msg fence first floor M L Bounds(YXP e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Path))as Mw.
assert(Gl:globals en=globals w|+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals _ _)Frame).
assert(En:Frozen en).
{ refine(frozen_same w en Mw At(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)_ _ _);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct En as(parts&records&zones&index&Found).
exact(YhaH en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) (w2n tx) (w2n tab) (proj2 Init) (YhaI en dir _ _ _ _ _ Found) (TxFloor tab Registered)).
Qed.
End Replay.
End QcSm.
Module QZF.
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
Import alignment.
Import QdO Qas QT QeB Qab QcSj QTb QcG QjJ QaR QN Qau Qat Qae Qa9 QH0 Qe9 QbV QeH QnJ Qad QlO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Reserve.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma YiO8:YbK s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->YAP s dir(w2n tx) ->YbF s msg ->w2n arr+128<=floor ->exists hp parts records zones index,let read:=fun b len=>YeW s hp dir parts records zones b len \/YV index b len in Yn s hp/\w2n hp<=w2n Yy/\ Yr9 s dir(w2n tx)parts records zones index/\ Y7 s bs tx msg fence first(fun b len=>owns b len \/read b len) /\ forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx.
Proof.
intros(Rt&Reg)Limit(Aa&Ak)Low.
destruct(YhaH s bs pl rows n bo arr tx log buf cell dir floor packet bytes _ _ Reg Limit(N.le_refl _))as(hp&parts&records&zones&old&fresh&index&Hp&Dir&Block&Tx&Rows&_&Safe&Name&_&Start&Ready&Apart&_&_&Floor&_&_& (_&Reads) &_).
destruct Rt as(h&os&fs&ws&H&Al&Max&BT&TF&FM&MF&FH&B&T&Bo&To&Warm&Group&ND&Bounds).
assert(h=hp)by(unfold Yn in H,Hp;rewrite Hp in H;now injection H).
subst h.
assert(Ob:old=os).
{ apply(Yxk s hp hp bs _ old os Block Bo);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
assert(Ft:fresh=fs).
{ apply(Yxk s hp hp tx _ fresh fs Tx To);intros q Q.
- exact(proj1(proj1 Rows q ltac:(apply in_or_app;auto))).
- exact(proj1(proj1 Group q ltac:(apply in_or_app;left;apply in_or_app;auto))). }
subst os fs.
set(read:=fun b len=>YeW s hp dir parts records zones b len \/YV index b len).
pose proof Dir as(_&_&_&_&_&Lists).
assert(Span:forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx).
{ intros b len[P|I];split.
- exact(N.le_trans _ _ _ Low(Ywb s hp dir _ _ _ floor Lists Floor b len P)).
- exact(proj1 Reads b len P).
- pose proof(Ydw s hp index b len Ready I);lia.
- exact(proj2 Reads index Name Ready b len I). }
exists hp,parts,records,zones,index.
refine(conj Hp(conj Max(conj(ex_intro _ hp(conj Dir(conj Reads(conj Name Ready))))(conj _ Span)))).
exists hp,old,fresh,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(R&Away);split;[exact R|].
intros b len c k[Owner|Piece]Seg;[exact(Away b len c k Owner Seg)|].
apply in_app_or in I as[Peer|Hot].
+destruct Piece as[P|Idx].
*destruct(Safe r Peer c k Seg)as(Cover&Records&Zones).
exact(YDN s hp dir parts records zones c k Lists Cover Records Zones b len P).
*destruct(Apart c k b len(or_intror(or_intror(ex_intro _ r(conj Peer Seg))))Idx);unfold YU;auto.
+pose proof(Yxf s msg ws Warm Aa Ak r Hot).
pose proof(Ymk s hp r c k R Seg).
pose proof(Span b len Piece);left;lia.
- intros b len[Owner|[P|I]].
+exact(Bounds b len Owner).
+exact(Yon s hp dir parts records zones Dir b len P).
+destruct Ready as(Base&_&Wide&Table);exact(Yh1 _ _ _ _ _ _ Table Base Wide b len I).
Qed.
End Reserve.
Section Carried.
Context {F:Type}(bs arr tx log msg fence first dir:word 64).
Definition Y4c(x:state 64 F):=exists hp parts records zones index,let read:=fun b len=>YeW x hp dir parts records zones b len \/YV index b len in Yn x hp/\w2n hp<=w2n Yy/\ Yr9 x dir(w2n tx)parts records zones index/\ Y7 x bs tx msg fence first read/\ forall b len,read b len ->w2n arr+128<=w2n b/\w2n b+len<=w2n tx.
  End Carried.
End QZF.
Module QkD.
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
Import alignment.
Import QdO QeK Qb5 Qas QT QeB QQ Qab QcSj QcG QjJ QaR QN Qau Qat Qae Qa9 QoW Qe9 QlO QcF QcC Ql7 QZF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section Fixed.
Context {F:Type}(dir:word 64)(lo ceiling:N)(owns:word 64->N->Prop).
Definition YfH(s:state 64 F):=exists hp parts records zones index,Yn s hp/\ Yr9 s dir ceiling parts records zones index/\ forall b len,YeW s hp dir parts records zones b len \/YV index b len ->owns b len/\lo<=w2n b/\w2n b+len<=ceiling.
Lemma Y7j s:YfH s ->YAP s dir ceiling.
Proof.
intros(hp&parts&records&zones&index&H&Seed&_).
exact(YhaI s dir ceiling parts records zones index Seed).
Qed.
Lemma Yo8 s t:Yj t=Yj s ->YfH s ->YfH t.
Proof.
intros E(hp&parts&records&zones&index&H& (h&Dir&Reads&Name&Ready) &Sub).
exists hp,parts,records,zones,index.
split;[change(Yn(Yj t)hp);now rewrite E|split].
- exists h;split;[exact(YuX s t h dir parts records zones E Dir)|].
change(Y9y(Yj t)h dir parts records zones ceiling/\ FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yo index)) /\ YaB(Yj t)h index).
rewrite E;auto.
- intros b len P;apply Sub.
change(YeW(Yj s)hp dir parts records zones b len \/YV index b len).
now rewrite<-E.
Qed.
Lemma covered_step(s t:state 64 F)hp top parts records zones index:YfH s ->Yr9 s dir ceiling parts records zones index ->mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeW s hp dir parts records zones b len \/YV index b len ->forall a,YD b len a ->memory t a=memory s a) ->YfH t.
Proof.
intros(h&ps&rs&zs&ix&Ptr& (m&Old&Limit&Id&Live) &Span) (n&Dir&Reads&Name&Ready)M H P Grow Dom Byte A I Keep.
assert(U:forall u,Yn s u ->u=hp)by(intros u Hu;unfold Yn in Hu,H;rewrite H in Hu;now injection Hu).
pose proof(U h Ptr)as ->;pose proof(U m(proj1 Old))as ->;pose proof(U n(proj1 Dir))as ->.
assert(ix=index).
{ refine(Yba s hp hp ix index(YaQ _ _ _ Live) (YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v/\records v).
pose proof(YhaF s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,YeW s hp dir ps common zs b len ->YeW s hp dir ps rs zs b len/\YeW s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] &N)|(v&k& [L _] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto.
- apply(YxF s s hp hp dir parts ps records zones Dir(fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto. }
assert(Seen:Yr9 s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
assert(W:forall b len,YeW s hp dir ps common zs b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Q;exact(Keep b len(or_introl(proj2(Back b len Q)))). }
exists top,ps,common,zs,index;split;[exact P|split].
- refine(YPL s t dir ceiling ps common zs index hp top Seen M H P Grow Dom Byte A I _).
intros b len[Q|Q];[exact(W b len Q)|exact(Keep b len(or_intror Q))].
- intros b len[Q|Q];apply Span;[left|now right].
exact(proj1(Back b len(YxF s t hp top dir ps ps common zs Both W b len Q))).
Qed.
End Fixed.
Lemma YiO9 {F}(s:state 64 F)bs arr tx msg fence first dir owns:Y7 s bs tx msg fence first owns ->YfH dir(w2n arr+128) (w2n tx)owns s ->Y4c bs arr tx msg fence first dir s.
Proof.
intros R(hp&parts&records&zones&index&H&Frozen&Span).
pose proof R as(h&_&_&_&Ptr&_&Max&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen(conj(YeA s bs tx msg fence first _ _ R _)_)))).
- intros b len I;exact(proj1(Span b len I)).
- intros b len I;exact(proj2(Span b len I)).
Qed.
End QkD.
Module QcSn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbP1 QaH Qai QZ QJ QG Qaj QQ QN QT Qac QfF QbX Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgk Qdg QaG QzZ QbQv QbQw.
Import QY QbQx QbJB QbMb Q6p Qch Qbr QS8 QVk QyN SiteTracker QbP1.
Theorem YiOA input ctxt s0 k prep depth entry lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg40 start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->YfiK entry.
Proof.
intros D start U P Cases At Time Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At Step)as Depth;pose proof(path_mapped _ _ _ _ M Depth)as Md.
destruct(Yg41 start prep(proj1 M)At)as(o&ls&rt&ev&t&arg&Ro&Enter&Run&Eq&_).
assert(T:lower<=clock t)by(now rewrite Eq in Time).
destruct(Y3K input ctxt s0 k o ls rt t ev lower D U P Ro Enter Run T)as(_&Fr&Ev&_).
assert(Active:YF prep ev)by(rewrite Eq;exact Ev).
destruct(Yd80 input ctxt s0 k prep ev lower D U P At Time Active)as(msg&Message&_).
assert(ActiveDepth:YF depth ev)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals prep);exact Active).
assert(Link:Yl depth ev 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst Same:memory depth=memory prep);exact Message).
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth ev _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(YfAW depth entry ev msg Md ActiveDepth Cells Link Visit)as(te&cnt&Env&Count&Pos).
pose proof(Yg42 input ctxt s0 k prep depth lower ev msg te cnt D U P Cases At Time Same ActiveDepth Link Env Count Pos)as Words.
pose proof(Yg06 depth entry ev msg Md ActiveDepth(Ycr depth ev 112 Md Fr ltac:(lia)eq_refl)Link Visit Words)as Seed.
exact(Yfsy input ctxt s0 k entry D(reached_trans _ _ _ _ _ _ Depth Visit)Seed).
Qed.
End QcSn.
Module QcSo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbLl QbMZ QbMW QbLj QVk QbNG QbNE QbJ9 QyN QbLk QbLh QaD Qio Qas QJ SiteTracker Qca QT QN QU.
Open Scope N_scope.
  Definition YiOB {F}(en:state 64 F):=forall gate g u,lreach YcL en YkE gate ->reached YkE gate(bodyof g)u -> (In g YfqL \/g=strlit "get_code") ->exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\ (g=strlit "get_code" ->forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Lemma YiOC {F}(en:state 64 F):code en=Yi ->YiOB en ->YfsM en/\Yfun en/\Yfuj en.
Proof.
intros C Cats.
split.
- intros gate w d Pre Order W D;split.
+intros g u I At.
destruct(Cats gate g u Pre At(or_introl I))as(w' &d' &bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&W' &D' &Layout&_).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as<-;injection D' as<-.
eapply YfqJ;exact Layout.
+intros u hp a b At Ptr Pair.
rewrite<-Yfq4 in At.
destruct(Cats gate(strlit "get_code")u Pre At(or_intror eq_refl))as(w' &d' &bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&W' &D' &Layout&Regions).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as<-;injection D' as<-.
eapply YfsD;[exact Layout|exact(Regions eq_refl)|exact Ptr|exact Pair].
- split.
+intros g u I At.
destruct(YfqS en u _ C At(or_introl(ex_intro _ g(conj I eq_refl))))as(gate&Pre&Sub).
destruct(Cats gate g u Pre Sub(or_introl I))as(w&d&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Layout&_).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
exists bs,tx,msg,fence,first,owns;exact(proj1 Scan).
+intros u At;destruct(YfqS en u _ C At(or_intror eq_refl))as(gate&Pre&Sub).
rewrite<-Yfq4 in Sub.
destruct(Cats gate(strlit "get_code")u Pre Sub(or_intror eq_refl))as(w&d&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Layout&Regions).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
exists bs,tx,msg,fence,first,owns,64;split;[exact(proj1 Scan)|split;[apply(Regions eq_refl);left;apply active_key_region|lia]].
Qed.
Import QbJQ.
Import finite_map.
End QcSo.
Module QcSp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QQs Qae Qad QnC QG QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QN QT.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9 QbJX Qdx Qab QHK QpI QZ QhA QbJ2 QnC QaJ QcK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH QZ QJ QG QN QT QfF QbX Qae Qad QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgk.
Import QyN SiteTracker Qaq.
Import QaX QzZ QbLk Qca QaD Qas.
Import QbMV QbMX QVk QbJ9.
Local Opaque evaluate Yi guestAst.
  Definition YiOD {F}(lower:N):Yfs3 F:=fun s written claim=>lower<=clock s ->YfsG s written ->claim.
    Definition YiOE {F}(lower:N)(en:state 64 F):=forall gate g u,lreach YcL en YkE gate ->reached YkE gate(bodyof g)u ->lower<=clock u -> (In g YfqL \/g=strlit "get_code") ->exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\ (g=strlit "get_code" ->forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Definition YiOF {F}(lower:N)(en:state 64 F):=forall site u xs b ls rt,reached YcL en site u ->YJ site(strlit "warm_address")xs ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->let e:=set_locals ls(dec_clock u)in lower<=clock e ->exists hp child warm,Yn e hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yl e child 168=Word(Yo warm) /\ Ybl e hp warm/\ (forall gate written second a d,lreach YcL en YkE gate ->lreach YkE gate site u ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yeq u hp(Yur YnM written)[auth_row written a;auth_row second d] ->forall row,List.In row[auth_row written a;auth_row second d] ->Yau(YV row)warm).
  End QcSp.
Module QcSq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import list.
Import pan_commonProps.
Import words.
Import alignment.
Import lemmas.
Import QyN QnC QG Qe0 QF4 Qb1Z QbJX Qdx QHK QpI Qan QcC QfS QaQ Qb5 Qbh QdO QkS Qb4a QJs QlH QKD QdY QbV Qa9 Qau Qmv QU Qae QQs QQ Qjy QaV Q8O QT QN QbE Qbi QaT Qa0 Qlc Qaq Qav SiteTracker Qac QY QJ QcG QiN QaE Qas Qaa QaD QZ Qb3 Qek QaR Qby Qdv QbM0 Q67 QbMK Q2c QaS Qme QJl Q5u Q8w Q9N QgR Qat QcF QbLz Qab QbLh QbML QbMM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation publish:=(Yh guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Local Abbreviation Ytw:=(Yh guestFn_set_code).
Definition YiOG {F}(s:state 64 F)(dst:word 64):=exists hp row,Yn s hp/\Yo row=dst/\YaB s hp row.
Lemma YiOH {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:Y7 s bs tx msg fence first owns ->Yn s h ->Yn t top ->w2n h<=w2n top ->owns log YP ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word dst ->YiOG s dst ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t h log ->YenK t spec dst.
Proof.
intros(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)H T Span Own Member Field(h1&row&H1&Addr1&Rdy)Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as<-.
pose proof(eq_trans(eq_sym Hp)H1)as Equal;injection Equal as<-.
destruct(Ybv s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(q=row)by(apply(Yba s hp hp q row Rq(YaQ s hp row Rdy));congruence).
subst q.
assert(After:YaB t top row).
{ apply(ready_frame s t hp top row Rdy Span Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base&Width&Wide&Live).
pose proof(YcE _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YU in Far;lia. }
right;intros p item Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as<-.
assert(item=row)by(apply(Yba t top top item row Item(YaQ t top row After));congruence).
subst item;exact After.
Qed.
Theorem YiOI {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbC s log ->YbW bs tx log bo arr floor ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->YiOG s dst ->Ycg(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->evaluate(publish,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(Y2i publish s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Yeq4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:YenK en spec dst).
{ exact(YiOH s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Yepk false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns Base(path_mapped _ _ _ _ Ms Visit)Ren Member Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(YgR fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yj t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
Definition YiOJ {F}(en:state 64 F)written second tx dst key:=forall hp a d,Yn en hp ->Yeq en hp(Yur YnM written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ YiOG en dst/\Ycg 32 owns key/\ (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\ YbC en log/\YbW bs tx log bo arr floor/\w2n log+YP<=w2n written/\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Theorem YiOK {F}(en t:state 64 F)written second tx tab key val rv:mapped en ->w2n written<=w2n second ->Yjf en written second ->YiOJ en written second tx tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")val ->Yl en tx 48=Word tab ->evaluate(publish,en)=(Some(panSem.Return rv),t) ->Yjf t written second.
Proof.
intros M Order(hp&a&d&H&A&Cap&Group)Reg Tab Key Val Slot Run.
destruct(Reg hp a d H Group)as(bs&pl&rows&n&bo&arr&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&R&Linked&Owned&Included&Names&Bounds&Before&Cover).
destruct(YiOI en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns code_row tab key val rv M Included Names Bounds ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot Linked Owned Tab Key Val R Run)as((Final&_) &Keep).
destruct publish_frontier_checks as(Mark&Pure&No).
destruct Final as(top&os&fs&ws0&Ptr&Al&Max&_).
assert(Init:YaJ(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YGM _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h&P&Size).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);apply(YyO en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;destruct(Cover row I c k Seg)as(b&len&O&L&U).
apply(Keep b len cell O);destruct In as(Lo&Hi).
- unfold YD;lia.
- pose proof(proj1(Ydw en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yo]in Low;lia.
Qed.
Theorem YiOL {F}(en t:state 64 F)written second tx ptr n hash rv:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Ya en(strlit "h")hash ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n -> (forall x tab,reached YiK en publish x ->Ya x(strlit "key")hash ->Yl x tx 48=Word tab ->YiOJ x written second tx tab hash) -> (forall x,reached YiK en(Yh guestFn_get_account)x ->Yfq1(Yh guestFn_get_account)x written second) -> (forall x,reached YiK en(Yh guestFn_modify_state_commit)x ->Yfr8 x written second) ->Yjf en written second ->evaluate(YiK,en)=(Some(panSem.Return rv),t) ->Yjf t written second.
Proof.
intros M Base Order Ts Hash Code Len Pub Get Commit Pair Run.
refine(Yfrb en(fun v=>Yjf v written second)tx ptr n hash M _ _ _ _ _ t rv Ts Hash Code Len Run Pair).
- intros x y E;change(Yjf(Yj x)written second ->Yjf(Yj y)written second);now rewrite E.
- intros x(h&a&d&H&A&Cap&_);eauto.
- intros x y h top _ Fr _ Live.
exact(Ywj x y written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr) (table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr) (table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
- intros x y v tab desc Visit Tab K V Slot Live Ev.
exact(YiOK x y written second tx tab hash desc v(path_mapped _ _ _ _ M Visit)Order Live(Pub x tab Visit K Slot)Tab K V Slot Ev).
- intros b x y v[->| ->]Visit _ Live Ev.
+exact(YfrA x y written second v(path_mapped _ _ _ _ M Visit) (eq_trans(YR6 _ _ _ _ Visit)Base)Order Live(Get x Visit)Ev).
+exact(Yfr9 x y written second v(path_mapped _ _ _ _ M Visit)Order Live(Commit x Visit)Ev).
Qed.
Theorem YiOM {F}(start en t:state 64 F)written second tx ptr n r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ytw en ->w2n YG<=w2n written ->w2n written<=w2n second ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n -> (forall u x tab hash,reached Ytw en YiK u ->Ya u(strlit "h")hash ->reached YiK u(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->Yl x tx 48=Word tab ->YiOJ x written second tx tab hash) -> (forall x,reached Ytw en(Yh guestFn_get_account)x ->Yfq1(Yh guestFn_get_account)x written second) -> (forall x,reached Ytw en(Yh guestFn_modify_state_commit)x ->Yfr8 x written second) ->Yjf en written second ->evaluate(Ytw,en)=(r,t) ->Yah r ->Yjf t written second.
Proof.
intros M Base Visit Low Order Ts Code Len Pub Get Commit Pair Run Good.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pair as(hp&a&d&H&A&Cap&G).
destruct(Yfrf en t hp n _ _ _ rv Me H Cap Len(Y6j start en M Base Visit)Run)as(u&fin&At&Hash&Narg&Names&Ptr&Room&Keys&Dom&Byte&Mem&Rest&Back).
assert(Live:Yjf u written second).
{ refine(Ywj en u written second hp _ Pair H Ptr(YmB _ _)ltac:(lia)Dom Byte _ Order).
intros c L U;apply Mem;lia. }
change(Yjf(Yj t)written second);rewrite Back.
refine(YiOL u fin written second tx ptr n hp rv(path_mapped _ _ _ _ Me At) (eq_trans(YR6 _ _ _ _(reached_trans _ _ _ _ _ _ Visit At))Base)Order _ Hash _ Narg _ _ _ Live Rest).
+rewrite Keys;[exact Ts|cbn;tauto].
+unfold Ya;rewrite Names by discriminate;exact Code.
+intros x tab V K Slot;exact(Pub u x tab hp At Hash V K Slot).
+intros x V;exact(Get _(reached_trans _ _ _ _ _ _ At V)).
+intros x V;exact(Commit _(reached_trans _ _ _ _ _ _ At V)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(Ytw,en)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR _ _(proj1 code_avoids_evm)Ytw en _ _(proj1 Me)(proj2 code_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QcSq.
Module QcSr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import words.
Import Qe0 QF4 Qb1Z Qmv Qat Qa9 QbJX QbJa Qdx Qab Qw3 QHK QpI QhA QbJ2 QnC QcK QaR QaH QZ QJ QG Qaj QN QT QfF QbX QU Qgk Qdg QyN SiteTracker Qaq QaX QzZ QbLk QbLh QbJD QaE Qas Q3u QcSo QbKA QVk QbJ9 QbMV QbMX QbLz QJl QcSp QcSq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiON {F}(guard:Yfs3 F)(query:Yfry F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let e:=set_locals ls(dec_clock u)in exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ (forall v x tab hash,reached b e YiK v ->Ya v(strlit "h")hash ->reached YiK v(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->Yl x tx 48=Word tab ->guard x written(YiOJ x written second tx tab hash)) /\ (forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\ (forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(Yfr8 x written second)).
Definition YiOO {F}(guard:Yfs3 F)(lookup:Yfrz F)(query:Yfry F)(en:state 64 F):=forall gate written second,lreach YcL en YkE gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,Yfjl f=true ->YqE f=false ->YJ site f xs ->f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup YkE gate site xs written second else if bool_decide(f=strlit "htab_set")then True else if bool_decide(f=strlit "recover_authority")then True else if account_query f then Yfs0 query YkE gate site f xs written second else if bool_decide(f=strlit "increment_nonce")then Yfs5 guard query YkE gate site xs written second else YiON guard query YkE gate site xs written second.
Definition YiOP {F}:=YiOO(@YfsH F) (fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YiOQ {F}(lower:N):=YiOO(@YiOD F lower) (fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YiOR {F}(lower:N)(entry:state 64 F):=YiOE lower entry/\YiOQ lower entry/\ (forall u,reached YcL entry(YN0 false)u ->lower<=clock u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\ (forall u,reached YcL entry(Yh guestFn_destroy_storage)u ->lower<=clock u ->Y5g u) /\YiOF lower entry.
Definition YiOS {F}(start:state 64 F)lower:=forall prep depth entry,reached QG.entry_call start preparation prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->YiOR lower entry.
Lemma YiOT {F}(g h:Yfs3 F)(en:state 64 F):(forall s w c,g s w c ->h s w c) ->YiOO g(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en ->YiOO h(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en.
Proof.
intros Map Old gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
destruct(bool_decide(f=strlit "get_code"));[exact Old|].
destruct(bool_decide(f=strlit "htab_set"));[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"));[exact Old|].
destruct(account_query f);[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce")).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q&C);split;[exact Q|].
intros x X;exact(Map x written _(C x X)).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx&Ts&J&Q&C).
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
+intros v x tab hash V H X K T;exact(Map x written _(J v x tab hash V H X K T)).
+intros x X;exact(Map x written _(C x X)).
Qed.
  Theorem YiOU {F}(entry:state 64 F):YiOR 0 entry ->YiOB entry/\YiOP entry/\ (forall u,reached YcL entry(YN0 false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\ (forall u,reached YcL entry(Yh guestFn_destroy_storage)u ->Y5g u) /\Yflg entry.
Proof.
intros(R&G&J&Dt&Wm);split;[|split;[|split;[|split]]].
- intros gate g u A B C;exact(R gate g u A B(N.le_0_l _)C).
- refine(YiOT _ _ entry _ G);intros s w c Old;exact(Old(N.le_0_l _)).
- intros u At;exact(J u At(N.le_0_l _)).
- intros u At;exact(Dt u At(N.le_0_l _)).
- intros site u xs b ls rt At Here Enter;exact(Wm site u xs b ls rt At Here Enter(N.le_0_l _)).
Qed.
End QcSr.
Module QcSs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QQs Qbf QnC QG QY Qaf QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX Qf5 Qdx Qab QbJc QHK QpI QdY QbK3 QoG QaV QC9 QbLh.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O QbJi QbMP.
Import QbMR QbLt QbLx QAl QbP QCr Qar.
Import QbMU.
Definition prefix_accounts:=map strlit["account_exists";"get_pre_state_account"].
Example prefix_accounts_checked:forallb(fun f=>account_query f&&Yfm YmL(query_check 5)(bodyof f))prefix_accounts=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiOV {F}(start parent gate x z:state 64 F)written second tab q f xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->lreach YcL parent YkE gate ->Ya gate(strlit "written")written ->w2n written<=w2n second -> (tab=written \/tab=second) ->List.In f prefix_accounts ->lreach YkE gate q x ->YJ q f xs ->QJ.entry_call x f xs b ls rt ->Yjf x written second ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yah o -> (forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL parent Yw0 v ->YZ v) ->Yfrx gate written second ->Yjf z written second/\YyK z tab=YyK x tab.
Proof.
intros M Base Root Pre W Order Which Member At Here Ent Pair E Good Cs Arena Inputs.
pose proof(proj1(forallb_forall _ _)prefix_accounts_checked f Member)as Checks;apply andb_true_iff in Checks as(Q&Checked).
pose proof(Y8 _ _ _ _ At)as P.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)P))as ToX.
pose proof(entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ ToX)Ent)as Id.
pose proof(YVo _ _ _ _ _ _ _ _ _ P Here Ent _ _(reached_root _ _))as V.
pose proof(Yfr2 start parent gate _ written second f b M Base Root Cs Arena Pre W V Q Id(Inputs q f xs x b ls rt At Q Here Ent))as Layout.
rewrite<-Id in Checked.
exact(Yfrs _(set_locals ls(dec_clock x))z written second tab 5 o(path_mapped _ _ _ _ M ToX) (eq_trans(YR6 _ _ _ _ ToX)Base)Order Which Checked Layout(Y1T x _ written second Order eq_refl eq_refl eq_refl Pair)E Good).
Qed.
Theorem YiOW {F}(gate x z:state 64 F)written second q xs b ls rt o:mapped gate ->lreach YkE gate q x ->w2n written<=w2n second ->YflV YkE gate q xs written second ->Yjf x written second ->QJ.entry_call x(strlit "get_code")xs b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yah o ->Yjf z written second/\YyK z second=YyK x second.
Proof.
intros M Path Order Catalog Pair Ent E Good.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path))as Mx.
pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id;rewrite Yfq4 in Id;subst b.
set(call:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pair as(hp&a&d&H&A&Cap&G).
assert(Ge:Yeq call hp(Yur YnM written)[auth_row written a;auth_row second d]).
{ apply(YyO x call hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(YflT call z hp written second a d rv Mx Order H A Cap Ge(Catalog x _ ls rt Path Ent hp a d H G)E)as(top&Pt&Al&Size&New);split;[exists top,a,d;auto|].
exact(Yfrn x z hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct Ent as(vs&_&L&_);rewrite(proj1 Mx)in L;exfalso.
exact(Yip(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L call z err(proj1 Mx)E).
Qed.
End QcSs.
Module QcSt.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QeS QG QY Qaf QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX QbJY Qdx Qab QHK QpI QbK2 QaV.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O QbJi.
Import QbK1 QbLt QAl QbP QCr Qar.
Import QbMT.
Import QbMU QbJh Qr8 QbJ2 Qq3 QbJY.
Example valid_insert_sites:allcalls(strlit "htab_set")Yjr= [Yfjy(strlit "written");Yfjy(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Theorem YiOX {F}(start parent gate chosen x t:state 64 F)ev written second key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach YcL parent YkE gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->lreach YkE gate Yjr chosen ->w2n written+88<=w2n second ->Yjf chosen written second ->YyK chosen written<=w2n key ->Ya chosen(strlit "authority")key ->lreach Yjr chosen q x ->Yfqj(strlit "set_for")q=false ->YJ q(strlit "htab_set")xs ->QJ.entry_call x(strlit "htab_set")xs b ls rt ->Yjf x written second ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yah o -> (forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL parent Yw0 v ->YZ v) ->Yfrx gate written second ->Yjf t written second/\YyK t second=YyK x second.
Proof.
intros M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bound Kc Path Off Here Ent Rows E Good Cs Arena Inputs.
pose proof(Ygi _ _ _ _ _ _ Path Here)as In;rewrite valid_insert_sites in In.
assert(Args:xs=Yfjy(strlit "written")).
{ destruct In as[<-|[<-|[]]];[reflexivity|]. destruct q;try contradiction;destruct Here as[-> ->];discriminate Off. }
subst xs.
assert(Mark:Yfqj(strlit "written")q=true)by(destruct q;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yqu _ _ _ _ _ _ Body Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Pre))as Gate.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Gate(Y8 _ _ _ _ Full)))as C.
destruct(YdG x _ _ b ls rt _ _ _ 0%nat _ _ C Ent Yfhs eq_refl eq_refl)as(tab&_&Read&Tab).
change(Ya x(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(YjI _ _ _ _ _(proj1(proj2 pair_local_scope))Full),W in Read;injection Read as<-.
destruct selection_shapes as(_&_&_&_&_&_&_&Stable).
assert(Kx:Ya x(strlit "authority")key)by(unfold Ya;rewrite(YjI _ _ _ _ _ Stable Path);exact Kc).
pose proof(proj2(Yfrv start parent gate chosen x ev written second q key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)Pair Bound Path Mark Cs Arena(fun site args v bd loc sh At Call Enter=>Inputs site(strlit "account_exists")args v bd loc sh(Yqu _ _ _ _ _ _ Body At)ltac:(vm_compute;reflexivity)Call Enter)))as End.
destruct(YflR start gate q _ written second M Base Gate Order W S Here x b ls rt o t Full Rows Ent E Good)as(New&Keep).
- intros dst k T K;unfold Ya in T,Tab,K,Kx;rewrite Tab in T;rewrite Kx in K;injection T as<-;injection K as<-;exact End.
- split;[exact New|apply(Keep second(or_intror eq_refl));intro Bad;unfold Ya in Tab,Bad;rewrite Tab in Bad;injection Bad as Eq;rewrite Eq in Order;lia].
Qed.
End QcSt.
Module QcSu.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QG QY QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX Qdb Qf5 Qdx Qaj Qab QbJc Qw3 QHK QpI QZ QbK3 QbLh.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O QbJi.
Import QbMQ QbK1 QbLt QbMS QAl QbP QCr Qar.
Example account_exists_end_quote:Yfm YmL(query_check 5)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcSt QbMU QcSs.
Lemma YiOY f:Yfql f=true ->YqE f=false ->arithmetic_reader 8 f=false ->List.In f prefix_accounts \/f=strlit "get_code" \/f=strlit "htab_set".
Proof.
intros Write Fee No;unfold Yfql in Write;apply orb_true_iff in Write as[Left|Right].
- unfold Yfqk in Left;apply existsb_exists in Left as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];first[solve[left;cbn;tauto]|solve[vm_compute in Fee,No;congruence]].
- apply existsb_exists in Right as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[solve[left;cbn;tauto]|solve[right;auto]|solve[vm_compute in No;congruence]].
Qed.
Theorem YiOZ {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach YcL parent YkE gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->lreach YkE gate Yjr chosen ->w2n written+88<=w2n second ->Yjf chosen written second ->YyK chosen written<=w2n key ->YyK chosen second<=w2n key ->Ya chosen(strlit "authority")key ->lreach Yjr chosen site u ->Yfqj(strlit "set_for")site=true -> (forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL parent Yw0 v ->YZ v) ->Yfrx gate written second -> (forall q xs,YJ q(strlit "get_code")xs ->YflV YkE gate q xs written second) ->Yjf u written second/\YyK u second<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Bound Kc Site Hit Cs Arena Inputs Codes.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate(Y8 _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>Yjf x written second/\YyK x second<=w2n key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(Y1T x y written second ltac:(lia)Data Dom Byte Rows)|].
assert(Keep:YyK y second=YyK x second).
{ apply Yfk1;unfold Yl;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(Yfrq Yjr chosen P(Yfqj(strlit "set_for"))YmL Yfql Mc(fun x y _=>Same x y)_ _(proj2 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(YdJ no_reads Yh3 q Leaf x z o(Ydb _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows&End)Ent E Good.
pose proof(Yqu _ _ _ _ _ _ Suffix Path)as Full.
assert(Step:Yjf z written second/\YyK z second=YyK x second).
{ destruct(YqE f)eqn:Fee.
- exact(Yfru parent gate ev written second second q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi Prefix ltac:(lia)(or_intror eq_refl)Fee x b ls rt o z Full Rows Ent E).
- destruct(arithmetic_reader 8 f)eqn:Read.
+destruct Ent as(vs&_&Look&_);pose proof(Ydb _ _ _ _(proj1 Mc)Path)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
pose proof(Yb3 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o C E)as Data.
split;[exact(Y1T x z written second ltac:(lia)Data D B Rows)|].
apply Yfk1;unfold Yl;now rewrite(f_equal fst Data:memory z=memory x).
+destruct(YiOY f Ok Fee Read)as[Account|[->| ->]].
*exact(YiOV start parent gate x z written second second q f xs b ls rt o M Base Root Prefix W ltac:(lia) (or_intror eq_refl)Account Full Here Ent Rows E Good Cs Arena Inputs).
*exact(YiOW gate x z written second q xs b ls rt o(path_mapped _ _ _ _ M Gate)Full ltac:(lia) (Codes q xs Here)Rows Ent E Good).
*exact(YiOX start parent gate chosen x z ev written second key q xs b ls rt o M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Kc Path Off Here Ent Rows E Good Cs Arena Inputs). }
split;[exact(proj1 Step)|rewrite(proj2 Step);exact End].
Qed.
End QcSu.
Module QcSv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD Qmv Qat Qa9.
Import QbJX Qdb Qf5 Qdx Qab QbJc QHK QpI.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O.
Import QbMQ QbK1 QbLt.
Import QXd QamF.
Definition YiOa:=match Yg9 with While _ body=>body|_=>Skip end.
Example before_selection_quote:before_setter Yfl9 YmL(arithmetic_reader 8)YiOa=true/\ Yfl9 Y4p=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiOb {F}(en before:state 64 F)written second:mapped en ->w2n written<=w2n second ->Yjf en written second ->lreach YiOa en Y4p before ->Yjf before written second.
Proof.
intros M Order Init Path.
refine(Yfrq YiOa en(fun v=>Yjf v written second)Yfl9 YmL(arithmetic_reader 8)M(fun x y _=>Y1T x y written second Order)_ _(proj1 before_selection_quote)Y4p before Init Path(proj2 before_selection_quote)).
- intros q Leaf x o z P Pair E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Y1T x z written second Order(YdJ no_reads Yh3 q Leaf x z o(Ydb _ _ _ _(proj1 M)P)E)D B Pair).
- intros q f xs Off Read Here x b ls rt o z P Pair(vs&Args&Look&Tick)E Flow.
pose proof(Ydb _ _ _ _(proj1 M)P)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Y1T x z written second Order(Yb3 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o C E)D B Pair).
Qed.
Example iteration_setter_scope:inside_mark Yfl7 Yfl8 YiOa=true/\ List.filter Yfl7(subs YiOa)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YflA].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiOc {F}(en u:state 64 F)q args key written second:mapped en ->w2n written<=w2n second ->Yjf en written second ->lreach YiOa en q u ->YJ q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach YiOa en Y4p before/\Yjf before written second/\ Ya before(strlit "authority")(n2w 0) /\evaluate(YFl,before)=(None,chosen) /\ Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach Yjr chosen q u.
Proof.
intros M Order Init Path Here K.
destruct(YflD YiOa en u q args key(proj1 iteration_setter_scope)(proj2 iteration_setter_scope)Path Here K)as(before&chosen&Visit&Rest).
exists before,chosen;exact(conj Visit(conj(YiOb en before written second M Order Init Visit)Rest)).
Qed.
End QcSv.
Module QcSw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QeS QG QY Qaf QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX QbJY Qdx Qab QHK QpI QeI QbK3 QbKA.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O QbJi.
Import QbMR QbLt QAl QbP QCr Qar.
Import QbMT.
Import QbMU Qr8 QbJ2 Qq3 QbJY.
Import QcSu QcSv QcSt.
Theorem YiOd {F}(start parent gate iter u:state 64 F)ev written second site xs b ls rt tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach YcL parent YkE gate ->Yflg parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->w2n written+88<=w2n second ->YJ site(strlit "htab_set")xs ->lreach YkE gate YiOa iter ->Yjf iter written second ->lreach YiOa iter site u ->(forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL parent Yw0 v ->YZ v) ->Yfrx gate written second -> (forall q args,YJ q(strlit "get_code")args ->YflV YkE gate q args written second) ->QJ.entry_call u(strlit "htab_set")xs b ls rt ->Ya(set_locals ls(dec_clock u))(strlit "t")tab ->Ya u(strlit "authority")key ->YyK u tab<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Pre Warm W S Zero Order Here Iter Init Visit Cs Arena Queries Codes Ent Tab K.
pose proof(Yqu _ _ _ _ _ _ Iter Visit)as Path.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Gate(Y8 _ _ _ _ Iter)))as Mi.
destruct(YiOc iter u site xs key written second Mi ltac:(lia)Init Visit Here K)as(before&chosen&P&Seed&K0&Test&Kc&NZ&Suffix).
destruct(Yfrw _ gate before chosen key(Yqu _ _ _ _ _ _ Iter P)Test Kc NZ)as(Cond&Body).
assert(Bounds:forall local,local=written \/local=second ->Yjf chosen written second/\YyK chosen local<=w2n key).
{ intros local Which;exact(Yfrt start parent gate before chosen written second local key M Base Root Pre Warm W S Zero Cond ltac:(lia)Which Seed K0 Test Kc NZ Cs Arena(fun q args x bd loc sh V Call Enter=>Queries q(strlit "validate_authorization_checks")args x bd loc sh(Yqu _ _ _ _ _ _ Cond V)ltac:(vm_compute;reflexivity)Call Enter)). }
destruct(Bounds written(or_introl eq_refl))as(Pair&Bw).
pose proof(Ygi _ _ _ _ _ _ Suffix Here)as Args;rewrite valid_insert_sites in Args.
destruct Args as[<-|[<-|[]]].
- assert(Dest:Yfqj(strlit "written")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)(Y8 _ _ _ _ Path)))as From.
destruct(YdG u _ _ b ls rt _ _ _ 0%nat _ _(YN _ _(proj1 M)_ _ From)Ent Yfhs eq_refl eq_refl)as(dst&_&Read&Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as<-.
change(Ya u(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(YjI _ _ _ _ _(proj1(proj2 pair_local_scope))Path),W in Read;injection Read as<-.
exact(proj2(Yfrv start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)Pair Bw Suffix Dest Cs Arena(fun q args x b ls rt Path Call Ent=>Queries q(strlit "account_exists")args x b ls rt(Yqu _ _ _ _ _ _ Body Path)ltac:(vm_compute;reflexivity)Call Ent))).
- assert(Dest:Yfqj(strlit "set_for")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)(Y8 _ _ _ _ Path)))as From.
destruct(YdG u _ _ b ls rt _ _ _ 0%nat _ _(YN _ _(proj1 M)_ _ From)Ent Yfhs eq_refl eq_refl)as(dst&_&Read&Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as<-.
change(Ya u(strlit "set_for")tab)in Read.
unfold Ya in Read;rewrite(YjI _ _ _ _ _(proj2(proj2 pair_local_scope))Path),S in Read;injection Read as<-.
exact(proj2(YiOZ start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bw(proj2(Bounds second(or_intror eq_refl)))Kc Suffix Dest Cs Arena Queries Codes)).
Qed.
End QcSw.
Module QcSx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QJ SiteTracker Qe0 Qca QF4 Qb1Z QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX QbJY Qdb Qf5 Qdx Qab Qbo QbJc QHK QpI QbK2.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O.
Import QbLt.
Import QXd QamF QcT QcSv.
Definition YiOe(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "auth")|_=>false end.
Definition YiOf(p:prog 64):=YiOe p||YmL p.
Example iteration_traversal_checks:Yfm YiOf(fun _=>false)YkE=true/\ forallb(fun p=>negb(YiOf p) ||forallb(fun q=>negb(YflQ q))(subs p))(subs YkE)=true/\ List.filter YiOe(subs YkE)=[YiOa] /\ List.filter(YjT YiOe)(subs YkE)=[Yg9] /\ inside_mark YiOe YfjY YkE=true/\ Yfm Yfjo Yfjp YiOa=true/\ forallb(fun p=>negb(Yfjo p) ||forallb(fun q=>negb(YfjY q))(subs p))(subs YiOa)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiOg {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->YjT mark p=true.
Proof.
intros Edge M;destruct Edge;cbn[YjT];try exact M;try(apply orb_true_iff;auto;fail);destruct(negb _)in M;apply orb_true_iff;auto.
Qed.
Lemma YiOh {F} root(start t:state 64 F)q mark parent:mark root=false ->List.filter(YjT mark)(subs root)=[parent] ->lreach root start q t ->mark q=true ->exists s,lreach root start parent s/\lchild parent s q t.
Proof.
intros Off Only At M;inversion At as[|p s x v P Edge];subst;[congruence|].
assert(In:List.In p(List.filter(YjT mark)(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ P)|exact(YiOg _ _ _ _ _ Edge M)]).
rewrite Only in In;destruct In as[<-|[]];eauto.
Qed.
Theorem YiOi {F}(gate iter:state 64 F)written second:mapped gate ->w2n written<=w2n second ->Yjf gate written second -> (forall x,lreach YkE gate YiOa x ->forall r t,Yjf x written second ->evaluate(YiOa,x)=(r,t) ->YaX r ->Yjf t written second) ->lreach YkE gate YiOa iter ->Yjf iter written second.
Proof.
intros M Order Init Complete Path.
destruct iteration_traversal_checks as(Check&Scope&Only&Parent&_).
assert(On:YiOe YiOa=true)by(vm_compute;reflexivity).
destruct(YiOh YkE gate iter _ YiOe _ ltac:(vm_compute;reflexivity)Parent Path On)as(h&Visit&Edge).
pose(P:=fun x:state 64 F=>Yjf x written second).
assert(Head:P h).
{ refine(YfjX YkE gate P(fun x y=>Y1T x y written second Order)YiOf YflQ(fun _=>false)Yg9 h M Check Scope _ _ Init Visit ltac:(vm_compute;reflexivity)).
- intros p Leaf x r t R Live E Flow;apply orb_true_iff in Leaf as[Bind|Pure].
+assert(In:List.In p(List.filter YiOe(subs YkE)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ R)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]];exact(Complete x R r t Live E Flow).
+destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Y1T x t written second Order(YdJ no_reads Yh3 p Pure x t r(Ydb _ _ _ _(proj1 M)R)E)D B Live).
- intros p f args Bad;discriminate. }
assert(FromWhile:forall p(x:state 64 F)q y,lchild p x q y ->YflQ p=true ->YflQ q=false ->y=dec_clock x).
{ intros p x q y E;destruct E;cbn[YflQ];intros;congruence. }
pose proof(FromWhile _ _ _ _ Edge eq_refl eq_refl)as Step.
subst iter;exact(Y1T h _ written second Order eq_refl eq_refl eq_refl Head).
Qed.
End QcSx.
Module QcSy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import words.
Import QbKj QbLw QbM0 QbF9 QaM QsI QQJ Qbe QbLm QaT Qby QbLp QbLq QbLv QbLk QbMY QbMW Qas QyN QQs Qbf Qae QnC QeS QG QY Qaf QJ Qaq Qe0 QU Qca QF4 Qb1Z QQ QN QT Qac Qaw Qah QKD QbJ9 Qmv Qat Qa9 QbJX QbJa Qdx Qfz Qab QbJc Qw3 QHK QpI QRD QdY QeI QbJe QbK2 QbK3 QbK4 QbKA QC9 Q8O QbJi QbLt QbMS QbLx QAl QbP QCr Qar QbMU QbJ2 QamF Qq3 QbJY QcSv QcSw QcSx QbLh QbMV QbMX QbMZ QcSq QcSr QaU SiteTracker QcK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Opaque arithmetic_reader arithmetic_read_only Yfm.
Definition YiOj {F}:=YiOO(@Yfs4 F)(@YflV F)(@Yfr1 F).
Definition YiOk {F}:=YiOO(@YfsH F) (@YfsE F)(@YfsF F).
Lemma YiOl {F}(en gate:state 64 F)written second:YiOj en ->lreach YcL en YkE gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yfrx gate written second.
Proof.
intros Inputs Pre Order W S site f xs u b ls rt Path Q Here Ent.
unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
destruct K as[<-|[<-|[<-|[<-|[]]]]].
4:{ pose proof(Ygi _ _ _ _ _ _ Path Here)as Bad;rewrite no_loop_get_account in Bad;contradiction. }
all:lazymatch type of Here with YJ _ ?f _=>pose proof(Inputs gate written second Pre Order W S site f xs ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here ltac:(discriminate))as Source;change(Yfs1 YkE gate site f xs written second)in Source;exact(Source u b ls rt Path Ent)end.
Qed.
Theorem YiOm {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->(forall key,List.In key YBY ->YiN start key) ->(forall v,reached YcL en Yw0 v ->YZ v) ->Yflg en ->YiOj en ->forall gate written second,lreach YcL en YkE gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,Yfjl f=true ->YqE f=false ->YJ site f xs ->f<>strlit "htab_set" ->Yhc YkE gate(fun t=>Yjf t written second)site f xs.
Proof.
intros ActiveEv EvLo EvHi Ms Base Root Zero Constants Arena Rows Sources gate written second Prefix Order W S site f xs Writer Fee Here OtherSetter.
specialize(Sources gate written second Prefix Order W S site f xs Writer Fee Here).
destruct(classic(f=strlit "warm_address"))as[->|Other].
2: { specialize(Sources Other);destruct(bool_decide(f=strlit "get_code"))eqn:Code.
2: { destruct(bool_decide(f=strlit "htab_set"))eqn:Setter.
2: { destruct(bool_decide(f=strlit "recover_authority"))eqn:Recovery.
2:{ destruct(account_query f)eqn:Q.
2:{ destruct(bool_decide(f=strlit "increment_nonce"))eqn:N.
2:{ pose proof(Yfs7 f Writer Fee Q Other Code Setter Recovery N)as ->.
intros u b ls rt r t Path Pair Ent Run Good.
pose proof(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Prefix)ToB))as Full.
destruct(Sources u b ls rt Path Ent)as(tx&Ts&Pub&Get&Commit).
destruct(YfVo en u site xs b ls rt(YN _ _(proj1 Ms)_ _ Root) (reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Prefix)(Y8 _ _ _ _ Path))Here Ent)as(-> &ptr&n&Ptr&Len&_).
refine(YiOM start _ t written second tx ptr n r Ms Base Full(YfnN start en gate written Ms Base Root Prefix W)ltac:(lia)Ts Ptr Len Pub _ Commit(Y1T u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)Run Good).
intros x V;exact(Yfr2 start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
apply bool_decide_spec in N;subst f;intros u b ls rt r t Path Pair Ent Run Good.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Prefix))as At.
pose proof(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(reached_trans _ _ _ _ _ _ At ToB)as Full.
destruct(Sources u b ls rt Path Ent)as(Get&Commit).
pose proof(entry_body _ _ _ _ _ _(Ydb _ _ _ _(YN _ _(proj1 Ms)_ _ At)Path)Ent)as Id.
change(b=Yh guestFn_increment_nonce)in Id;subst b.
refine(YfrD _ t written second r(path_mapped _ _ _ _ Ms Full)(eq_trans(YR6 _ _ _ _ Full)Base)ltac:(lia) (Y1T u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)_ Commit Run Good).
intros x V;exact(Yfr2 start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W(reached_trans _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Prefix))as At.
intros u b ls rt r t Path Pair Ent Run Good.
refine(Yfr0 _ gate written second 5(path_mapped _ _ _ _ Ms At) (eq_trans(YR6 _ _ _ _ At)Base)ltac:(lia)f site xs u b ls rt r t(Yfs2 f Q)(Y8 _ _ _ _ Path)Here Ent _ Pair Run Good).
pose proof(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
exact(Yfr2 start en gate _ written second f b Ms Base Root Constants Arena Prefix W ToB Q(entry_body _ _ _ _ _ _(Ydb _ _ _ _(YN _ _(proj1 Ms)_ _ At)Path)Ent) (Sources u b ls rt Path Ent)). }
apply bool_decide_spec in Recovery;subst f.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Prefix))as At.
exact(Yfjt _ gate site xs written second(path_mapped _ _ _ _ Ms At) (eq_trans(YR6 _ _ _ _ At)Base)ltac:(lia) (YfnO start en gate site xs written second Ms Base Root Prefix W Zero Here)). }
apply bool_decide_spec in Setter;contradiction. }
apply bool_decide_spec in Code;subst f.
exact(YflW YkE gate site xs written second(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Prefix)))ltac:(lia)Sources). }
intros u b ls rt r t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ Ms Root)as M.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _(Yqu _ _ _ _ _ _ Prefix Path)))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
unfold bodyof in Id;rewrite warm_address_lookup in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct Pair as(hp&a&d&H&A&Cap&Group).
destruct(Rows site u xs _ ls rt(Y8 _ _ _ _(Yqu _ _ _ _ _ _ Prefix Path))Here Enter)as(h&child&warm&Heap&Limit&Ev&Slot&Ready&AwayRows).
assert(Eq:h=hp)by(change(Yn u h)in Heap;unfold Yn in H,Heap;rewrite H in Heap;now injection Heap).
subst h.
pose proof(AwayRows gate written second a d Prefix Path W S Group)as Peers.
assert(Ge:Yeq e hp(Yur YnM written)[auth_row written a;auth_row second d]).
{ apply(YyO u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
exact(warm_peer_frame e t child warm hp written second a d r Mu Ev Slot Ready H A Cap Ge Peers Run Good).
Qed.
Local Opaque bodyof.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YiOn input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->YiOk en ->YiOj en.
Proof.
intros D start Root Raw gate written second Prefix Order W S site f xs Writer Fee Here Other.
specialize(Raw gate written second Prefix Order W S site f xs Writer Fee Here Other).
assert(Query:forall b e,reached YkE gate b e ->YfsF b e written second ->Yfr1 b e written second).
{ intros b e Visit(Setters&Codes);split;[exact Setters|].
intros v hp a d Code H Pair;exact(YfqZ input ctxt s0 k en gate written second _ v a d D Root Prefix W(reached_trans _ _ _ _ _ _ Visit Code)(Codes _ _ _ _ Code H Pair)). }
assert(Into:forall u b ls rt,lreach YkE gate site u ->QJ.entry_call u f xs b ls rt ->reached YkE gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Journal:forall p x,reached YkE gate p x ->YfsG x written).
{ intros p x At log J;exact(Yfs9 start en gate x written p log(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)) (Qaw.Yaa _ _ _ D)Root Prefix W At J). }
cbv beta iota zeta delta[YiOk YiOj YiOO]in Raw|- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
exact(YfqZ input ctxt s0 k en gate written second _ _ a d D Root Prefix W(Into _ _ _ _ Path Ent) (Raw u b ls rt Path Ent hp a d H Pair)).
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+intros u b ls rt Path Ent;exact(Query _ _(Into _ _ _ _ Path Ent)(Raw _ _ _ _ Path Ent)).
+destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
*apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Raw _ _ _ _ Path Ent)as(Get&Commit);split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
*pose proof(Yfs7 f Writer Fee Account Other Code)as Last.
specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Raw _ _ _ _ Path Ent)as(tx&Ts&Pub&Get&Commit).
exists tx;split;[exact Ts|split].
{ intros v x tab hash V Hash X Key Slot;apply(Pub v x tab hash V Hash X Key Slot);eapply Journal.
exact(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)(reached_trans _ _ _ _ _ _ V X)). }
split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
Qed.
Theorem YiOo input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->YfsM en ->YiOP en ->YiOk en.
Proof.
intros D start Root Reads Mut gate written second Pre Order W S site f xs Writer Fee Here Other.
destruct(Reads gate written second Pre Order W S)as(Accounts&Codes).
specialize(Mut gate written second Pre Order W S site f xs Writer Fee Here Other).
assert(Into:forall u b ls rt,lreach YkE gate site u ->QJ.entry_call u f xs b ls rt ->reached YkE gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Query:forall name e,account_query name=true ->reached YkE gate(bodyof name)e ->YfsF(bodyof name)e written second).
{ intros name e Ok At;apply(YfsL input ctxt s0 k en gate written second name e D Root Pre W ltac:(lia)At Ok);split.
- intros g u I Path;exact(Accounts g u I(reached_trans _ _ _ _ _ _ At Path)).
- intros u hp a d Path;exact(Codes u hp a d(reached_trans _ _ _ _ _ _ At Path)). }
assert(C:code gate=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Pre))).
cbv beta iota zeta delta[YiOP YiOk YiOO]in Mut|- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
pose proof(entry_body _ _ _ _ _ _(Ydb _ _ _ _ C Path)Ent)as Id;change(b=getcode)in Id;subst b.
apply(Codes _ hp a d(Into _ _ _ _ Path Ent)H).
apply(YyO u _ hp hp _ _ Pair(N.le_refl _)eq_refl eq_refl);reflexivity.
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+intros u b ls rt Path Ent;pose proof(entry_body _ _ _ _ _ _(Ydb _ _ _ _ C Path)Ent)as ->.
exact(Query f _ Account(Into _ _ _ _ Path Ent)).
+destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
*apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Mut _ _ _ _ Path Ent)as(_&Commit);split;[|exact Commit].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
*pose proof(Yfs7 f Writer Fee Account Other Code)as Last;specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Mut _ _ _ _ Path Ent)as(tx&Ts&Pub&_&Commit).
exists tx;split;[exact Ts|split;[exact Pub|split;[|exact Commit]]].
intros x At;exact(Query(strlit "get_account")x eq_refl(reached_trans _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
Qed.
Theorem YiOp {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) -> (forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL en Yw0 v ->YZ v) ->Yflg en ->YiOj en ->forall gate written second site s xs,lreach YcL en YkE gate ->lreach YkE gate site s ->YfjY site=true ->YJ site(strlit "htab_set")xs ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yjf gate written second ->Yjf s written second/\ forall b ls rt tab key,QJ.entry_call s(strlit "htab_set")xs b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "t")tab ->Ya s(strlit "authority")key ->YyK s tab<=w2n key.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Prefix))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose(P:=fun x:state 64 F=>Yjf x written second).
assert(Codes:forall q args,YJ q(strlit "get_code")args ->YflV YkE gate q args written second).
{ intros q args Call;exact(Inputs gate written second Prefix Order W S q(strlit "get_code")args ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Call ltac:(discriminate)). }
pose proof(YiOl en gate written second Inputs Prefix Order W S)as Queries.
assert(Rules:forall iter,lreach YkE gate YiOa iter ->P iter -> (forall p,Yfjo p=true ->ProofBatch0063.Qfz.Yyn YiOa iter P p) /\ (forall p f args,Yfjp f=true ->YJ p f args ->Yhc YiOa iter P p f args)).
{ intros iter Iter Initial.
refine(Yfjq start iter YiOa written second M(reached_trans _ _ _ _ _ _ Gate(Y8 _ _ _ _ Iter))ltac:(lia)_).
intros q f args Write Call u b ls rt r t LocalPath Pair Ent Run Good.
pose proof(Yqu _ _ _ _ _ _ Iter LocalPath)as Full.
destruct(classic(f=strlit "htab_set"))as[->|Other].
- exact(proj1(YflR start gate q args written second M Base Gate Order W S Call u b ls rt r t Full Pair Ent Run Good(fun tab key=>YiOd start en gate iter u ev written second q args b ls rt tab key M Base Root Ev Low Room Prefix Warm W S Zero Order Call Iter Initial LocalPath Cs Arena Queries Codes Ent))).
- destruct(YqE f)eqn:Fee.
+exact(proj1(Yfru en gate ev written second written q f args(path_mapped _ _ _ _ M Root)Ev Low Room Prefix ltac:(lia)(or_introl eq_refl)Fee u b ls rt r t Full Pair Ent Run)).
+exact(YiOm start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second Prefix Order W S q f args Write Fee Call Other u b ls rt r t Full Pair Ent Run Good). }
destruct iteration_traversal_checks as(_&_&Only&_&Inside&Check&Scope).
assert(Each:forall iter,lreach YkE gate YiOa iter ->P iter).
{ intros iter Visit;apply(YiOi gate iter written second Mg ltac:(lia)Init);[|exact Visit].
intros x At r t Initial Run Flow;destruct(Rules x At Initial)as(Leaves&Calls).
exact(YEx YiOa x P Yfjo Yfjp(path_mapped _ _ _ _ Mg(Y8 _ _ _ _ At)) (fun x y _=>Y1T x y written second ltac:(lia))Leaves Calls Check r t Initial Run Flow). }
destruct(Y5H YiOe YfjY YkE gate s site Inside Path Mark)as(body&iter&Bind&Visit&LocalPath).
assert(In:List.In body(List.filter YiOe(subs YkE)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]].
pose proof(Each iter Visit)as Initial;destruct(Rules iter Visit Initial)as(Leaves&Calls).
split.
2:{ intros b ls rt tab key Ent T K;exact(YiOd start en gate iter s ev written second site xs b ls rt tab key M Base Root Ev Low Room Prefix Warm W S Zero Order Here Visit Initial LocalPath Cs Arena Queries Codes Ent T K). }
exact(YfjX YiOa iter P(fun x y=>Y1T x y written second ltac:(lia))Yfjo YfjY Yfjp site s(path_mapped _ _ _ _ Mg(Y8 _ _ _ _ Visit))Check Scope Leaves Calls Initial LocalPath Mark).
Qed.
Theorem YiOq {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) -> (forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL en Yw0 v ->YZ v) ->Yflg en ->YiOj en ->Yfja en.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
exact(proj1(YiOp start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init)).
Qed.
Lemma YiOr {F} root(start:state 64 F)lower:lower<=clock(snd(evaluate(root,start))) ->forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaP _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma YiOs {F}(en:state 64 F)lower:lower<=clock(snd(evaluate(YcL,en))) ->YiOR lower en ->YiOR 0 en.
Proof.
intros End(R&Old&J0&Dt&Wm).
pose proof(YiOr _ _ _ End)as Time.
split;[|split;[|split;[|split]]].
- intros gate g u A B _ C.
exact(R gate g u A B(Time _ _(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ A)B))C).
- unfold YiOQ in*.
intros gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
pose proof(Y8 _ _ _ _ Gate)as G.
destruct(bool_decide(f=strlit "get_code"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "htab_set"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:?;[exact Old|].
destruct(account_query f)eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nc.
+intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q&C);split;[exact Q|].
pose proof(reached_trans _ _ _ _ _ _ G(Y8 _ _ _ _ At))as Site.
assert(Fun:f=strlit "increment_nonce")by(apply bool_decide_spec in Nc;exact Nc).
rewrite Fun in Here.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
intros x X _;exact(C x X(Time _ _(reached_trans _ _ _ _ _ _ Run X))).
+intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx&Ts&J&Q&C).
pose proof(reached_trans _ _ _ _ _ _ G(Y8 _ _ _ _ At))as Site.
assert(Fun:f=strlit "set_code")by(eapply Yfs7;eassumption).
rewrite Fun in Here.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
*intros v x tab hash V H X K T _;exact(J v x tab hash V H X K T(Time _ _(reached_trans _ _ _ _ _ _ Run(reached_trans _ _ _ _ _ _ V X)))).
*intros x X _;exact(C x X(Time _ _(reached_trans _ _ _ _ _ _ Run X))).
- intros u At _;exact(J0 u At(Time _ _ At)).
- intros u At _;exact(Dt u At(Time _ _ At)).
- intros site u xs b ls rt At Here Enter e _.
exact(Wm site u xs b ls rt At Here Enter(Time _ _(Ybz _ _ _ _ _ _ _ _ _ At Here Enter))).
Qed.
End QcSy.
Module QcSz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QnC QJ SiteTracker Qe0 QF4 Qb1Z QN QT.
Import extra.
Import Qmv Qat Qa9 QbJX Qdx Qab QHK QpI QhA QbJ2 QnC QcK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH QJ QN QT QfF QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgk.
Import QyN SiteTracker.
Import QaX QzZ QbLk Qas.
Import QVk.
Local Opaque evaluate Yi guestAst.
Import QaU SiteTracker QcK.
Import panProps.
Import Lia.
  Lemma writer_clock {F} root(start:state 64 F)lower:lower<=clock(snd(evaluate(root,start))) ->forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaP _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
End QcSz.
Module QcT0.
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
Import QAw.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH QaA.
Import SourceSemantics.
Import QiB Qdx Qap Qdg Qav Qbs.
Import asm.
Import panLang.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QPj.
Import QCX QaEp QacD Ql4.
Import QyN Q6p Qbd Qc0 QaU QaA Qad9.
Import Lia.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiOt {F}(en t:state 64 F)rv:evaluate(Yd2P,en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en.
Proof.
change(evaluate(Seq Skip(Seq Yd6o Yd6p),en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en).
rewrite Y6D;intro Run.
pose proof(YdAK _ _ _ _ _ _ Run)as NZ.
destruct(YdO _ _ _ _ _(fun s z w E=>no_return_sound(Yd6o,s)eq_refl _ _ E w eq_refl)Run)as(mid&Call&Rest).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&rt&v&u&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock u<=clock en-1)in T.
pose proof(evaluate_clock _ _ _ _ Rest)as L;change(clock t<=clock u)in L;lia.
Qed.
Lemma YiOu:no_return depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiOv {F}(en fin entry:state 64 F)rv:code en=Yi ->evaluate(Ya4,en)=(Some(panSem.Return rv),fin) ->reached Ya4 en YcL entry ->clock fin+1<=clock(snd(evaluate(YcL,entry))).
Proof.
intros C Run At.
destruct delegation_body_cut as(Closed&Init&End).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init End At)as(site&x&Call&R&Sub).
rewrite depth_message_origin in R,Run;rewrite Y6D in Run.
destruct(Ya3 _ _ _ _ R)as[(<- &_)|(a&u&Edge&Tail)];[discriminate Call|];inversion Edge;subst.
- rewrite(YaR _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail)in Call;discriminate.
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&v&E&Path)];[discriminate Call|].
unfold YbpP in E,Run;inversion E;subst.
destruct(Yd6l false _ _ _ _ _ _ _ Run)as(val1&z1&Read1&Body1& ->).
match goal with H:eval en _=Some _|- _=>rewrite H in Read1;injection Read1 as<- end.
rewrite depth_environment_shape in Path,Body1.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&v&Step&More)];[discriminate Call|];inversion Step;subst.
destruct(Yd6l false _ _ _ _ _ _ _ Body1)as(val2&z2&Read2&Body2& ->).
match goal with H:eval(set_var _ _ _)_=Some _|- _=>rewrite H in Read2;injection Read2 as<- end.
destruct(Ya3 _ _ _ _ More)as[(<- &_)|(q&v&Step' &Rest)];[discriminate Call|];inversion Step';subst.
+destruct(YdO _ _ _ _ _(fun s z w E=>no_return_sound(depth_authorizations,s)YiOu _ _ E w eq_refl)Body2)as(after&Auth&Suffix).
pose proof(YiOt _ _ _ Suffix)as Tick.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Rest Sub))as B.
rewrite Auth in B;exact(N.le_trans _ _ _ Tick B).
+assert(Code:code v=Yi)by(match goal with H:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end).
pose proof(YaR _ _ nested_delegation_excluded _ _ _ _ Code dispatch_suffix_excludes Rest)as No;rewrite No in Call;discriminate Call.
Qed.
End QcT0.
Module QCS.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx Qd0 QJ Qaq Qbo Qaj QN SiteTracker Qf0 QaV.
Open Scope N_scope.
Import QQ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq.
Open Scope N_scope.
Import QN QT QaU Qbo QaV QcK.
Import QpI SiteTracker Qdx Qab Qaj.
Local Opaque evaluate Yi guestAst.
  Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YJ a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->cut<=clock t ->P call ->P t.
Lemma lexical_done p s o t:Yfm phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Ms.
refine(YEx p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(YaP _ _ _ _(Y8 _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(Yqu _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(Yqu _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia) (Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(Y8 _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
Definition YiOw q u:=exists a v,phrase a=true/\lreach root en a v/\cut<=clock v/\P v/\reached a v q u.
Definition YiOx q u:=exists a v f xs b ls rt,callee f=true/\lreach root en a v/\YJ a f xs/\ QJ.entry_call v f xs b ls rt/\let call:=set_locals ls(dec_clock v)in cut<=clock call/\P call/\reached b call q u.
Theorem YiOy q u:Yfm phrase callee root=true ->P en ->reached root en q u ->cut<=clock u -> (lreach root en q u/\Yfm phrase callee q=true/\P u) \/YiOw q u \/YiOx q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Edge];intro Cut;[left;split;[apply lr0|auto]|].
pose proof(child_clock _ _ _ _ Edge)as Le.
destruct(IH ltac:(lia))as[(Lex&Ok&Ps)|[(a&v&Hit&Lex&Cv&Pv&In)|(a&v&f&xs&b&ls&rt&Hit&Lex&Here&Enter&Cv&Pv&In)]].
2:{ right;left;exists a,v;split;[exact Hit|split;[exact Lex|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]. }
2:{ right;right;exists a,v,f,xs,b,ls,rt;split;[exact Hit|split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]]]. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(phrase p)eqn:Hit.
{ right;left;exists p,s;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Ps|exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge)]]]]. }
destruct(YdNC _ _ _ _ Edge)as[Step|(f&xs&ls&rt&Here&Enter& ->)].
2:{ right;right;exists p,s,f,xs,q,ls,rt;split.
- destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yfm]in Ok;rewrite Hit in Ok.
+lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
+apply andb_true_iff in Ok;exact(proj1 Ok).
- split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cut|split;[exact(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)|apply reached_root]]]]]. }
left;split;[exact(lrs _ _ _ _ _ _ Lex Step)|].
pose proof Step as Step0;destruct Step;cbn[Yfm]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[Yfm];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(YfU p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(Ybz _ _ _ _ f args _ _ _ At(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(YI _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
End QCS.
Module QcT1.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ QN SiteTracker Qf0.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QG QJ.
Open Scope N_scope.
Import QN QT QcK.
Import QpI SiteTracker Qdx Qab.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
Import Q81.
Local Opaque evaluate Yi guestAst.
  Lemma YiOz {F} p q(s:state 64 F)r u:reached(Seq p q)s r u ->r=Seq p q \/reached p s r u \/exists m,evaluate(p,s)=(None,m) /\reached q m r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;[right;left;exact In|right;right;eexists;split;eassumption].
Qed.
Lemma YiP0 {F} g p q(s:state 64 F)r u:reached(If g p q)s r u ->r=If g p q \/exists w,eval s g=Some(ValWord w) /\((w<>n2w 0/\reached p s r u) \/(w=n2w 0/\reached q s r u)).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in In;[apply bool_decide_spec in Z;right;auto|].
left;split;[intro E;subst w;vm_compute in Z;discriminate Z|exact In].
Qed.
Lemma YiP1 {F} x sh e p(s:state 64 F)r u:reached(Dec x sh e p)s r u ->r=Dec x sh e p \/exists val,eval s e=Some val/\sh=shape_of val/\reached p(set_var x val s)r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|auto].
Qed.
Lemma YiP2 {F} key sh f args tail(s:state 64 F)r u:reached(DecCall key sh f args tail)s r u ->r=DecCall key sh f args tail \/exists b ls rt,QJ.entry_call s f args b ls rt/\ (reached b(set_locals ls(dec_clock s))r u \/exists val z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\shape_of val=rt/\reached tail(set_var key val(set_locals(locals s)z))r u).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;do 3 eexists;(split;[eassumption|]);[left;exact In|right;do 2 eexists;repeat split;try eassumption].
Qed.
Lemma YiP3 {F} dst f args(s:state 64 F)r u:reached(Call(Some(dst,None))f args)s r u ->r=Call(Some(dst,None))f args \/exists b ls rt,QJ.entry_call s f args b ls rt/\reached b(set_locals ls(dec_clock s))r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;do 3 eexists;split;eassumption.
Qed.
Lemma YiP4 {F} k x e(s:state 64 F)r u:reached(Assign k x e)s r u ->r=Assign k x e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Lemma YiP5 {F} (s:state 64 F)r u:reached Skip s r u ->r=Skip.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Lemma YiP6 {F} e(s:state 64 F)r u:reached(panLang.Return e)s r u ->r=panLang.Return e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
End QcT1.
Module QcT2.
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
Import SourceSemantics Parameters.
Import Qbg QZ QbJO QyN Qq3 SiteEm SiteTracker QJ QQ QT QN QnC QcT1 Q3u QbNB Qr8 QcK Qav QbJD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Definition YiP7(q:prog 64):bool:=Yfug q|| (bool_decide(List.length(ep_subs q)=List.length(ep_subs(YN0 true))) &&bool_decide(ep_callees q=ep_callees(YN0 true))).
Definition YiP8:=match destroy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YiP9:=match YiP8 with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_guard:=match YiP9 with Seq p _=>p|_=>panLang.Skip end.
Definition destroy_rest:=match YiP9 with Seq _ p=>p|_=>panLang.Skip end.
Definition YiPA:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(Ypj f))l))[strlit "htab_get"].
Definition in_lookup(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YiPA.
Lemma YiPB:forallb(YaD YiP7 in_lookup)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_shape:destroy=Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]))YiP8.
Proof. reflexivity. Qed.
Example lookup_shape:YiP8=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]YiP9.
Proof. reflexivity. Qed.
Example after_shape:YiP9=Seq destroy_guard destroy_rest.
Proof. reflexivity. Qed.
Example guard_shape:destroy_guard=If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Proof. reflexivity. Qed.
Example destroy_plain:forallb(fun q=>negb(YiP7 q))[destroy;YiP8;YiP9;destroy_guard;panLang.Return(panLang.Const(n2w 0));panLang.Skip]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_returns {F}(s m:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)=(None,m) ->False.
Proof.
intros Miss Run;rewrite guard_shape in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite Miss in Run.
change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(@None(panSem.result 64),m))in Run;discriminate Run.
Qed.
Theorem YiPC {F}(s:state 64 F)q u:mapped s ->Y5g s ->reached destroy s q u ->YiP7 q=true ->False.
Proof.
intros M(ts&tab&Ts& (Dom&Stored) &Empty)At Want.
pose proof destroy_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1&P2&P3&P4&P5&P6&_).
rewrite destroy_shape in At;destruct(YiP1 _ _ _ _ _ _ _ At)as[Eq|(v&LoadedValue&_&In)].
{ rewrite<-destroy_shape in Eq;rewrite Eq in Want;rewrite Want in P1;discriminate P1. }
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold Yl in Stored;rewrite Stored in LoadedValue;injection LoadedValue as<-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in*.
rewrite lookup_shape in In;destruct(YiP2 _ _ _ _ _ _ _ _ In)as[Eq|(pc&ls&rt&Enter&In1)].
{ rewrite<-lookup_shape in Eq;rewrite Eq in Want;rewrite Want in P2;discriminate P2. }
assert(C:panSem.code entry=Yi)by exact(proj1 M).
destruct In1 as[In1|(old&z&Get&_&_&In1)].
{ pose proof(YaR YiP7 in_lookup YiPB pc(set_locals ls(dec_clock entry))q u C(YeI YiP7 in_lookup YiPB entry(strlit "htab_get")_ pc ls rt C Enter ltac:(vm_compute;reflexivity))In1)as Y;rewrite Want in Y;discriminate Y. }
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
destruct(YdG entry(strlit "htab_get")_ pc ls rt _ _ _ 0%nat(strlit "t")(Var Local(strlit "outer"))C Enter Fn eq_refl eq_refl)as(w0& -> &V0&K0).
destruct(YdG entry(strlit "htab_get")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))C Enter Fn eq_refl eq_refl)as(w1&_&_&K1).
assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply YaS).
rewrite T in V0;injection V0 as<-.
pose proof(YcyP(set_locals ls(dec_clock entry))z tab(ValWord w1)old C K1 K0 Empty Get)as ->.
set(cont:=set_var(strlit "m")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals entry)z))in*.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite after_shape in In1;destruct(YiOz _ _ _ _ _ In1)as[Eq|[In2|(m&Run&_)]].
- rewrite<-after_shape in Eq;rewrite Eq in Want;rewrite Want in P3;discriminate P3.
- rewrite guard_shape in In2;destruct(YiP0 _ _ _ _ _ _ In2)as[Eq|(w&_& [(_&In3)|(_&In3)])].
+rewrite<-guard_shape in Eq;rewrite Eq in Want;rewrite Want in P4;discriminate P4.
+rewrite(YiP6 _ _ _ _ In3)in Want;rewrite Want in P5;discriminate P5.
+rewrite(YiP5 _ _ _ In3)in Want;rewrite Want in P6;discriminate P6.
- exact(guard_returns _ _ Miss Run).
Qed.
Example delete_is_a_write:YiP7(YN0 true)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YiPD {F}(s u:state 64 F):mapped s ->Y5g s ->reached destroy s(YN0 true)u ->False.
Proof. intros M E At;exact(YiPC s _ u M E At delete_is_a_write). Qed.
Theorem YiPE {F}(s u:state 64 F)site:mapped s ->Y5g s ->reached destroy s site u ->Yfug site=true ->False.
Proof. intros M E At K;refine(YiPC s site u M E At _);unfold YiP7;rewrite K;reflexivity. Qed.
End QcT2.
Module QcT3.
Import QcSr QcSy Q3u QcT2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbKA QbMb QbJY QbNB Qam QbMc QbJR QbJV QbJU QbJQ QyN QbJD QJ Qaf QG QaR QaE QQ QT QN QY Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import QbNE QbNF.
Definition YiPF {F}(en:state 64 F):= (forall u,reached YcL en(YN0 false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\ (forall writer,reached YcL en(Yh guestFn_destroy_storage)writer ->Y5g writer) /\ Yflg en/\YiOk en/\ (Yful en(fun _=>True) \/Yfuj en/\Yful en(fun x=>x<>Ybc(strlit "ts")40)).
Import SourceSemantics Parameters.
Import Qmf Qaw Qah QAl QCr Qar.
Theorem YiPG input ctxt s0 k en ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 -> (forall v,reached YcL en Yw0 v ->YZ v) ->Yfsw en ->YiPF en ->YfjE en.
Proof.
intros D start Root Active Low Room Arena Seed(Journal&Destroy&Warm&Nonfee&Insert);assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D));pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(Yfsy input ctxt s0 k en D Root Seed)as Keys.
pose proof(YiOq start en ev Active Low Room M(Yaa _ _ _ D)Root(YHD _ _ D)(QAl.YXh _ _ _ _ D)Arena Warm(YiOn input ctxt s0 k en D Root Nonfee))as Carry;split.
- intros del u At;destruct del.
+destruct(Yft1 en u(proj1 Me)At)as(writer&Prior&Path).
exfalso;exact(YiPD writer u(path_mapped _ _ _ _ Me Prior)(Destroy writer Prior)Path).
+destruct(Journal u At)as(bs&tx&msg&fence&first&owns&log&Rows&Own&G).
exact(YfjS en u bs tx msg fence first owns log(proj1 Me)At Rows Own G).
- intros site s xs b ls rt Visit H Fw S R Enter.
destruct(classic(exists k v,xs=[Ybc(strlit "ev")168;k;v]))as[(k1&v& ->)|Cold].
{ exact(Yfli start en s site k1 v b ls rt M Root Warm Visit H Enter). }
destruct(classic(exists key value,xs=[Ybc(strlit "ts")40;key;value]))as[CodeMark|NoCode].
{ destruct CodeMark as(key&value& ->);destruct Insert as[Legacy|(Rows&_)].
- apply(YfjV en s site _ b ls rt Me Visit H Fw S R Enter).
intros x key' value' [= <- <- <-];apply(Legacy site s _ key value b ls rt Visit H Fw S R Enter).
+destruct site;try contradiction;destruct H as[-> ->];reflexivity.
+discriminate.
+discriminate.
+exact Logic.I.
- exact(Yfuk input ctxt s0 k en site s key value b ls rt D Root Rows Visit H Enter). }
apply(YfjV en s site xs b ls rt Me Visit H Fw S R Enter).
intros x key value ->;destruct(classic(x=Ybc(strlit "ts")24))as[->|Other].
+assert(Mark:Yfug site=true)by(destruct site;try contradiction;destruct H as[-> ->];reflexivity).
destruct(Yfsz Yfug en s site(proj1 destruction_mark_scope)(proj2 destruction_mark_scope) (proj1 Me)Visit Mark)as(w&Hit&Path).
exfalso;exact(YiPE w s site(path_mapped _ _ _ _ Me Hit)(Destroy w Hit) (SiteTracker.Y8 _ _ _ _ Path)Mark).
+destruct(YfjY site)eqn:Pair.
2:{ assert(ColdRow:x<>Ybc(strlit "ev")168)by(intros ->;apply Cold;eauto).
destruct Insert as[Legacy|(_&Rows)].
- exact(Legacy site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow Logic.I).
- apply(Rows site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow);intros ->;apply NoCode;eauto. }
pose proof(Yfjc site x key value H Pair)as LocalArg.
destruct LocalArg as(name& -> &N);exact(Yfjb input ctxt s0 k en site s name key value _ D Root Keys Carry Visit H S R N).
Qed.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbKA QbMb QbJY QbNB Qam QbMc QbJR QbJV QbJU QbJQ QyN QbJD QJ Qaf QG QaR QaE QQ QT QN QY Qac QbNE.
Import QbLk QbNF SiteTracker.
Import QbNG.
Theorem YiPH {F}(en:state 64 F):code en=Yi -> (forall u,reached YcL en(YN0 false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) -> (forall writer,reached YcL en(Yh guestFn_destroy_storage)writer ->Y5g writer) ->Yflg en ->YiOk en ->Yfuj en ->Yfun en ->YiPF en.
Proof.
intros C Journal Destroy Warm Physical Code Account.
exact(conj Journal(conj Destroy(conj Warm(conj Physical(or_intror(conj Code(Yfuo en C Account))))))).
Qed.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QVk QbNG QbNE QyN QbLk Qas QaR QG Qaf QJ SiteTracker QT QN.
Import QbNF QbNB QbKA QbJD QaE QbJQ Qah QQ QY.
Import finite_map.
Import QcSo.
Theorem YiPI input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->YiOB en ->YiOP en -> (forall u,reached YcL en(YN0 false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\ owns log YP/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) -> (forall writer,reached YcL en(Yh guestFn_destroy_storage)writer ->Y5g writer) ->Yflg en ->YiPF en.
Proof.
intros D start Root Cats Mut Journal Destroy Warm.
pose proof(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(YiOC en C Cats)as(Reads&Accounts&Codes).
exact(YiPH en C Journal Destroy Warm(YiOo input ctxt s0 k en D Root Reads Mut)Codes Accounts).
Qed.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qv7 Qag Qcu QaG Qap QbNF QbJR QbJO QbQo QyN QbJD QY QJ Qaf QG QcK QbFD QQ QN QT QbFE Qac Qaw Qah Qdg QZ QF4 QaF2 Qar QCr Q4J QcI Q17 QbP1 QcS Qch Q0u QR4 QSm Q6p QaH.
Definition YiPJ {F}(en:state 64 F):=forall ev msg te count,YF en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yl en msg 8=panSem.Word te ->Yl en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached Ya4 en YcL entry ->Yg05 en msg/\YiPF entry.
Theorem YiPK input ctxt s0 k en entry ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiPJ en ->reached QG.entry_call start Ya4 en ->reached Ya4 en YcL entry ->YZ en ->YF en ev ->scratchStart<=w2n ev ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->YeK(w2n addr)(globals en) -> (forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YfJ YcL entry addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order Away.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(YfAW en entry ev msg Me Ev Cells Message Deleg)as(te&count&Te&Count&Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient&Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yg06 en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(YfjF input ctxt s0 k entry D At(YiPG input ctxt s0 k entry ev D At Active Low(proj1 Cells) (fun v V=>YbrG start en v Yw0 M(Yaa _ _ _ D)Depth Arena(reached_trans _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
apply(YfW8 input ctxt s0 k entry ev addr D At Active High Away).
intros q u f xs b ls rt Visit Here Class Diff Enter;destruct(Ybq7 f Class)as[->|[->|Other]].
- exact(Ybq3 start u q xs b ls rt addr M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit)Here Enter High).
- exact(Ybq5 input ctxt s0 k entry q u xs b ls rt addr D At Visit Here Enter High).
- exact(Yg3o input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order(Yg3p entry(YN _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
End QcT3.
Module QcT4.
Import QcSr QcSy QcT3.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qaj Qap QbJO QyN QY QJ Qaf QG Q0u QcK QbFD QQ QT QbFE Qaw Qah Qdg QF4.
Open Scope N_scope.
Local Opaque evaluate.
Import Q4J Q17 Q0u QaH Qai QbQx Qr2 QcT0.
Open Scope N_scope.
Definition YiPL {F}(start:state 64 F)lower:=forall prep en,reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep Ya4 en ->Yx en=Yx prep -> (exists rv fin,evaluate(Ya4,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->YiPJ en.
Theorem YiPM input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg49 start(lower+1) ->Yg4A start(lower+1) ->YiOS start(lower+1) ->YiPL start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same(rv&fin&Result&Cut)ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YiOv en fin entry rv(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Step))Result Visit)as Bound.
assert(ClockEnd:lower+1<=clock fin+1)by lia.
destruct(YiOU entry(YiOs entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound) (Writers prep en entry At Step Same Visit)))as(Cat&Gate&J&Dt&W).
exact(YiPI input ctxt s0 k entry D(reached_trans _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(Yg42 input ctxt s0 k prep en lower ev msg te count D U P(Yg4C start(lower+1)M(Yaa _ _ _ D)U P Catalog Create)At Time Same Active Msg Te Cnt Pos).
Qed.
End QcT4.
Module QcT5.
Import QcSr QcSy QcT3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qaj Qap QbJO QyN QY QJ QG Q0u QcK QbFD QQ QT QbFE Qaw Qah Qdg QF4.
Open Scope N_scope.
Local Opaque evaluate.
Import Q4J Q17 Q0u QaH Qai QbQx Qr2 QaU.
Open Scope N_scope.
Definition Y3d {F}(start:state 64 F)lower:=forall prep en,reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep Ya4 en ->Yx en=Yx prep ->lower+1<=clock(snd(evaluate(preparation,prep))) ->YiPJ en.
Theorem YiPN input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg49 start(lower+1) ->Yg4A start(lower+1) ->YiOS start(lower+1) ->Y3d start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same ClockEnd ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YaP _ _ _ _ ToEntry)as Bound.
destruct(YiOU entry(YiOs entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound) (Writers prep en entry At Step Same Visit)))as(Cat&Gate&J&Dt&W).
exact(YiPI input ctxt s0 k entry D(reached_trans _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(Yg42 input ctxt s0 k prep en lower ev msg te count D U P(Yg4C start(lower+1)M(Yaa _ _ _ D)U P Catalog Create)At Time Same Active Msg Te Cnt Pos).
Qed.
End QcT5.
Module QhQ.
Import QcSr QaI.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import Qap QbJO QyN QJ QG Q0u QcK QbFD QT QbFE QF4.
Open Scope N_scope.
Local Opaque evaluate.
Import Q4J Q17 Q0u QaH Qai Qr2.
Open Scope N_scope.
Import QcT4 QcT5.
  Definition Yih {F}(start:state 64 F)lower:=Y3d start lower/\YiPL start lower.
Lemma Ym0 {F}(start:state 64 F)low high:low<=high ->Yih start low ->Yih start high.
Proof.
intros Le(Exit&Ret);split.
- intros prep en At Time Step Same E;exact(Exit prep en At ltac:(lia)Step Same ltac:(lia)).
- intros prep en At Time Step Same(rv&fin&Done&Last).
exact(Ret prep en At ltac:(lia)Step Same(ex_intro _ rv(ex_intro _ fin(conj Done(N.le_trans _ _ _ Le Last))))).
Qed.
Theorem YiPO input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg49 start(lower+1) ->Yg4A start(lower+1) ->YiOS start(lower+1) ->Yih start lower.
Proof.
intros D start U P Cat Create Sites.
exact(conj(YiPN input ctxt s0 k lower D U P Cat Create Sites) (YiPM input ctxt s0 k lower D U P Cat Create Sites)).
Qed.
  Theorem YiPP input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yg49 start(lower+1) ->Yg4A start(lower+1) -> (lower<=clock start ->YiOS start(lower+1)) ->Yih start lower.
Proof.
intros D start U P Cat Create Sites.
destruct(N.le_gt_cases lower(clock start))as[InRange|Past].
- exact(YiPO input ctxt s0 k lower D U P Cat Create(Sites InRange)).
- split;intros prep en At Time;pose proof(Yas _ _ _ _ At);lia.
Qed.
End QhQ.
Module QeW.
Import Lia.
Import Base.
Import string.
Import mlstring.
Import panSem panProps.
Import QG QJ Qig Qaq QaNE Q1W Qdt QcX QaV QaU QcK Qai.
Local Open Scope N_scope.
Local Opaque evaluate.
  Definition setter_tables_from {F}(start:state 64 F)(c:N):Prop:=forall en r fin,reached QG.entry_call start YaN en ->evaluate(YaN,en)=(r,fin) ->Yah r ->c<=clock fin+1 ->forall site s xs b ls rt,reached YaN en site s ->YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->c<=clock s ->forall field h tab key,YF7(set_locals ls(dec_clock s))field h tab key ->YcQN(set_locals ls(dec_clock s))tab \/Yd63(set_locals ls(dec_clock s))tab.
  Definition YiPQ {F}(start:state 64 F):Prop:=forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1).
Lemma setter_tables_up {F}(start:state 64 F)c d:c<=d ->setter_tables_from start c ->setter_tables_from start d.
Proof.
intros Le H en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter Time.
exact(H en r fin At Run Flow ltac:(lia)site s xs b ls rt Hit Here Enter ltac:(lia)).
Qed.
Lemma YiC {F}(start:state 64 F)c:setter_tables_from start c ->setter_tables_from start(c+1).
Proof. exact(setter_tables_up start c(c+1)ltac:(lia)). Qed.
Lemma setter_tables_untimed {F}(start:state 64 F)c:YfAZ start ->setter_tables_from start c.
Proof.
intros H en r fin At _ _ _ site s xs b ls rt Hit Here Enter _.
exact(H en site s xs b ls rt At Hit Here Enter).
Qed.
  Coercion setter_tables_untimed:YfAZ>->setter_tables_from.
Lemma YiPR {F} root(en fin s z:state 64 F)r q p:evaluate(root,en)=(r,fin) ->reached root en p s ->evaluate(p,s)=(q,z) ->clock fin<=clock z.
Proof. intros Run Hit Inner;pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Inner in T;exact T. Qed.
Lemma YiPS {F} root(en s z:state 64 F)q p:reached root en p s ->evaluate(p,s)=(q,z) ->clock(snd(evaluate(root,en)))<=clock z.
Proof. intros Hit Inner;pose proof(YaP _ _ _ _ Hit)as T;rewrite Inner in T;exact T. Qed.
Lemma YiPT {F} root(en fin s:state 64 F)r p:evaluate(root,en)=(r,fin) ->reached root en p s ->clock fin<=clock(snd(evaluate(p,s))).
Proof. intros Run Hit;pose proof(YaP _ _ _ _ Hit)as T;rewrite Run in T;exact T. Qed.
  Lemma call_above_exit {F} root(en fin s:state 64 F)r site f xs b ls rt:evaluate(root,en)=(r,fin) ->reached root en site s ->YJ site f xs ->QJ.entry_call s f xs b ls rt ->clock fin+1<=clock s.
Proof.
intros Run Hit Here Enter.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[q z]eqn:E.
pose proof(YiPR _ _ _ _ _ _ _ _ Run(Ybz _ _ _ _ _ _ _ _ _ Hit Here Enter)E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Z;change(clock z<=clock s-1)in Z.
destruct Enter as(vs&_&_&Tick);lia.
Qed.
Lemma timed_setter_frames {F}(start en fin:state 64 F)r c addr:setter_tables_from start c ->reached QG.entry_call start YaN en ->evaluate(YaN,en)=(r,fin) ->Yah r ->c<=clock fin+1 ->Yd65 en addr.
Proof.
intros Sites At Run Flow Exit site s xs b ls rt Hit Here Enter field h tab key Fields;left.
pose proof(call_above_exit _ _ _ _ _ _ _ _ _ _ _ Run Hit Here Enter)as T.
exact(Sites en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter ltac:(lia)field h tab key Fields).
Qed.
End QeW.
Module QcT6.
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
Import QAw QcK Q17.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import QiH QiB Qdx Qap Qdg Qch.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN Q0u QaEu QZJ Qar Q17.
Definition YiPU {F}(start en:state 64 F):=forall ev rec msg,reached QG.entry_call start Ya4 en ->Yre en ev rec ->w2n rec+104<=w2n ev ->Yer ev ->scratchStart<=w2n rec ->w2n msg+176<=scratchStart ->Yl en ev 112=panSem.Word msg ->YZ en ->YbqT en ev rec.
End QcT6.
Module Qfb.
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
Import Qml QcD Qju Qe5 QVT QeK QEU Qas QDW Qvo Qmj QaE QcF Qd3 QWi Qn9 QfJ Qux Qey QaR Qau Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yjw {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=let builder:=BuilderKeyBuffer buf in Y7 s bs tx msg fence first X/\ exists item address inner,YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg item/\ (forall c k,YV item c k ->YU log YP c k) /\ (forall b len,X b len ->forall c k,YV item c k ->YU b len c k) /\ YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner/\ (forall q,List.In q inner ->Yau(fun b len=>X b len \/YoH ws item b len)q).
Theorem YBw(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,Y7 s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcF s p b len ->owns b len/\w2n msg+176<=w2n b) ->Ycx s bs tx msg fence first frames ->w2n bs<=w2n log ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames).
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart) (owns&Own&Full)Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>(exists p r,List.In(p,r)frames/\YcF s p b len) \/YoH ws item b len).
assert(Clear:forall q,List.In q inner ->Yau X q).
{ intros q I.
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ exact(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size(or_introl(conj Res W))Seg). }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Yk9 s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YKA s hp q d size Rq Seg));lia. }
assert(Base:YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split.
- refine(YeA s bs tx msg fence first _ _ Own _).
intros b len(p&r&I&Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len(p&r&I&Rel)c k Seg.
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.
Theorem YiPV(t:S)bs pl rows n bo arr tx log buf msg fence first frames ws kb X:Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall p r,List.In(p,r)frames ->forall b len,YcF t p b len ->X b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t frames.
Proof.
intros(RT&item&address&next& (Placed&Prefix) &Gaps&Loc&High& (nextP& (rn&Data) &Floor) &Saved)Back.
pose proof(proj1 Prefix)as Live.
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(YG4 t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact Loc. }
split.
{ intros _ w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
intros c k Seg _;exact(High b len(Back p r I b len Rel)c k Seg). }
exists address,(w2n tx),nextP;split;[apply N.le_refl|split;[exists rn,next;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YE6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first next q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Yba t top h q r Q Ready Eq);subst q.
apply(Saved r I b len c k);[|exact Seg].
destruct Alloc as[(_&p&v&Hit&Rel)|(Above&w&it&Now&Part)].
- left;exact(Back p v Hit b len Rel).
- destruct(live_cache_unique t ws item w it Live Now)as(-> & ->).
right;right;exact Part.
Qed.
End Qfb.
Module Qpe.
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
Import Qhr Qml QcD QfK Qas QZ Qag QZl Qa3 QbJ QaW Qa6 Qlh Qbd Qaf QJ QbR Qk4 QfI Qux Qfb Qaxc QN Qau QG Qaz QayT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example loop_after_setup:YfA Yeg YeWq YeWp Yce=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YiPW input ctxt s0 k sys ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yce sys ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->Ya1 start ws/\exists kb,FLOOKUP(globals sys)YeE=Some(ValWord kb) /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe loop_after_setup Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(YfYv input ctxt s0 k st D Visit)as(key&world&Named&Other&Room).
exists key;split;[|rewrite Other in Ws;injection Ws as<-;exact Room].
rewrite(proj2(Yaf _ _(proj1(proj2(proj2 evm_startup_checks)))Yev st _ sys Cs eq_refl From));exact Named. }
destruct(Y7S input ctxt s0 k st D Visit)as(hp&other&bs&item&_&_&_&_&_&Work& (Name&_) &_).
rewrite Ws in Name;injection Name as<-;exact Work.
Qed.
Local Opaque guestAst Yi.
Theorem YiPX input ctxt s0 k x child rec frames bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yce x ->YaC x child rec frames ->w2n bs<=w2n log ->YsA start bs pl rows n bo arr tx log buf msg fence first x ->exists ws kb,Ya1 start ws/\ FLOOKUP(globals x)YeE=Some(ValWord kb) /\ Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb(YnF x((child,rec)::frames)).
Proof.
intros D start builder Site C Before(Full&Floor&Own&Order&Store).
pose proof(Store child rec frames C)as Entry.
destruct(proj1 Entry)as(ws&item&Loc&Placed&Cache&Group).
pose proof Group as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof Cache as(top&_&_&_&_&Name& (_&Tab) &_&Room&Ready).
destruct(YiPW input ctxt s0 k x ws D Site Name)as(Work&kb&Key&PW).
pose proof(Yk3 bs ltac:(lia))as KeyLo.
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child0&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,YoH ws item b len ->w2n ws<=w2n b/\(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(ready_segments_above x top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
exists ws,kb;split;[exact Work|split;[exact Key|]].
refine(YBw x bs pl rows n bo arr tx log buf msg fence first _ ws item kb Entry _(proj2(proj1(Ygt start x bs tx msg fence first Full Floor Own))child rec frames C)Before _).
- destruct Own as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len A;exact(conj(All child rec frames C p r J b len A)(Floor child rec frames C p r J b len A)).
- refine(YRo x ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+intros b len R;specialize(Band b len R);unfold YU;lia.
+intros b len R;specialize(Band b len R);unfold YU;lia.
Qed.
End Qpe.
Module Qod.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QdN Qhx Qgd BBCopy QpO QnU Qnp QcE Qaw Qb1 Qah Qpd QQ Qai QpJ QdL QpV QN Qgs QG Qrb QqJ QmT Qfw Qga Qp3 QqY QqQ QpS Qrc Qrd Qrg.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Lemma YiPY input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->YiCM start lower ->YiCK start lower ->YgAi start lower.
Proof.
intros D start U P Warm LightSites Launch Memory head x y j At Past On Step Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena.
destruct(classic(YQQ a(w2n op)))as[Light|Heavy].
{ apply(Yg5y _ _ _ _ _ Bx Step Ey P2).
intros ev rec Ex Pb Fr Gap.
exact(YiH8 input ctxt s0 k lower D U P Warm LightSites head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Light ev rec Ex Pb Fr Gap Arena). }
assert(Other:~List.In(w2n op)[84;93;59;63;49;71]).
{ intro I;apply Heavy;unfold YQQ.
repeat destruct I as[E|I];try contradiction;symmetry in E;tauto. }
pose proof(YiBX(dec_clock x)y j pc op AS NC Pc Fetch N1 N2 NK Other)as Cases.
unfold YiBU in Cases;rewrite !List.in_app_iff in Cases.
assert(NCp:~(List.In(w2n op)[60;55;57;62;94;82;83] /\YeD(dec_clock x))).
{ intros([E|I] &C);[apply Heavy;unfold YQQ;assert(Ca:YeD a)by exact C;symmetry in E;tauto|exact(Skip(conj I C))]. }
destruct Cases as[I|[I|[I|I]]].
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+apply in_or_app;left;exact I.
+intro C;exact(NCp(conj I C)).
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+apply in_or_app;right;exact I.
+intro C;apply Heavy;assert(Ca:YeD a)by exact C;unfold YQQ;tauto.
- exfalso;apply Heavy;unfold YQQ;destruct I as[E|[E|[]]];symmetry in E;tauto.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(classic(Yb4 start y))as[Done|Missing];[exact Done|].
refine(YiAw _ x a y lower M(Qaw.Yaa _ _ _ D)U P Cut Site eq_refl _ _ Bx _).
+rewrite Body,Ey;exact(N.le_refl _).
+pose proof(evaluate_clock _ _ _ _ Step)as T0;change(clock(dec_clock x))with(clock x-1)in T0;lia.
+intros ev rec tail root stack Chain Current Nest Buf.
destruct(Launch head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(YeG x a ev rec eq_refl Current)Nest Buf)as[Keep|(Pub&_)].
*exfalso;apply Missing;apply(Yg5y _ _ _ _ _ Bx Step Ey P2).
intros e r Ex _ _ _.
pose proof Current as((V0&R0&_) &_);pose proof Ex as((V&R&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym R)R0)as Q;injection Q as ->;exact Keep.
*rewrite Ey;exact Pub.
Qed.
Lemma YiPZ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->Yqx start lower ->YA0 start lower ->YAe start lower ->YiCK start lower ->YgA4 start lower/\payment_rejected start lower.
Proof.
intros D start U P Warm Sites Paid Cr Memory.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2 Sites))))))as Core.
pose proof(YiH9 input ctxt s0 k lower D U P Warm Core Paid Cr)as Launch.
pose proof(YiPY input ctxt s0 k lower D U P Warm Sites Launch Memory)as DR.
pose proof(YiAj input ctxt s0 k lower D M U P Warm(YiAs _ _ Cr))as Fields.
pose proof(YiAM _ _ M(YiAP input ctxt s0 k lower D M U P(YiAW _ _ M Fields)))as W4.
pose proof(YiBt _ _(YiBv _ _ _ Core))as B1.
pose proof(YiFm _ _ Paid)as G2.
split.
{ exact(Yi7F input ctxt s0 k lower D U P(Yi7L _ _(Yi8h _ _ B1))Warm(Yi8l input ctxt s0 k lower D U P B1 Warm G2(selected_call input ctxt s0 k lower D U P B1 Warm G2(Yi9s input ctxt s0 k lower D U P Warm W4 DR)))). }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena I Missing.
assert(Cases:(w2n op=244 \/w2n op=250) \/w2n op=242 \/w2n op=241 \/(w2n op=240 \/w2n op=245)).
{ unfold Ypd in I;cbn[List.In]in I;intuition congruence. }
destruct Cases as[E|[E|[E|E]]].
- refine(Yi7E input ctxt s0 k lower D U P(Yi7L _ _(Yi8h _ _ B1))Warm head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi8k input ctxt s0 k lower D U P B1 Warm G2 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi8m input ctxt s0 k lower D U P B1 Warm G2 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi9r input ctxt s0 k lower D U P Warm W4 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
Qed.
End Qod.
Module Qg9.
Import QaI QT Ql2 QgZ QlL Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa3.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qa3 Qar Qcj Qkh Qab QfW Qfp Ql5 Qa2 Qbp Qb7 Qao Qay QaP Qee Qjv.
Import Qah Qaw QQ Qai QcE BBCopy.
Import QgZ Ql2 QlL Qeb QeD.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiPa(start:state 64 HostMemory.HostMemory)lower:=forall head x y,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Yrj head(clock y) ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgEm(dec_clock x)y j ->YDk y base/\YGX x y credit.
Definition YiPb(start:state 64 HostMemory.HostMemory)lower:=forall head x,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YgBx x.
  Lemma YiPc(head:state 64 HostMemory.HostMemory)low high:low<=high ->Yrj head low ->Yrj head high.
Proof. intros Le P x Past On Time;exact(P x Past On ltac:(lia)). Qed.
Theorem YiPd input ctxt s0 k lower cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut ->YiPa start lower ->YiPb start lower ->forall head,reached QG.entry_call start driver head ->YlF(Qb7.Ydf head) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Yb4 start x) ->Yrj head cut.
Proof.
intros D start U P Low Debits Blocks head Root Seed Banks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Go:forall n c,clock head<=c+n ->cut<=c ->meter_steps head c).
{ induction n as[|n IH]using N.peano_ind;intros c Span Le.
- intros x y Past On Run Next Time.
pose proof(Yas _ _ _ _(Yck head y(Qbp.prefix_next head x y Past On Run)));lia.
- pose proof(YgBm head(c+1)Seed(IH(c+1)ltac:(lia)ltac:(lia)))as Prev.
refine(YgBp start head lower c M(Yaa _ _ _ D)Root U P ltac:(lia) (fun x Past On Time=>Banks x Past On ltac:(lia))_).
refine(YgEp input ctxt s0 k head c D M Root(fun x Past On Time=>Blocks head x Root Past On ltac:(lia))_).
intros x y Past On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
exact(Debits head x y Root Past On Run Next ltac:(lia) (YiPc head(c+1) (clock y)ltac:(lia)Prev)Bank Arena base credit Meter Cap j Work Pending). }
exact(YgBm head cut Seed(Go(clock head)cut ltac:(lia) (N.le_refl _))).
Qed.
  End Qg9.
Module Qri.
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
Import Qas Qag Qa3 QaW Qlh Qbd Qaf QJ QfI QN QG QcN QgZ QaH Qbp QaP Qdf Qad.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate.
Local Example loop_after_block_setup:YfA Yeg YeWq YeWp Yce=false.
Proof. vm_compute;reflexivity. Qed.
  Theorem YiPe input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yce s ->YgBx s.
Proof.
intros D start Root.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe loop_after_block_setup Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _ C _ _ Visit)as Cs.
destruct(YcU8 input ctxt s0 k st D Visit)as(hp&_&Hi&bs&tab&B&_&_&Gap&End&_).
exists bs;split.
- rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B.
- change(w2n Yy)with scratchStart in Hi;lia.
Qed.
End Qri.
Module Qrj.
Import QZ.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QJ QT QN Qap QaH Qab Qa3 FrameIterationWork.
Import QaP Qbp Qj5 QiB Qaa QQ QbQ.
Import QdU QbF ProtectedGlobal QaX.
Import lemmas.
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ QbQ Qaa Qaj Qab Qap.
Import Qd8 ProtectedGlobal QQ.
Import Parameters.
Import Qa5A QfP Qaj Qd8 QbF Qdx Qee QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiPf {F}(s:state 64 F)ev:=Yl s ev 32=panSem.Word(n2w 0).
Lemma YiPg {F}(s t:state 64 F)ev:Yx t=Yx s ->YiPf s ev ->YiPf t ev.
Proof. intros E L;unfold YiPf,Yl in*;rewrite(f_equal fst E:memory t=memory s);exact L. Qed.
Lemma YiPh {F}(s t:state 64 F)ev:(forall i,Yn8 i ->Yl t ev i=Yl s ev i) ->YiPf s ev ->YiPf t ev.
Proof. intros K L;unfold YiPf;rewrite K by(unfold Yn8;auto);exact L. Qed.
Lemma YiPi {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YiPf s child ->YiPf t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(Yd8z s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold YiPf,Yl in*;rewrite Fields by auto;exact P.
Qed.
  End Qrj.
Module QcT7.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ QN QJ Qb03 QFM Qig Q4m QZa Qa9O QvI Qaa Qcu QpM QaO QaK QbK Qam Qbr Qap ProtectedGlobal Qag QZ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi YaN.
Lemma YiPj {F}(en:state 64 F)ev rec a:Ykn ev rec[] ->scratchStart<=w2n rec ->List.In a(YbOq ev rec) ->scratchStart<=w2n a/\forall i,List.In i[48;56;80] ->a<>(ev+n2w i)%w.
Proof.
intros((Floor&Roof&Align) &Gap&Tail)Low InA.
change(w2n ev+280<=2965299200)in Roof.
destruct InA as[<-|[<-|[<-|[]]]];split.
all:try(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
all:intros i[<-|[<-|[<-|[]]]]E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YiPk {F}(en:state 64 F)ev rec msg cap:mapped en ->Ykn ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->forall q,YeaM q=true ->Yez YaN en(fun s=>root_credit s ev rec cap)q.
Proof.
intros M Geo Low Ev Link Ext q Mark;pose proof(proj1 M)as C.
destruct q;cbn[YeaM]in Mark;try discriminate Mark.
intros s r t At Live Run Flow;pose proof(YNe _ _ _ _ _ Run Flow)as ->.
destruct(YcMj _ _ s t Run)as(dst&v&m&Dest&V&_).
pose proof(proj2(Ybr s t _ _ Run))as Gl.
apply(YbOr s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct(YiPj en ev rec a Geo Low InA)as(Floor&Apart).
unfold YbRx in Mark;apply orb_true_iff in Mark as[Msg|Frm].
- destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as(w& ->).
apply(proj2(proj2(YbT s t _ _ dst w Dest V Run))).
exact(proj1(YbRo en s ev msg a _ _ dst(ValWord w)C Ev(Ycr en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link Ext Floor At Msg Dest V)).
- destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Frm v V)as(w& ->).
apply(proj2(proj2(YbT s t _ _ dst w Dest V Run))).
destruct(YbRt _ _ Frm)as(i&Inside&Da);rewrite Da in Dest.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _ C dispatch_keeps_ev At))as Same.
change(eval s(YfP(strlit "ev")i)=Some(ValWord dst))in Dest.
rewrite(YdQ s _ ev i(eq_trans Same Ev))in Dest;injection Dest as<-.
apply Apart;cbn in Inside|-*;tauto.
Qed.
End QcT7.
Module QcT8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qag QZC Qdg Qrr Qij Qaf QaEz Qaq QJ QN QG.
Open Scope N_scope.
Local Definition YiPl:=strlit "cur_cont".
Local Definition YiPm:=enabled(YHB YiPl).
Local Example depth_record_frame_checked:forallb(entry_ok YiPl YiPm)(functions guestAst)=true/\ keeps_key YiPl YiPm Ya4=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiPn {F}(start entry caller:state 64 F)site args:code start=Yi ->reached QG.entry_call start Ya4 entry ->reached Ya4 entry site caller ->YJ site(strlit "compute_jumpdests")args ->YbqY(globals caller).
Proof.
intros Code At LocalVisit Here.
pose proof(YN _ _ Code _ _ At)as EntryCode.
destruct(YHk start entry Code At)as(_&rec&Current&Cap).
destruct depth_record_frame_checked as(Table&Body).
pose proof(proj2(Yaf YiPl YiPm Table Ya4 entry _ _ EntryCode Body LocalVisit))as Same.
assert(Observe:Ybr5 site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
unfold YiPl in Same.
exists rec;split;[now rewrite Same|].
exact(YbrA entry caller(w2n rec)site EntryCode Cap LocalVisit Observe).
Qed.
End QcT8.
Module QcT9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import QcT8 Qa5r QaEt QaAM Qmx Qaa Qap Qa9O QvI QQ Qbr QJ QN Qab Qac QG Qdg Qig QY Qaq QbK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiPo {F}(start depth en:state 64 F)ev rec cap:mapped start ->reached QG.entry_call start Ya4 depth ->reached Ya4 depth YaN en ->Ykn ev rec[] ->forall site args,YJ site(strlit "compute_jumpdests")args ->YcR YaN en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args.
Proof.
intros M Depth Inside Geo site args Here s b ls rt r t At Live Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Inside At)as Visit.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Depth Visit))as Ms.
destruct(YiPn start depth s site args(proj1 M)Depth Visit Here)as(actual&Cur&fp&sp&Fp&Sp&Range).
rewrite(proj1(proj2(proj1 Live)))in Cur;injection Cur as<-.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t ex(proj1 Ms)Run). }
destruct(YbVY s t args b ls rt v Ms Enter Run)as(len& -> &Len&Fit).
destruct(Y44(set_locals ls(dec_clock s))t len fp sp v(proj1 Ms)Len Fit Fp Sp(proj1 Range)Run)as(bm&_&_&End&Globals&Keep).
apply(YbOr s t ev rec cap Live).
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- intros a Cases;apply Keep;right.
destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof.
destruct Range as[Order Limit];destruct Cases as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcT9.
Module QcTA.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qcc Qai Qar Qdg QG QJ QQ.
Open Scope N_scope.
Definition YiPp(p:prog 64):=match p with|Seq panLang.Skip(Dec m One _(Dec t One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(t=strlit "te") |_=>false end.
Theorem YiPq {F}(start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ya4 en ->lower<=clock en ->YZ en.
Proof.
intros M B U P At Cut.
refine(Yld YiPp start en Ya4 lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros[];reflexivity.
- intros[]tail;reflexivity.
Qed.
End QcTA.
Module QcTB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QFM Qig QsQ Qcu QJ Qab QT QN.
Open Scope N_scope.
Definition YiPr f:=YnL f&& (YbQd f||YbRw f||YbRu f).
Local Opaque evaluate Yi YaN.
End QcTB.
Module QcTC.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QcT7 Qb03 QFM Qig QsQ Qa9o Qa9q QvI Qa9O Qa9r Qac Qbr Qcu QJ Qab QY QT QN QbK QQ QG QZ Qaq Qaf Qav.
Open Scope N_scope.
Import QcTB Qw3 QO4 QyU Qf5 QE8 Qdx Qaq Qaf.
Definition YiPs(p:prog 64):=YmL p||YeaM p.
Definition YiPt(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>YbfN p f|_=>true end.
Example funding_dispatch_plan:Yfm YiPs YiPr YaN=true/\ List.forallb YiPt(invariant_sites YiPs YaN)=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi YaN.
Definition YiPu {F}(en:state 64 F)ev rec cap:=forall site f args,List.In site(invariant_sites YiPs YaN) ->YJ site f args ->YbfP f=true ->f<>strlit "compute_jumpdests" ->YnL f=true ->YcR YaN en(fun s=>root_credit s ev rec cap)site f args.
Theorem YiPv {F}(start en:state 64 F)ev rec msg cap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaN en ->Ykn ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->YiPu en ev rec cap -> (forall site args,List.In site(invariant_sites YiPs YaN) ->YJ site(strlit "compute_jumpdests")args ->YcR YaN en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args) ->Yez YaN en(fun s=>root_credit s ev rec cap)YaN.
Proof.
intros M Base Root Geo Low Ev Link Ext Writes Bitmap.
pose proof(path_mapped _ _ _ _ M Root)as Me.
apply(YbQT YaN en _(fun x y=>YAY x y ev rec cap)YiPs YiPr YaN(proj1 funding_dispatch_plan)).
- intros site I Q;apply orb_true_iff in Q as[Pure|Store].
+exact(YbQb YaN en site ev rec cap(proj1 Me)Pure).
+exact(YiPk en ev rec msg cap Me Geo Low Ev Link Ext site Store).
- intros site f args I Allow Here;apply Bool.andb_true_iff in Allow as(Active&Cases).
destruct(YbQd f)eqn:Fee.
+unfold YbQd in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f.
*exact(YbQN YaN en site args ev rec cap Me Geo).
*exact(YbQQ YaN en site args ev rec cap Me Geo).
+destruct(decide(f=strlit "compute_jumpdests"))as[->|NonBitmap];[exact(Bitmap site args I Here)|].
destruct(YbfP f)eqn:Remaining;[exact(Writes site f args I Here Remaining NonBitmap Active)|].
apply(YbOs YaN en site f args ev rec cap(proj1 Me)Active).
intros s b ls rt At Enter a InA;destruct(YbRw f)eqn:Read.
*pose proof(YN _ _(proj1 Me)_ _ At)as C.
pose proof(YeI Y4U YbRw dispatch_readers_closed s f args b ls rt C Enter Read)as No.
split;intros e v st dst;[intros value R|intro R];pose proof(YaR Y4U YbRw dispatch_readers_closed _(set_locals ls(dec_clock s))_ st C No R)as Bad;discriminate Bad.
*destruct(decide(f=strlit "memcpy"))as[->|Different].
-- assert(Check:YiPt site=true)by(exact(proj1(forallb_forall _ _) (proj2 funding_dispatch_plan)site I)).
assert(Copy:YbfH site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];exact Check. }
apply YbfO in Copy;subst site;destruct Here as(_&Eq);change(YbfF=args)in Eq;subst args.
exact(YbfL start s b ls rt a M Base(reached_trans _ _ _ _ _ _ Root At)Enter(proj1(YiPj en ev rec a Geo Low InA))).
-- destruct(YbS2 f Cases)as[Fee'|Data].
++change(YbQd f=true)in Fee';congruence.
++pose proof(YbfQ f Data Different);congruence.
Qed.
End QcTC.
Module QcTD.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qar QcTC Q1W Qln QaEz QZC QaF2 QO4 QUu Qdg Qig Qbr Qa9O Qaa Qab QQ QG QN QJ QY Qaf Qah Qaw Qcu Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YaN.
Lemma YiPw f:YbfP f=true ->f<>strlit "compute_jumpdests" ->List.In f YbfR.
Proof.
unfold YbfP;rewrite existsb_exists;intros(g&In&E)Other;apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto.
Qed.
Theorem YiPx input ctxt s0 k depth en ev rec cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YZ depth ->reached QG.entry_call start Ya4 depth ->reached Ya4 depth YaN en ->FLOOKUP(globals depth)(strlit "cur_cont")=Some(ValWord rec) ->Ykn ev rec[] ->scratchStart<=w2n rec -> (forall a,List.In a(YbOq ev rec) ->Yd65 en a) ->YiPu en ev rec cap.
Proof.
intros D start Arena Depth Body Ptr Geo Low Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _ Depth)as C.
pose proof(reached_trans _ _ _ _ _ _ Depth Body)as Root.
destruct(YHk start depth(proj1 M)Depth)as(_&actual&Current&Init).
rewrite Ptr in Current;injection Current as<-.
intros site f args I Here Class NotBitmap Active s b ls rt r t At Live Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root At))as Cs.
assert(G:forall key,List.forallb(entry_ok key YnL)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Keys;exact(Yao _ _ Keys(b,set_locals ls(dec_clock s))Cs(YCw _ _ Keys _ _ _ _ _ _ Cs Enter Active)r t Run). }
apply(YbOr s t ev rec cap Live(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))).
intros a InA;assert(Above:w2n rec<=w2n a).
{ destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof;destruct InA as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Order:YgY en a).
{ intros p u Seen Mark;pose proof(reached_trans _ _ _ _ _ _ Body Seen)as Hit.
destruct(YbrA depth u(w2n rec)p C Init Hit Mark)as(fp&sp&Fp&Sp&Bound).
split;[exists fp,sp;repeat split;try assumption;lia|exact(YbrG start depth u p M Base Depth Arena Hit Mark)]. }
exact(Yd66 input ctxt s0 k en a(memory s a)D Root ltac:(lia)Order(Tables a InA)site f args(YiPw f Class NotBitmap)Here s b ls rt r t At eq_refl Enter Run Flow).
Qed.
End QcTD.
Module QcTE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcTD Q1W QT QN QJ Qa9O.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiPy {F}(en:state 64 F) (ev rec:word 64):Prop:=forall a,List.In a(YbOq ev rec) ->Yd65 en a.
End QcTE.
Module QcTF.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcT7 QZa Qa9q Qbr Qa9O QvI QbK QQ QT Qdx QsQ Qa9r Qdg QN QJ Qab Qac Qaa Qam QaK QaO QdV Qc9 QaEp Qaf Qak QZ QU Qbf Qdb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiPz {F}(en:state 64 F)ev rec msg cap:mapped en ->Ykn ev rec[] ->scratchStart<=w2n rec ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart -> (forall site f args,YFB f=true ->Qaq.YJ site f args ->YcR Ya4 en(fun s=>root_credit s ev rec cap)site f args) ->Yez Ya4 en(fun s=>root_credit s ev rec cap)Ya4.
Proof.
intros M Geo Low Ev Link Ext Helpers.
refine(YAr Ya4 en _(fun s t=>YAY s t ev rec cap)Y21 YbRE _ _ Ya4 direct_prepare_plan).
- intros p H;apply orb_true_iff in H as[Pure|Store];[exact(YbQb _ _ _ _ _ _(proj1 M)Pure)|].
destruct(YbRD _ Store)as[->|[->| ->]].
+intros s r t At Live Run Flow;pose proof(YNe _ _ _ _ _ Run Flow)as ->.
pose proof(proj2(Ybr s t _ _ Run))as Gl.
apply(YbOr s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof.
refine(YtE s t _ _ _(w2n ev+200) (path_mapped _ _ _ _ M At) (YdQ s _ ev 200(proj1(proj1 Live)))_ Run a _).
*rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*destruct InA as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+exact(YbQS Ya4 en ev rec cap Geo).
+intros s r t At Live Run Flow;pose proof(YNe _ _ _ _ _ Run Flow)as ->.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YbpQ en s ev msg(proj1 M)Ev(Ycr en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link At)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
pose proof(Yfl s ev 72 w(proj1(proj1 Live)) (Ycr s ev 72 Ms(proj1 Geo)ltac:(lia)eq_refl)Read)as Value.
destruct(YbT s t _ _ _ _(Ybj s _ msg(n2w 48)LocalMsg)Value Run)as(_&_&Keep).
pose proof(proj2(Ybr s t _ _ Run))as Gl;apply(YbOr s t ev rec cap Live);try(now rewrite Gl).
intros a InA;apply Keep;intro Eq;pose proof(proj1(YiPj en ev rec a Geo Low InA))as Floor.
subst a;rewrite Yq in Floor by(unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args H Here;apply orb_true_iff in H as[Help|Read];[exact(Helpers site f args Help Here)|].
apply bool_decide_spec in Read;subst f;intros s b ls rt r z At Fund(vs&_&Lookup&_)Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
exact(YAY s z ev rec cap(YdJ _(@Yh3 F) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z r Cs Run)Fund).
Qed.
End QcTF.
Module QcTG.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QsQ Qbr Qcu QJ Qab QN QT QQ Qaq Qa9r Qf5 Qdx QOW.
Open Scope N_scope.
Section Calls.
Variable spatial:funname->bool.
Variable writer_depth:nat.
Fixpoint funding_call_check(n:nat)(f:funname):bool:=if YbQd f then true else if YnL f&&bounded_writers spatial writer_depth f then true else match n with O=>false|S k=>match FLOOKUP Yi f with|Some(_,(body,_))=>Yfm YmL(funding_call_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64)(cap:N).
Hypothesis M:mapped start.
Hypothesis Geo:Ykn ev rec[].
Hypothesis Writers:forall site s f args b ls rt,reached root start site s ->YJ site f args ->spatial f=true ->QJ.entry_call s f args b ls rt ->YbQa b(set_locals ls(dec_clock s))ev rec.
Local Opaque evaluate Yi guestAst.
End Calls.
End QcTG.
