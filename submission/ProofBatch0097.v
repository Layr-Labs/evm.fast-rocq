From Candidate Require Import ProofBatch0047 ProofBatch0044 ProofBatch0080 ProofBatch0089 ProofBatch0085 ProofBatch0096 ProofBatch0094 ProofBatch0086 ProofBatch0060 ProofBatch0059 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0071 ProofBatch0061 ProofBatch0034 ProofBatch0007 ProofBatch0083 ProofBatch0057 ProofBatch0055 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0065 ProofBatch0062 ProofBatch0072 ProofBatch0013 ProofBatch0040 ProofBatch0075 ProofBatch0003 ProofBatch0090 ProofBatch0093 ProofBatch0002 ProofBatch0045 ProofBatch0056 ProofBatch0011 ProofBatch0074 ProofBatch0023 ProofBatch0021 ProofBatch0030 ProofBatch0073 ProofBatch0046 ProofBatch0012 ProofBatch0058 ProofBatch0063 ProofBatch0092 ProofBatch0043 ProofBatch0053 ProofBatch0066 ProofBatch0001 ProofBatch0088 ProofBatch0035 ProofBatch0026 ProofBatch0051 ProofBatch0095 ProofBatch0076 ProofBatch0004 ProofBatch0022 ProofBatch0078 ProofBatch0005 ProofBatch0036 ProofBatch0014 ProofBatch0082 ProofBatch0077 ProofBatch0067 ProofBatch0081 ProofBatch0064 ProofBatch0084 ProofBatch0091 ProofBatch0010 ProofBatch0009 ProofBatch0037 ProofBatch0032 ProofBatch0041 ProofBatch0018 ProofBatch0019 ProofBatch0028 ProofBatch0008.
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
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
Module Qba2.
Import QcR QdV Qau Qb9g.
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
Import list.
Import QFe Qjn QbZn QbUi QbUa Qzw Qt4 QbUY QbUf QbUg QFt QbNy Qih Qex Qat QZ QT QU QZy QsB Qan Qvk Qao QaE QAJ QdI QQ Qa9 Qt5 Qb9l Qac Qai Qaq QJ Qb0 Qeq QjZ QY QaxO QN SiteTracker QG QbVJ Qay Qbx Qd2 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma YSO {F}(h x:state 64 F)ev cm target kb site args p ls rt:mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->lreach opcode h site x ->YN site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->p=Yh guestFn_set_storage/\ Ya(set_locals ls(dec_clock x))(strlit "addr")target/\ Ya(set_locals ls(dec_clock x))(strlit "key")kb.
Proof.
intros M Fr Ev Kb Fit Safe Ptr Cell At Here En.
assert(T:Ya x(strlit "target")target).
{ destruct(YuB YgHj(strlit "set_storage")opcode YpG h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(YXk h mid ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell(YBN _ _ _ _ _ Prefix))as T.
unfold Ya;rewrite(Yjk(strlit "target")YpG _ _ _ ltac:(vm_compute;reflexivity)Rest);exact T. }
assert(K:Ya x(strlit "key")kb).
{ destruct(YuB YgIg(strlit "set_storage")opcode(Dec(strlit "key")One(Var Global Yeo)YgIh)h x site args eq_refl At Here)as(mid&Prefix&Rest).
destruct evm_startup_checks as(_&_&Closed&_).
pose proof(proj2(YpE _ _ Closed _ _ _ _(proj1 M)(proj2(proj2 YgIl)) (YBN _ _ _ _ _ Prefix)))as G.
apply YmB in Rest;destruct Rest as[[->_]|(v&E&_&Next)];[contradiction|].
change(FLOOKUP(globals mid)Yeo=Some v)in E;rewrite G in E;unfold Yeo in E;rewrite Kb in E;injection E as<-.
unfold Ya;rewrite(Yjk(strlit "key")YgIh _ _ _ ltac:(vm_compute;reflexivity)Next).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(Yf0 _ _ _ _ _ _ At Here)as Args.
change(List.In args[YgIj])in Args;destruct Args as[<-|[]].
destruct En as(vs&A&Look&_).
unfold Ya in T,K;cbn[YgIj OPT_MMAP eval]in A;rewrite T,K in A.
destruct(FLOOKUP(locals x)(strlit "new_value"))as[value|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "set_storage")=Some([(strlit "addr",One);(strlit "key",One);(strlit "value",Comb[One;One;One;One])],(Yh guestFn_set_storage,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(Yda _ _ _ _(proj1 M)At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
repeat split;reflexivity.
Qed.
Theorem YgTI input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YKd pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(Yb1 x bs tx ->Yb1 t bs tx).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgHv head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXk h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YNL x target args p ls rt(Yda _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(YgHn input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiP x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- intros Ix.
exact(YgHy input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiP x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx) (YdY x c bs tx eq_refl Ix)Run Time).
Qed.
End Qba2.
Module Qba3.
Import Qb9h QcR QdV.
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
Import QFe Qjn QbUm QbZm Qhb QbZn Qyx Qzw Qt4 QbOJ QbUY Qba1 QbUZ Qba2 QbUf QbUg QFt QbNy Qih Qat QZ QT QU Qan Qvk Qao QaE QdI QQ Qa9 Qt5 Qb9l Qac Qai Qcp Qaq QJ Qb0 Qeq Qab QFz QY QN SiteTracker QG Qay Qbx Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgTJ input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb1 x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ymz sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->Ya6 x ev rec ->Ya6 t ev rec/\memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YMU h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgTI input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpG read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgHv head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpG read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXk h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YNL u target read_args op ol ort(Yda _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgGL input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YiP u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcW u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgTG z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(YdY x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgHl x target args p ls rt(Yda _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split.
- exact(YgI2 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)Fr(YiC x c ev rec eq_refl Live)Ax(All _ _ At)Order PL Gap After O BA Low(YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (YiP z c bs target Close Kz) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcW z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
- exact(YgSy input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low(YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (YiP z c bs target Close Kz) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcW z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End Qba3.
Module Qba4.
Import QcR QdV.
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
Import QbUU Qzw Qt4 QFt Qat QT QU Qan Qvk QaE QQ QbO Qt5 Qod Qb9l Qac Qai QJ Qab QY QN QG QaxJ Qd2 QbU0 QbUV QbNP Qcp Qao QbU1 QbFD QFz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YgTK input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->account_key_phase true s tx target ->Yfm s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin,(YFU s ->YFU en) /\(forall ev rec,YH ev ->Ya6 s ev rec ->Ya6 en ev rec) /\(forall sp watch,Ymz sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->memory en watch=memory s watch) /\ mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ evaluate(YeIM,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgGq s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcW x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgHa input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(Yra after en ev rec Frame).
exact(YgHb input ctxt s0 k account after target v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec D Map(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At) (YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)) (account_key_phase_frame true s account tx target Entry Phase)Arg Fr(Yra s account ev rec Entry Live)U P Read ltac:(lia)). }
split.
{ intros sp watch Ptr Below High.
rewrite(f_equal(@memory 64 _)Frame:memory en=memory after),<-(f_equal(@memory 64 _)Entry:memory account=memory s).
exact(YfXs input ctxt s0 k account after target v watch sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At) (YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)) (account_key_phase_frame true s account tx target Entry Phase)Arg ltac:(rewrite(f_equal(@globals 64 _)Entry:globals account=globals s);exact Ptr)Below High U P Read ltac:(lia)). }
refine(conj _(conj(MoveG after en Frame Ga)(conj(MoveR after en Frame Ra) (conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot).
Qed.
End Qba4.
Module Qba5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbU2 QbU1 QT QU Qao QaE QQ Qac QJ QDj QjI QTz QOT Qajg QN Qar Qau QDl QKW Qae Qfj QcI Qb03 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import ListNotations.
Theorem journal_word {F}(s t:state 64 F)hp log inner key value ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaR s hp inner ->w2n log+YP<=w2n(Yq inner) ->w2n log+YP<=w2n hp ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "t")(Yq inner) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Lim Row Far Room J Cap T K V Run.
pose proof(w2n_lt hp)as Dim.
destruct(YeZz _ s s t hp log inner key value ret Row M H Lim ltac:(lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&count&At&Ev&Fr&_&Te&Ke&Ve&Al&Span&_&Ge&De&Be&Jf).
set(top:=Yac hp(n2w(Yav inner)))in*.
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(R:YaR en top inner).
{ apply(YYT en hp top inner);[|exact(proj1 Span)].
apply(YeM s en hp inner Row De Be).
intros b len a Seg C.
pose proof(Yjf s hp inner b len Row Seg).
pose proof(YJR s hp log inner Row Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YU in*;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Fr:memory t=memory fin).
change scratchStart with(w2n Yy)in High.
rewrite(YMN en fin top inner key value rv(proj1 R)Hen(proj2 Span) (path_mapped _ _ _ _ M At)Te Ke Ve Ev a High).
apply Jf;lia.
Qed.
Theorem YgTL {F}(s t:state 64 F)hp log target key ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaR s hp target ->w2n log+YP<=w2n(Yq target) ->w2n log+YP<=w2n hp ->YFU s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya s(strlit "inner")(Yq target) ->Ya s(strlit "key")key ->evaluate(YIO,s)=(Some(panSem.Return ret),t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Tr Far Room Width J Cap T K Run.
destruct(YgGs s t hp target key ret Width M H Fit T K Run)as(en&fin&rv&Site&Ev&Exit&Me&Tab&Key&Val&Gl&Span&Dom&Byte&Old).
set(h:=Yac hp(n2w 32))in*.
assert(He:Yn en h)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,FLOOKUP_UPDATE;exact J).
assert(C:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Gl,FLOOKUP_UPDATE;exact Cap).
assert(Re:YaR en h target).
{ apply(YrJ en hp h target);[apply(YeM s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;left;pose proof(YC5 s hp target b len Tr Seg);unfold YA in W;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(journal_word en fin h log target key hp rv Me He(proj2 Span)Re Far ltac:(lia)Je C Tab Key Val Ev a High).
apply Old;right;change scratchStart with(w2n Yy)in High;lia.
Qed.
End Qba5.
Module Qba6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QT Qao Qbz QRt Qsh QQ QN4 Qax QJ Qab Qbl QN Qae Qco Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YbKT {F}(s t:state 64 F)name hp:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YeG6 name,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Run.
destruct(Ydi s t(Some name)_ _ Run)as(body&ls&rt&rv&mid& (vs&Args&Lookup&Tick) &Body&Frame&Loc).
pose proof(YbpA(dec_clock s)vs ls rt body(proj1 M)Lookup)as Lex.
pose proof(table_decl)as D.
unfold lookup_code in Lookup;rewrite(proj1 M),D in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
intros a High;change(memory(Yl t)a=memory s a);rewrite Frame.
change(Yh guestFn_htab_new)with(DecCall(strlit "t")One(strlit "alloc")[panLang.Const(n2w 88)]table_fields)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(av&pc&ll&sh&val&u&last&A&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(C:code en=Yi)by exact(proj1 M).
unfold lookup_code in Look;rewrite C,Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st u(n2w 88)val C eq_refl Call)as(p&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n hp+88<=w2n(Yac hp(n2w 88)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(bound:=st)in*end.
pose proof(proj1(YI _ _ _ _ Call M))as Cu.
assert(W:Yfs table_fields bound a).
{ apply(Ybp6 bound hp a);[exact Cu|reflexivity| |change scratchStart with(w2n Yy)in High;lia].
intros key shape Known;assert(Ne:key<>strlit "t")by(intro Eq;subst key;discriminate Known).
unfold YKa;unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE.
repeat match goal with|-context[if ?d then _ else _]=>destruct d end;try congruence;exact(Lex key shape Known). }
change(memory last a=memory s a).
rewrite(YhB table_fields bound a Cu W(table_fields,bound)(reached_root _ _)ltac:(vm_compute;reflexivity)_ _ Tail).
change(memory u a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qba6.
Module Qba7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import Qba6 Qba5 QU Qao QaE QAH QQ QN4 QIU Qab QTz QOT QN Qar Qau QGh Qae Qfj QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgTM {F}(s t:state 64 F)tx hp log kb target registry addr:mapped s ->Ynr s tx hp log kb target registry ->w2n log+YP<=w2n hp ->Ya s(strlit "outer")(Yq target) ->Ya s(strlit "addr")addr ->evaluate(Yqo,s)=(None,t) ->forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros M(_&_&Base&Al&H&Fit&J&Cap& (Tr&Far&_) &_)Bound T K Run.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp(fun _ _=>False) []M H Base Fit Al ltac:(split;intros;contradiction)ltac:(intros b size Falsity;contradiction)Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIA mid t target hp addr(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Re:YaR en h target).
{ apply(YrJ en hp h target);[apply(YeM s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YC5 s hp target b len Tr Seg);unfold YA in W;lia. }
intros a High;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G by(cbn;tauto);exact J).
assert(Cen:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Gl,G by(cbn;tauto);exact Cap).
rewrite(journal_word en fin h log target addr hp rv Me He(proj2 Span)Re Far ltac:(lia)Jen Cen Tab Key Val Ev a High).
rewrite(f_equal(@memory 64 _)Entry:memory en=memory mid).
exact(YbKT s mid(strlit "inner")hp M H Fit Alloc a High).
Qed.
End Qba7.
Module Qba8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QaD QbU9 QeB QZ QT Qag QU QaxR Qdg QOV QRN QPg Qaa QtC QCA Qa8 QaE QaK QQ QN4 QIU Qac Qady QJ Qab Q4v QkQ QjI QTz QOT Qbi QaL QN Qar QCj Qau Qjc QQo QG3 QGh Qae Qfj QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Permutation.
Import lemmas.
Theorem YgTN {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in YaR s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Yau(fun b n=>b=log/\n=YP)outer ->w2n Yy<=w2n key ->w2n key+Yav outer<=dimword 64 ->mapped s ->Ya s(strlit "t")(Yq outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\Yq row=Yq outer/\ Yav row=Yav outer/\YaR t top row/\(forall b n,w2n b+n<=w2n hp ->Yau(fun c len=>c=b/\len=n)outer ->Yau(fun c len=>c=b/\len=n)row) /\ (forall b n x,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->YU b n log YP ->Yau(fun c len=>c=b/\len=n)outer ->YA b n x ->memory t x=memory s x).
Proof.
intros a Row H Fit Bound J Cap Away High KeyFit M T K V Run.
destruct(Y0e _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YV outer b len ->YA b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjf s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YA in Cell;unfold YU in*;lia. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
assert(R:YaR en next outer)by exact(YrJ en hp next outer(YeM s en hp outer Row Dom Byte Old)(proj1 Grow)).
destruct(YHv(w2n next)en fin _ Me ltac:(exists next;split;[exact P|lia])SetRun Logic.I)as(top&Pt&More&Limit).
destruct(Y0r en fin _ Me ltac:(exists next;exact(conj P A))SetRun Logic.I)as(q&Pq&Aq).
rewrite Pt in Pq;injection Pq as<-.
assert(After:exists r,Yq r=Yq outer/\Yav r=Yav outer/\YaR fin top r/\(forall b n,w2n b+n<=w2n hp ->Yau(fun c len=>c=b/\len=n)outer ->Yau(fun c len=>c=b/\len=n)r)).
{ destruct(YdEM en fin next outer key(Word value)rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[Same|(ns&ord&ht&Ht&_&Moved)].
+exists outer;exact(conj eq_refl(conj eq_refl(conj(YrJ fin next top outer Same More)(fun b n _ D=>D)))).
+unfold Yn in Ht,Pt;rewrite Pt in Ht;injection Ht as<-.
exists(relocated_row outer next ns ord);refine(conj eq_refl(conj eq_refl(conj Moved _)));intros b len Below D.
apply(Yd5O fin outer next ns ord top b len(proj1 Moved));[lia|exact(D _ _ _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))]. }
destruct After as(r&Id&Width&Done&Disjoint);exists top,r;split;[change(Yn(Yl t)top);rewrite Frame;exact Pt|].
refine(conj Aq(conj _(conj Id(conj Width(conj(YiF fin t top r Frame Done)(conj Disjoint _))))));[lia|].
intros b len x Low Size Top ApartLog Outer Cell.
change(memory(Yl t)x=memory s x);rewrite Frame;transitivity(memory en x).
- apply(YIa en fin next outer key value rv x(proj1 R)P(proj2 Grow)Me Te Ke Ve SetRun).
exists b,len;refine(conj Low(conj Size(conj _(conj _ Cell))));[lia|].
exact(proj1(YfH _ _)Outer b len(conj eq_refl eq_refl)).
- apply Mem;unfold YA in Cell;unfold YU in ApartLog;lia.
Qed.
Theorem YgTO {F}(s t:state 64 F)hp log target key val ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->YaR s hp target ->w2n Yy<=w2n key ->w2n key+Yav target<=dimword 64 ->Ya s(strlit "t")(Yq target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Ydc s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate((Yh guestFn_jset),s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yav row=Yav target/\ YaR t top row/\Ydc t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YA b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr High KeyFit T K V Group Ne Bounds Log Run.
pose proof(proj2(proj1 Group target(or_introl eq_refl)))as Safe.
assert(Away:Yau(fun b n=>b=log/\n=YP)target).
{ intros b n c k[-> ->]D;exact(Safe _ _ _ _ Log D). }
destruct(Bounds _ _ Log)as(_&_&End).
destruct(YgTN s t hp log target key val ret Tr H Fit ltac:(pose proof(w2n_lt hp);lia)J Cap Away High KeyFit M T K V Run)as(top&row&P&A&Grow&Id&Width&Done&Apart&Keep).
assert(Each:forall q b len,List.In q peers ->YV q b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\YU b len log YP/\ Yau(fun c k=>c=b/\k=len)target).
{ intros q b len I Seg.
destruct(proj1 Group q(or_intror I))as((Base&W&Wide&Rep) &Gap).
split;[exact(YcF s hp _ _ _ _ Rep Base Wide b len Seg)|].
split;[specialize(Gap _ _ _ _ Log Seg);unfold YU in*;tauto|].
intros x n c k[-> ->]D;exact(proj2 Group target q(or_introl eq_refl)(or_intror I)(Ne q I)b len c k Seg D). }
assert(Peers:forall q b len a,List.In q peers ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg W;destruct(Each q b len I Seg)as((L&N&E) &Gap&S);exact(Keep b len a L N E Gap S W). }
exists top,row;refine(conj P(conj A(conj Grow(conj Id(conj Width(conj Done(conj _(conj _ Peers)))))))).
- apply YeWq.
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Yls s t hp top owns peers(YxE s hp owns(target::peers)peers(fun q I=>or_intror I)Group)(proj1 Grow)D B Peers).
+exact(proj1 Done).
+intros b n c k O D.
refine(Apart b n(proj2(proj2(Bounds _ _ O)))_ b n c k(conj eq_refl eq_refl)D).
intros x m d l[-> ->]S;exact(Safe _ _ _ _ O S).
+intros q I _.
assert(Gap:Yau(YV q)row).
{ intros b n c k Seg D;destruct(Each q b n I Seg)as((_&_&E) &_&S).
exact(Apart b n E S b n c k(conj eq_refl eq_refl)D). }
exact(conj Gap(apart_sym q row Gap)).
- intros b len a O Gap W;destruct(Bounds _ _ O)as(L&N&E).
refine(Keep b len a L N E Gap _ W);intros x m c k[-> ->]S;exact(Safe _ _ _ _ O S).
Qed.
Theorem YgTP {F}(s t:state 64 F)hp log target key owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->YaR s hp target ->w2n Yy<=w2n key ->w2n key+Yav target<=dimword 64 ->Ya s(strlit "outer")(Yq target) ->Ya s(strlit "addr")key ->Ydc s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yqo,s)=(None,t) ->exists top row src,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yav row=Yav target/\ Yq src=hp/\Yav src=32/\YaR t top src/\Yej t(Yq src) /\ Ya t(strlit "inner")(Yq src) /\ (forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ Ydc t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yq src<>Yq q) /\ (forall b len a,owns b len ->YU b len log YP ->YA b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Run.
unfold Yqo in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeGK,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeG7 s mid(strlit "inner")hp owns _ M H Base Fit Al Group(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIA mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yl en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yl en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:Ydc en h owns(target::src::peers)).
{ eapply(Yls mid en h h owns _(YeWd mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaR en h target).
{ apply(YrJ en hp h target);[apply(YeM s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YC5 s hp target b len Tr Seg);unfold YA in W;lia. }
assert(Ne':forall q,List.In q(src::peers) ->Yq target<>Yq q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YgTO en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re High KeyFit Tab Key Val Ge Ne' ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&At&Grow&Id&Size&Done&Gf&Keep&Rest).
assert(Same:forall b len a,YV src b len ->YA b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yl t)a=memory(Yl mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yao mid(Yq src)24(n2w 0))by(rewrite Addr;exact(YeIL s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeIf mid h src Ready Z)as(Src&Empty&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exists top,row,src;split;[change(Yn(Yl t)top);rewrite Exit;exact P|].
split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]].
split;[exact(YrJ t h top src(YeM mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold Yej,Yj;rewrite(Same(Yq src)88);[exact Empty|left;auto|].
unfold YA;rewrite Addr,Yo by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(QCA.kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(QCA.kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+eapply(Yls fin t top top owns _(YeWd fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
*intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+split.
*intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
*split.
-- intros b len a O Gap W;change(memory(Yl t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YA in W;lia))).
-- intros q b len a I Seg W;change(memory(Yl t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq&Wq&Wide&Rep).
pose proof(YcF s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YA in W;lia))).
Qed.
Theorem YgTQ {F}(s t:state 64 F)hp log target key valuekey ret owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->YaR s hp target ->w2n Yy<=w2n key ->w2n key+Yav target<=dimword 64 ->Ya s(strlit "outer")(Yq target) ->Ya s(strlit "addr")key ->Ydc s hp owns(target::peers) -> (forall q,List.In q peers ->Yq target<>Yq q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->Ya s(strlit "key")valuekey ->eval s YEw=Some(ValWord(n2w 1)) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->exists top row src,Yn t top/\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yq row=Yq target/\Yav row=Yav target/\ Yq src=hp/\Yav src=32/\YaR t top src/\ Ydc t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yq src<>Yq q) /\ (forall b len a,owns b len ->YU b len log YP ->YA b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YA b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log KV Guard Run.
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yqo,s)=(None,u))in Sel.
destruct(YgTP s u hp log target key owns peers M H Base Al Fit J Cap Tr High KeyFit T K Group Ne Bounds Log Sel)as(h&row&src&Ptr&A&Grow&Id&Width&Addr&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y7r k ->keeps_key k Ydu Yqo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yap _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgH1 u t h log src valuekey ret owns(row::peers) (YI _ _ _ _ Sel M)Ptr(proj2 Grow)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)as(top&updated&Pt&At&Span&Eq&W&Rt&Gt&Keep' &Rest').
exists top,row,updated;split;[exact Pt|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End Qba8.
Module Qba9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaC QaD QbU3 Qba5 QbU5 Qba7 QbU0 QbU7 Qba8 QbUN QbUM QbUI QbU1 QeB Qat QZ Qag QU QPg QQD Qvk Qao Qa8 QaE QQ Qcp QbB Qcv QaL QN Qau QG3 QGh QaT Qae QbA Qa0 QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panProps.
Import Parameters.
Theorem YgTR {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:let builder:=BuilderKeyBuffer buf in mapped s ->YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YGO s tx prior log kb address lo items hp outer registry count ->w2n log+YP<=w2n tx ->(w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->YFU s ->YH ev ->Ya6 s ev rec ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->Ya6 t ev rec/\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&_&TxEnd&FM&MF&FH&_).
assert(Room:w2n log+YP<=w2n hp)by lia.
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeWu s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YUp outer active).
assert(Group:Ydc s hp owns(outer::(items++rest))).
{ apply(YxE s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsL _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsL _ _ _)I0)))]. }
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yqo,s)=(None,u))in Sel.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
assert(SizeOuter:Yav outer=20).
{ destruct(Ybo _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yq outer=Yq q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yq q))in Sq;congruence).
rewrite(Ya8 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
assert(Use:w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+Yav outer<=dimword 64))by(now rewrite SizeOuter).
destruct(match Use with|or_introl Early=>YgGz s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro(YgHM s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log Sel|or_intror Hi=>YgTP s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro(proj1 Hi) (proj2 Hi)Table Addr Group Diff Bounds Log Sel end)as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y7r k ->keeps_key k Ydu Yqo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
split.
2:{ intros watch High.
rewrite<-(YgTM s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgTL u t h log src kb ret(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(YgGu u t h log src kb ret ev rec(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr(YgGx s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[YEw evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcZ _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yq r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yq r))s)in*.
assert(T:Ya u(strlit "inner")(Yq r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(YgTL u t hp log r kb ret M H Fit(YiF s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(YgGu u t hp log r kb ret ev rec M H Fit(YiF s u hp r eq_refl Tr)Far Room Fr(Yra s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qba9.
Module QbaA.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import Qat QT QaK Qha Qab Qaj1 QaL Qau QaT Qae QcI.
Open Scope N_scope.
Definition YgTS {F}(s:state 64 F)base off bytes key:=exists hp row,Yn s hp/\Yao s base off(Yq row) /\ YaR s hp row/\Yav row=bytes/\YdZq s hp row key.
Section RuntimeMark.
Context {F}(s t en fin:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region) (msg fence first:word 64)(owner:message_table_owner)(spec:record_table) (record_bytes bytes:N)(key:word 64)(ret:panSem.v 64).
Local Abbreviation R:=(fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation base:=(owner_record owner bs tx msg).
Local Abbreviation Query:=(fun st=>YgTS st base(record_offset spec)bytes key).
End RuntimeMark.
End QbaA.
Module QbaB.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qat Qez QcQ QT QU QQ Qod QQb QgS QJ Qab QaL QN QaT Qad QnN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Import Qb1 Qajg QzY QgS Qao.
Import Parameters.
Import QbRX QjH QRR Q0Z QgN Qb9i Qb9m Qar.
Import finite_map.
Import Qb9o QqV.
Section BlockRows.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:builder_region.
Variables msg fence first child:word 64.
Local Abbreviation Tables:=(@Yg7A F bs pl rows n bo arr tx log builder msg fence first child).
Theorem YgTT(s t:state 64 F)key rv:YH child ->mapped s ->Tables s ->Ya s(strlit "addr")key -> (((YcM s bs/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/YZx s bs key) \/Yfr s bs 72 20 key) -> (forall en last,reached block_lookup_tail s after_block_read en ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Tables en ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->Tables last) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->Tables t.
Proof.
intros Fr M Seed Key Query Witness Run.
destruct(Yqj _ _ s t key rv(reached_root _ _) (proj1 M)Key Run)as[Eq|(en&fin&before&last&v&Site&Frame&K&Record&Next&Kb&Wsite&Read&Exit)].
- exact(Yg7B _ _ _ _ _ _ _ _ _ _ _ _ _ s t Eq Seed).
- pose proof(Yg7B _ _ _ _ _ _ _ _ _ _ _ _ _ s en Frame Seed)as(R&Links&floor&a&b&Room&Rows).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
destruct(YFu en bs pl rows n bo arr tx log builder msg fence first child floor a b R Rows(proj1 Links)(proj2 Links))as(hp&H&Al&Fit&Rebased).
pose proof(YdB8 en fin bs pl rows n bo arr tx log builder msg fence first hp child a b key v Me R H Fr Rebased(proj1 Links)(proj2 Links)K Record)as Preserved.
assert(Rt:Yam fin bs pl rows n bo arr tx log builder msg fence first).
{ destruct Query as[[(Index&High&End)|Heap]|Resident].
- exact(proj1(Y9U en fin bs pl rows n bo arr tx log builder msg fence first key v R(YnZ s en bs Frame Index)High End Me K Record)).
- exact(YdaB en fin bs pl rows n bo arr tx log builder msg fence first key v R(YEO s en bs key Frame Heap)Me K Record).
- exact(proj1(Yg78 en fin bs pl rows n bo arr tx log builder msg fence first key v Me R(YoG s en bs 72 20 key Frame Resident)K Record)). }
assert(Lt:Ybi fin child msg).
{ pose proof R as(_&_&_&_&_&_&_&_&_&Lo&Hi&_).
apply(Ydby en fin child msg fence first Fr Lo Hi);[| |exact Links].
- exact(Yf3D en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record).
- intros addr Low End;exact(Yf3e en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record fence(w2n first-w2n fence)addr(or_intror(conj eq_refl eq_refl))ltac:(unfold YA;lia)). }
assert(Post:Tables fin)by(split;[exact Rt|split;[exact Lt|exists hp,a,b;auto]]).
assert(Scratch:FLOOKUP(globals before)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ change(FLOOKUP(globals(Yl before))(strlit "scratch_ptr")=FLOOKUP(globals(Yl s))(strlit "scratch_ptr"));rewrite Next,<-Frame.
apply(proj1(Yf3i en fin bs pl rows n bo arr tx log builder msg fence first v R Me Record));unfold YxK;cbn[List.map List.In];tauto. }
exact(Yg7B _ _ _ _ _ _ _ _ _ _ _ _ _ last t Exit(Witness before last Wsite Kb Scratch(Yg7B _ _ _ _ _ _ _ _ _ _ _ _ _ fin before Next Post)Read)).
Qed.
End BlockRows.
End QbaB.
Module QbaC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qat Qez QcQ QT Qod QQb QJ Qab QN QaT Qad Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Import Qi5 Qb1 QzY Qao Qbv.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QbRX QQX Q5W Qae QQ6 Qbi QcQ Qb0a Qfj QcI Qa7 Qan QcR Qaa Qau.
Local Opaque guestAst.
Theorem YgTU input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first child nib sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Yg7A bs pl rows n bo arr tx log builder msg fence first child en ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YH child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child -> (forall off,off=168 \/off=176 ->w2n bs<=w2n(Y8(memory en)child off)) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->Yg7A bs pl rows n bo arr tx log builder msg fence first child last.
Proof.
intros D start Site U P Time(Tables&Links&floor&a&b&Room&Rows)Sponge Nib Below Fr Sp Cap Order Run.
destruct(YFu en bs pl rows n bo arr tx log builder msg fence first child floor a b Tables Rows(proj1 Links)(proj2 Links))as(hp&Ptr&Al&Fit&Reb).
pose proof Tables as(h&old&fresh&warm&H&_&_&Bs&Tx&Fence&Msg&Top&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yx6 input ctxt initial k en last lower bs hp nib rv D Site U P Time Ptr Al ltac:(lia)Sponge Nib Below Run)as(next&Stop&Align&Span&Block&Ts&Dom&Byte&Cells).
pose proof(Y4o en last bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Block Ts Dom Byte Cells)as Rt.
assert(High:forall addr,w2n child<=w2n addr ->memory last addr=memory en addr).
{ intros addr Bound;pose proof(proj1 Fr)as Low.
exact(Ydy9 input ctxt initial k en last rv nib addr hp sp lower D Site ltac:(lia)Ptr Fit Sp ltac:(lia)U P Time Nib ltac:(change(w2n Yy)with scratchStart in Fit;lia)Run). }
assert(C:forall f,f<=176 ->Y8(memory last)child f=Y8(memory en)child f).
{ intros f Fld;unfold Y8;f_equal;apply High;rewrite Yo by lia;lia. }
assert(MsgCell:forall f,f<=160 ->Y8(memory last)msg f=Y8(memory en)msg f).
{ intros f Fld;unfold Y8;f_equal;apply Cells;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof Reb as(Pa&Pb&Wa&Wb&Ra&Rb&Apart).
assert(Keep:forall r,w2n bs<=w2n(Yq r) ->YaR en hp r ->YaR last hp r).
{ intros r Low R;apply(YeM en last hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros p size addr Seg(Lo&Hi).
pose proof(Yeam en hp r p size R Seg).
pose proof(YcF en hp _ _ _ _ Rep Base Wide p size Seg)as(_&_&End).
apply Cells;lia. }
split;[exact Rt|split].
- unfold Ybi in*;rewrite !C,!MsgCell by lia;exact Links.
- exists hp,a,b;split;[exact Room|]. unfold Yfp;rewrite !C by lia.
exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Keep a ltac:(rewrite Pa;apply Order;auto)Ra)(conj(Keep b ltac:(rewrite Pb;apply Order;auto)Rb)Apart)))))).
Qed.
End QbaC.
Module QbaD.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QkU QT QU Qaa QaK QQ QbaA QrW Qbi QaL Qar Qau QqV Qae Qa7 Qbs Qfj QcI Qad.
Import QXd QnN.
Open Scope N_scope.
Theorem YgTV {F}(s t:state 64 F)hp stop base off bytes key:Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yj t base off=Yj s base off -> (forall row,Yao s base off(Yq row) ->YaR s hp row ->forall b len a,YV row b len ->YA b len a ->memory t a=memory s a) ->Yfr s base off bytes key ->Yfr t base off bytes key.
Proof.
intros Ptr Next Grow Domain Byte Field Keep(h&row&H&Slot&Ready&Size&Query).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
specialize(Keep row Slot Ready).
exists stop,row;split;[exact Next|split;[split|]].
- rewrite Domain;exact(proj1 Slot).
- rewrite Field;exact(proj2 Slot).
- split.
+exact(Yrr t hp stop row Grow(YeM s t hp row Ready Domain Byte Keep)).
+exact(conj Size(Yf0P hp stop row key Query Grow)).
Qed.
Theorem YgTW {F}(s t:state 64 F)hp selected set_key value ret base record_bytes off bytes key:Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ybj s hp selected ->mapped s ->Ya s(strlit "t")(Yq selected) ->Ya s(strlit "key")set_key ->Ya s(strlit "value")value ->88<=w2n base ->24<=record_bytes ->w2n base+record_bytes<=w2n hp ->off+8<=record_bytes ->Yau(fun b len=>b=base/\len=record_bytes)selected -> (forall peer,Yao s base off(Yq peer) ->YaR s hp peer ->Yau(YV peer)selected) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yfr s base off bytes key ->Yfr t base off bytes key.
Proof.
intros Ptr Align Limit Ready Map T K V Low Size Bound Off RecordApart Peers Run Query.
destruct(YpM s t hp ret Map Ptr Align Limit Run)as(_&stop&Next&_&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(Yk7 s t hp selected set_key value ret Ready Ptr Limit Map T K V Run)as Frame.
refine(YgTV s t hp stop base off bytes key Ptr Next(proj1 Span)Domain Byte _ _ Query).
- unfold Yj;apply(Frame base record_bytes _ Low Size Bound((proj1(YfH _ _))RecordApart base record_bytes(conj eq_refl eq_refl))).
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros peer Slot Row b len a Segment Cell.
destruct(proj1 Row)as(Floor&Width&Stride&Contents).
destruct(YcF s hp _ _ _ _ Contents Floor Stride b len Segment)as(PeerLow&PeerSize&PeerTop).
exact(Frame b len a PeerLow PeerSize PeerTop((proj1(YfH _ _))(Peers peer Slot Row)b len Segment)Cell).
Qed.
End QbaD.
Module QbaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qez QaC Qbk QZ QT QU QQ QgS Qab QaL Qau QaT QbA Qa0.
Open Scope N_scope.
Import Qha.
Import Qcv QnN QbaD.
Theorem YgTX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfr s bs 72 20 addr ->List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yfr t bs 72 20 addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
assert(O:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(Low&Len&Top).
apply(YgTW s t hp r key value ret bs 80 72 20 addr H Al Lim Ready M T K V Low Len Top ltac:(lia));[| |exact Run|exact Idx].
- intros b len b' len' [-> ->]Seg;exact(Away bs 80 b' len' O Seg).
- intros q Slot Row.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq(old++pre))(map Yq(post++warm))(Yq r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
Theorem YgTY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfr s bs 72 20 key ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->Yfr t bs 72 20 key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t(record_offset row)name tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YoG fin t _ _ _ _ Exit).
exact(YgTX en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YoG s en _ _ _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QbaE.
Module QbaF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qat Qez QcQ QT QU QQ Qod QQb Qac QJ Qab QN QaT Qad QnN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Import Q7Z Qkd Qao Qbv.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QG Qai QbRX QcQ Qa7 Qau.
Local Opaque guestAst.
Import Qaqy QbN3 QbaB QbaC QRR QgN QaW QY Qah.
Import panProps.
Import Q0Z Q3u QajX QqV QbaE.
Definition YgTZ {F}(s:state 64 F)bs key:= ((YcM s bs/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/YZx s bs key) \/Yfr s bs 72 20 key.
Theorem YgTa input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first child key sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YH child ->Yg7A bs pl rows n bo arr tx log builder msg fence first child s ->Yg7D tx s key ->Ya s(strlit "addr")key ->YgTZ s bs key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Yf1D t child/\YDY t child.
Proof.
intros D start Site U P Lower Fr Tables Phase Key Query Sp Cap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(Q:=fun u:state 64 HostMemory.HostMemory=>YgTZ u bs key/\FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp)).
apply(Yg7C bs pl rows n bo arr tx log builder msg fence first child t).
apply(Yg7F bs pl rows n bo arr tx log builder msg fence first child Q s t key ret).
- intros u v Frame[Qu Su];split.
+destruct Qu as[[(I&Low&End)|Heap]|Repeat];[left;left;exact(conj(YnZ u v bs Frame I)(conj Low End))|left;right;exact(YEO u v bs key Frame Heap)|right;exact(YoG u v bs 72 20 key Frame Repeat)].
+change(FLOOKUP(globals(Yl v))(strlit "scratch_ptr")=Some(ValWord sp));rewrite Frame;exact Su.
- intros u v Mu(R&_)Ku Mark[Qu Su];split.
+destruct Qu as[[(I&Low&End)|Heap]|Repeat].
*left;left;split;[|exact(conj Low End)]. exact(Y8T u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R I(or_introl eq_refl)Mu Ku Mark).
*left;right;exact(YdaC u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R Heap(or_introl eq_refl)Mu Ku Mark).
*right;exact(YgTY u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R Repeat(or_introl eq_refl)Mu Ku Mark).
+rewrite(YdbY u v bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" key R(or_introl eq_refl)Mu Ku Mark);[exact Su|unfold YxK;cbn[List.map List.In];tauto].
- exact(conj Query Sp).
- exact Fr.
- exact Ms.
- exact Tables.
- exact Phase.
- exact Key.
- intros block last v At[Qb Sb]K R Body.
apply(YgTT bs pl rows n bo arr tx log builder msg fence first child block last key v Fr(path_mapped _ _ _ _ Ms At)R K Qb);[|exact Body].
intros en fin Visit K' Keep R' Read;pose proof(reached_trans _ _ _ _ _ _ At Visit)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
destruct(Ydy1 input ctxt initial k en after_block_read en D Root(reached_root _ _))as(owner&nib&B&Nib&Below&Sponge).
pose proof R' as(Tables' &Links' &Warm').
pose proof Tables' as(_&_&_&_&_&_&_&_&_&_&_&_&Bg&_);rewrite Bg in B;injection B as<-.
assert(Order:forall off,off=168 \/off=176 ->w2n bs<=w2n(Y8(memory en)child off)).
{ intros off O;pose proof(Yfu9 en bs pl rows n bo arr tx log builder msg fence first child Tables' Links' off O);lia. }
pose proof(YaP _ _ _ _ Hit)as Time;rewrite Run,Read in Time;cbn[snd]in Time.
exact(YgTU input ctxt initial k en fin v lower bs pl rows n bo arr tx log builder msg fence first child nib sp D Root U P ltac:(lia)R' Sponge Nib Below Fr(eq_trans Keep Sb)Cap Order Read).
- exact Run.
Qed.
End QbaF.
Module QbaG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qat Qez QcQ QT Qod QQb QJ Qab QaL QN QaT QbaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Import Qao.
Import finite_map.
Import lemmas.
Import SourceSemantics Parameters.
Import QbRX QcQ QcI Qa7 Qau.
Local Opaque guestAst.
Import QbaB QbaC.
Import panProps.
Import QbaF.
Import finite_map.
Import Qcw.
Import alignment.
Import QnN Qcv Qau Qar QbA Qab QaT Qbh QaK QcI Qae.
Lemma YgTb {F}(s:state 64 F)hp owns members specs items base spec key b len:Ydc s hp owns members -> (forall r,List.In r items ->List.In r members) ->List.Forall2(YaU s base)specs items ->List.In spec specs ->owns b len ->w2n b<=w2n key ->w2n key+24<=w2n b+len ->w2n b+len<=w2n hp ->aligned 3 key -> (exists h item,Yn s h/\Yao s base(record_offset spec)(Yq item) /\YaR s h item/\Yav item=20) ->Yn s hp ->Yfr s base(record_offset spec)20 key.
Proof.
intros Group Members Bind Member Own Lo Hi End Al(h&r&H&Slot&R&Bytes)Ptr.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Ybo s base specs items spec Bind Member)as(pre&actual&post&Ord& (Field&_)).
assert(I:List.In actual members)by(apply Members;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(Ready&Apart).
assert(Eq:r=actual)by(apply(Ya8 s hp hp r actual(proj1 R)Ready);pose proof(proj2 Slot)as A;pose proof(proj2 Field)as B;rewrite A in B;now injection B).
subst actual;apply(Yg79 s base(record_offset spec)20 key hp r Ptr Slot R Bytes Al ltac:(lia)ltac:(lia)).
intros q sz c n[-> ->]Seg;specialize(Apart b len c n Own Seg);unfold YU in*;lia.
Qed.
End QbaG.
Module QbaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbaG QnN QaQ Qeq Qa0 QaT Qbk.
Open Scope N_scope.
  Theorem YWf {F}(s:state 64 F)bs tx msg fence first ca: (exists owns,YZ s bs tx msg fence first owns/\owns ca 24) ->aligned 3 ca ->Yb1 s bs tx ->Yfr s tx 8 20 ca/\Yfr s bs 72 20 ca.
Proof.
intros(owns& (hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&B&T&_&Group&_&Bounds) &Own)Al(Acc&Block).
destruct(Bounds ca 24 Own)as(_&_&End).
split.
- refine(YgTb s hp _ _ tx_rows fresh tx(Build_record_table 8 20 24 32)ca ca 24 Group _ T(or_introl eq_refl)Own(N.le_refl _) (N.le_refl _)End Al Acc Ptr).
intros r I;apply in_or_app;left;apply in_or_app;auto.
- refine(YgTb s hp _ _ _ old bs YaJ ca ca 24 Group _ B _ Own(N.le_refl _) (N.le_refl _)End Al Block Ptr).
+intros r I;apply in_or_app;left;apply in_or_app;auto.
+apply in_or_app;right;now left.
Qed.
End QbaH.
Module QgW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qlt QbaH Qb3 QZ QvH Qni Q68 Qeq Qcv QXd QnN QaL QaQ Qau QaT Qae QbA Qa0.
Open Scope N_scope.
  Definition Yci {F}(x:state 64 F)bs tx msg fence first ca:Prop:=aligned 3 ca/\w2n msg+176<=w2n ca/\ exists owns,YZ x bs tx msg fence first owns/\owns ca 24.
Section Keys.
Context {F:Type}(x y:state 64 F)(bs tx msg fence first ca:word 64).
Local Abbreviation Key:=(fun z=>Yci z bs tx msg fence first ca).
Lemma YgTc pl rows n bo arr log builder:Yam x bs pl rows n bo arr tx log builder msg fence first ->Yn x ca ->aligned 3 ca -> (exists owns,YZ y bs tx msg fence first owns/\owns ca 24) ->Key y.
Proof.
intros(hp&_&_&_&Hp&_&_&_&_&_&Mf&Fh&_)Ptr Al R.
pose proof(Yde x ca hp Ptr Hp)as Eq;subst hp;split;[exact Al|split;[lia|exact R]].
Qed.
Lemma YTI:Yfk x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al&Low&owns&R&Own);destruct(Pass owns R)as(more&T&Grow).
split;[exact Al|split;[exact Low|exists more;exact(conj T(Grow ca 24 Own))]].
Qed.
Lemma Ycf:Ycc x y bs tx msg fence first ->Key x ->Key y.
Proof.
intros Pass(Al&Low&owns&R&Own);split;[exact Al|split;[exact Low|exists owns;auto]].
Qed.
Lemma YgTd:Key x ->~YcL bs ca.
Proof.
intros(_&Low&owns& (hp&_&_&_&_&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&_&_&_&Bounds) &Own).
destruct(Bounds ca 24 Own)as(_&_&End);intros[A|[A _]];lia.
Qed.
Lemma YlT:Key x ->Yb1 x bs tx ->Yfr x tx 8 20 ca/\Yfr x bs 72 20 ca.
Proof. intros(Al&_&R)Ix;exact(YWf x bs tx msg fence first ca R Al Ix). Qed.
  Lemma YgTe spec hp row:Key x ->List.In spec tx_rows ->record_key_size spec=20 ->Yj x tx(record_offset spec)=panSem.Word(Yq row) ->Yn x hp ->Ybj x hp row ->YJ2 hp row ca.
Proof.
intros(Al&_&owns& (top&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&T&_&Group&_&Bounds) &Own)Member Size Slot H Ready.
pose proof(Yde x hp top H Ptr)as Eq;subst top.
destruct(Ybo x tx tx_rows fresh spec T Member)as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R&Apart).
assert(Eq:row=actual)by(apply(Ya8 x hp hp row actual Ready R);pose proof(proj2 Field)as B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_&_&End).
refine(Yebs hp row ca 3 Al ltac:(lia)End _).
intros b len c n[-> ->]Seg;exact(Apart ca 24 c n Own Seg).
Qed.
End Keys.
End QgW.
Module QbaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaC QaD QbU3 Qba5 QbU5 Qba7 QbU0 QbU7 QbUN QbUI QbU1 QeB Qat QZ Qag QU QPg QQD Qvk Qao Qa8 QaE QQ Qcp QbB QaL QN Qau QG3 QGh QaT Qae Qa0 QcI QgW QaxM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panProps.
Import Parameters.
Lemma YgTf {F}(s:state 64 F)bs tx msg fence first hp outer target:Yci s bs tx msg fence first target ->Yj s tx 32=Word(Yq outer) ->Yn s hp ->YaR s hp outer ->YNN s hp outer target.
Proof.
intros Key Slot H Row;right.
exact(YgTe s bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer Key ltac:(cbn[tx_rows List.In];tauto)eq_refl Slot H(proj1 Row)).
Qed.
Theorem YgTg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec:let builder:=BuilderKeyBuffer buf in mapped s ->YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YGO s tx prior log kb address lo items hp outer registry count ->w2n log+YP<=w2n tx ->Yci s bs tx msg fence first target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->YFU s ->YH ev ->Ya6 s ev rec ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->Ya6 t ev rec/\forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)After Low Addr K Table Four Fr Stack Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&_&TxEnd&FM&MF&FH&_).
assert(Room:w2n log+YP<=w2n hp)by lia.
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeWu s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YUp outer active).
assert(Group:Ydc s hp owns(outer::(items++rest))).
{ apply(YxE s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsL _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsL _ _ _)I0)))]. }
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yqo,s)=(None,u))in Sel.
destruct(YgGz s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro(YgTf s bs tx msg fence first hp outer target Low(proj2 Slot)H Ro)Table Addr Group Diff Bounds Log Sel)as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y7r k ->keeps_key k Ydu Yqo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
split.
2:{ intros watch High.
rewrite<-(YgTM s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgTL u t h log src kb ret(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read. }
refine(YgGu u t h log src kb ret ev rec(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)Fr(YgGx s u tx hp log kb outer registry target ev rec M Live Room Fr Stack Table Addr Sel)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[YEw evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcZ _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yq r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yq r))s)in*.
assert(T:Ya u(strlit "inner")(Yq r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
split.
2:{ intros watch High.
refine(YgTL u t hp log r kb ret M H Fit(YiF s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read. }
refine(YgGu u t hp log r kb ret ev rec M H Fit(YiF s u hp r eq_refl Tr)Far Room Fr(Yra s u ev rec eq_refl Stack)_ J Cap T Ku Tail).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End QbaI.
Module QbaJ.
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
Import QaC QLn QbUA QbUH Qba8 QbUN QbUM QbUI Qci QZ QU QPg QQD QJU Qvk Qaa QaE QaxT QQ Qcv Qajg QaL QN Qar Qau QG3 Qb9Q QaT Qae QbA QkR Qa0 Qfj Qad QgW QbaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgTh {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:mapped s ->YbK s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YGO s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->YgD t/\YfV s t tx msg.
Proof.
intros M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_&G&ND&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:forall stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy -> (forall b len a,owns b len ->YU b len log YP ->YA b len a ->memory t a=memory s a) -> (forall q b len a,List.In q active ->Yq q<>Yq outer ->YV q b len ->YA b len a ->memory t a=memory s a) ->YgD t/\YfV s t tx msg).
{ intros stop Pt Align Grow Keep Peer.
split;[exists stop;refine(conj Pt(conj _(conj(proj2 Grow)Align)));lia|].
split.
- unfold Yj;apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- assert(Pass:forall spec,call_mark spec ->Ygq s tx spec ->Ygq t tx spec).
{ intros spec Kind(h&r&Ph&ReadSlot&Tr).
unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
exists stop,r;split;[exact Pt|split].
+assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;rewrite(Keep tx 72);[exact ReadSlot|left;right;split;reflexivity|right;lia|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+apply(YYT t hp stop r);[|lia].
refine(YeM s t hp r Tr D B _).
intros b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybo _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q active)by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite ReadSlot in Read;injection Read as Same.
pose proof(Ya8 s hp hp r q(proj1 Tr) (proj1(proj1 G q I))Same)as IdR;subst r.
refine(Peer q b len a I _ Seg Cell).
unfold active in ND;rewrite map_app in ND;pose proof(proj1(YOm _ _ ND))as Dist;rewrite map_app in Dist.
exact(Yf2p s tx _ _ Tx(proj2(YOm _ _ Dist))spec(Build_record_table 32 20 24 8)_ _ Member ltac:(cbn[tx_rows List.In];tauto)ltac:(destruct Kind as[->| ->];cbn;discriminate) (proj1 Binding)Slot). }
intros(A&C);exact(conj(Pass _(or_introl eq_refl)A)(Pass _(or_intror eq_refl)C)). }
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeWu s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YUp outer active).
assert(Group:Ydc s hp owns(outer::(items++rest))).
{ apply(YxE s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsL _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsL _ _ _)I0)))]. }
assert(Width:Yav outer=20).
{ destruct(Ybo _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yq outer=Yq q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yq q))in Sq;congruence).
rewrite(Ya8 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+destruct(YgHG s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro(YgTf s bs tx msg fence first hp outer target Created(proj2 Slot)H Ro)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YsL;auto.
+destruct(YgHG s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro(YgHM s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YsL;auto.
+destruct(YgTQ s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YsL;auto.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YUp r items).
assert(Group:Ydc s hp owns(r::(rest++active))).
{ apply(YxE s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YsL _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yq r<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YsL _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeIi s hp kb r Al Tr Earlier)as Q.
destruct(YgH2 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&Aln&Grow&Id&_&_&Gt&Keep&Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End QbaJ.
Module QbaK.
Import QcR QdV.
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
Import QbYO QLn QbUU QbNP Qzw Qt4 QbaJ Qba1 QbUI QFt QbU1 Qat Qci QT QU Qan Qvk Qcg QaE QSt QQ QbO Qt5 Qod Qb9l Qac Qai QJ Qeq Qab Qwy QY Qaj8 QaL QaQ QQX QN Qau QG QG3 QaT QdS Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YgTi input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->account_key_phase true s tx target ->Yfm s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YFU s ->YFU en) /\YfV s en tx msg/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YGO en tx prior log kb address lo items hp outer registry count/\ evaluate(Yrp,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgGq s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcW x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgHa input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:YfV s after tx msg).
{ refine(Yhg s account after tx msg(YgP s account tx msg Entry)_).
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Visit.
refine(proj2(YgPg bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first body s M _ account after target v At(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)) (account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)Arg Read)).
intros x y rv AtW Rm Wit.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Where)as(bs' &nib&Found&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in Found;injection Found as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Wit)as Tl.
destruct(Yx6 input ctxt s0 k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)ltac:(lia)Nib Before Wit)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(YgPd bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x y hp Rm(YW9 input ctxt s0 k x y lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first nib rv D Where U P ltac:(lia)Rm ltac:(lia)Nib Before Wit)H Dom Be Keep). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHH head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(Yhg s after x tx msg Save(YgP after x tx msg E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YgTj {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb6 s tx ->Yb1 s bs tx ->w2n addr+27<=w2n bs+80 ->account_key_phase true s tx addr/\Yfm s bs addr.
Proof.
intros R Floor Ix Early.
pose proof Ix as((hp&r&H&Slot&Row&Size) & (top&q&P&Cell&Tr&Width)).
pose proof R as(_&_&_&_&_&_&_&Order&_).
split;[right|exact(YgTG s bs pl rows n bo arr tx log builder msg fence first addr R(proj2 Ix) (or_introl Early))].
- exists hp,r;refine(conj H(conj Slot(conj Row(conj Size _)))).
pose proof(Floor(Build_record_table 8 20 24 32)(Yq r)(or_introl eq_refl)(proj2 Slot))as Sep.
unfold Yda3,Y9J,YdAz;left;rewrite Size;lia.
Qed.
Theorem YgTk input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yb1 y bs tx ->(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->YgD z/\YfV y z tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Older Body Bound.
assert(Keys:account_key_phase true y tx target/\Yfm y bs target).
{ destruct Position as[Early|High].
- exact(YgTj y bs pl rows n bo arr tx log builder msg fence first target(Yqa y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)High)|exact(conj(proj2 Iy)High)]. }
destruct Keys as(Phase&Block).
destruct(YgTi input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(YgTh en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v Me We Selected Before ltac:(lia)After A K T ltac:(right;destruct Position;[left;lia|now right])Update)as(Hf&Post).
split;[apply(Yb27 fin z);[now rewrite(f_equal(@globals 64 _)Frame:globals z=globals fin)|exact Hf]|].
exact(Yhg y en z tx msg Save(Yhg en fin z tx msg Post(YgP fin z tx msg Frame))).
Qed.
End QbaK.
Module QbaL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbq QT Qdd QQ QFz QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import QbIE QbUw QJ.
Import ListNotations.
Definition YgTl:=YffC++List.map strlit["st_be32";"st_be64";"htab_has";"jset";"htab_new";"get_pre_state_account_optional";"get_account_optional"]++YXl.
Definition write_calls:=Eval vm_compute in fold_left YqS YgTl storage_seed.
Lemma YgIp:forallb write_calls YXl=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgTm {F}(x z:state 64 F)sp f args body ls rt v:mapped x ->List.In f YXl ->Ymz sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ymz sp(globals z).
Proof.
intros M I0 Ptr(vs&_&Lk&_)Run.
rewrite(proj1 M)in Lk.
pose proof(Ypf YqS(@Yta(Ymz sp)F) (@YDk(Ymz sp)(YVU sp)F)YgTl storage_seed(YffB sp))as Env.
exact(Env f(proj1(forallb_forall _ _)YgIp f I0)vs body ls rt Lk(dec_clock x)z v M Ptr Run).
Qed.
End QbaL.
Module QbaM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbUu QbUw QbVP QbZf QbVQ Qih QT Qao QaH Qcd QaU Qbm QpX QQ QbO Qac QdH Qcp Qaq QJ Qab Qaj QfU QN SiteTracker.
Import QbUv QbaL QFz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma YgTn {F}(h x z:state 64 F)ev q r watch:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YKb q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaZ r ->YL3 ev watch ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ymo(fun _=>false)q=true).
{ destruct q;cbn[Yp5]in Check;try discriminate Check;cbn[Qaj.Ymo Qab.Ymo];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygj _ NoCalls q Read x z r(Yda _ _ _ _ C At)Run)as Eq.
now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Ywc _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbS _ _ _ _ _ _ A V Run))).
apply Away;destruct In as[<-|[]];cbn;auto 8.
Qed.
Theorem YgTo {F}(h t:state 64 F)ev rec r lower watch sp:Ymz sp(globals h) ->mapped h ->YH ev ->YL3 ev watch -> (forall site f args x body ls rt v z,List.In f YXl ->lreach opcode h site x ->YN site f args ->Ya6 x ev rec ->Ymz sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya6 z ev rec/\memory z watch=memory x watch) ->Ya6 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Ya6 t ev rec/\memory t watch=memory h watch.
Proof.
intros Ptr M Fr Away Write Init Run Good Time.
set(P:=fun x:state 64 F=>Ymz sp(globals x) /\Ya6 x ev rec/\memory x watch=memory h watch).
enough(P t)by exact(proj2 H).
refine(YET opcode h P YKb YgIB M _ _ _ YgIC r t(conj Ptr(conj Init eq_refl))Run _).
- intros x y Mx Eq D B(Sx&St&Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(YiC x y ev rec Eq St)|now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L(Sx&Px&Old)Body Flow.
split;[rewrite(proj1(YgID h x z ev q o(proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(YgIw h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px)|rewrite<-Old].
exact(YgTn h x z ev q o watch(proj1 M)(proj1 Px)Fr Check L Body Flow Away).
- intros site f args Check Here x body ls rt o z L(Sx&Px&Old)En Body Flow.
unfold P;rewrite<-Old.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgIB in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(YiC x z ev rec Eq Px)|now rewrite(f_equal fst Eq:memory z=memory x)].
+split;[rewrite(proj1(Y2v x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow));exact Sx|].
split;[|exact(YgSm x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow watch Away)].
exact(YgIv x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgIE f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeS _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(YgTm x z sp f args body ls rt v Mx W Sx En Body)|].
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End QbaM.
Module QbaN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbVP QbZf QbVR QbaM QbIR QZ QT Qww Qaa Qao Qhq QaU QQ Qbb Qcp Qaq QJ QN SiteTracker Qay Qbx.
Import QFz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YgTp {F}(h t:state 64 F)ev rec r lower kb bs watch sp:Ymz sp(globals h) ->YL3 ev watch ->scratchStart<=w2n watch ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) -> (forall site f args x body ls rt v z,List.In f YgIy ->lreach opcode h site x ->YN site f args ->Ya6 x ev rec ->Ymz sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya6 z ev rec/\memory z watch=memory x watch) ->Ya6 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Ya6 t ev rec/\memory t watch=memory h watch.
Proof.
intros Ptr Away High M Fr Key Fit Room Sk Write Init Run Good Time.
refine(YgTo h t ev rec r lower watch sp Ptr M Fr Away _ Init Run Good Time).
intros site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(YD bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (YdS x z(w2n kb)32 \/YdS x z(w2n(YD bs))52) \/Ya6 z ev rec/\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(Yxa guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Yda _ _ _ _(proj1 M)L)as C.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
destruct(YLz(set_locals ls(dec_clock x))z v(YD bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(YgIu x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yo;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QbaN.
Module QbaO.
Import Qb9h QcR QdV.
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
Import QbUt Qjn QLn QbNQ Qhb QbZo QbZn QPE QbNP Qzw Qt4 QbNo QbOJ QbZz Qba1 QbUb QbUw QbUc Qba2 Qba0 QbUf QFt QbNy Qr2 QbVM Qat QZ QT Qcl Qan Qvk Qao QaE QAJ QdI QQ Qa9 Qt5 Qac Qai Qaq QJ Qb0 Qeq QY QN SiteTracker QG Qay Qbx Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgTq input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache ->Ygg h tx ->G h ->R h items ->Yb1 h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->G x0/\R x0 items/\Yb1 x0 bs tx/\YfV h x0 tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u/\R u items/\Yb1 u bs tx/\YfV h u tx msg).
pose(RM:=YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgIr h t ev Inv r lower site0 x0 args0 M Ev Fr _ _ _(conj Gh(conj Rh(conj Ih(YgP h h tx msg eq_refl))))Run Time At0 Here0).
- intros x y Eq(Gx&Rx&Ix&Cx).
exact(conj(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx) (conj(YcW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx) (conj(YdY x y bs tx Eq Ix)(Yhg h x y tx msg Cx(YgP x y tx msg Eq))))).
- intros x y Mx Op(Gx&Rx&Ix&Cx).
pose proof(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy;split;[exact Gy|].
split;[exact(Yzk x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
+exact(YgIA x y bs pl rows n bo arr tx log builder msg fence first kb(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dm B(or_introl W)).
+pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Yhg h x y tx msg Cx(YgMO x y bs pl rows n bo arr tx log builder msg fence first hp(RM x Gx)(RM y Gy)H Dm B _)).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z Split At Here(Gx&Rx&Ix&Cx)En Body Bound.
assert(Keep:(G z/\ R z items) /\(Yb1 x bs tx ->Yb1 z bs tx) ->YfV h z tx msg ->Inv z)by(intros((A&B) &F)C;exact(conj A(conj B(conj(F Ix)C)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB At))Ev)as Ex.
destruct(YH0 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Yfw8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
refine(YgIA x z bs pl rows n bo arr tx log builder msg fence first kb(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia.
refine(Yhg h x z tx msg Cx _).
pose proof(RM x Gx)as(cursor&_&_&_&H&_&Lim0&_).
destruct Eff as[S|[W|W]].
+apply(YgMO x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros ptr A B;apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia.
+apply(YgMO x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros;apply W;right;lia.
+exact(YgT1 x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
+apply Keep.
*destruct(proj2(YgHu head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(conj Post Iwarm).
*exact(proj1(proj2(YgTE h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))x site args p ls rt v z At Here En Body).
+apply Keep.
*exact(YgTI input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(YgTF input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto) (proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+destruct(YgTH input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj A(conj B(conj Iz Cz))).
Qed.
End QbaO.
Module QbaP.
Import Qb9h Qm0 QcR QdV.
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
Import extra.
Import Q35 QbUx QFe Qjn QLn Qhb Qba3 QbZn Qba4 Qy7 QbNP Qyx QbU0 QbZk Qzw Qt4 Qba9 QbaK QbOJ QbUY QbUZ QbZf Qba2 QbUf QbVI QbUI QbUg QbO2 QbaN QbaO QFt QbNy QbFN Qr2 QbU1 Qih Qat QZ QT Qag QU QZy QfX Qd3 FirstDirectRows QSb Qww Qayy Qayx Qan Qvk QaF Qao QaG QyX Qhq QaE QaxP QaU QdI QQ Qbd Qt5 Qod Qb9l Qac Qai QaA Qcp Qaf Qc0 QJ QaW Qb0 Qeq Qab Qaj QgM QY QaxO QN QJV SiteTracker QG Qap Qay Qbx Qf0 Qd2 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Lemma sstore_route:exists n,Yf6(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YgTr {F} main(start a out:state 64 F)ev rec watch:reached main start Yz a ->eval a Yar=Some(ValWord(n2w 85)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Ye3 ev rec watch -> (forall h y r,reached main start(Yh guestFn_op_sstore)h ->Yl h=Yl a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->Ya6 y ev rec/\memory y watch=memory h watch) ->evaluate(Yz,a)=(None,out) ->YE out ev/\memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=YaY a(n2w 85)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->Ya6 x ev rec/\memory x watch=memory a watch ->Ya6 y ev rec/\memory y watch=memory a watch).
{ intros x y SF(St&Mem);split;[exact(YiC x y ev rec(f_equal(@Yx _)SF)St)|].
now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->Ya6 z ev rec/\memory z watch=memory a watch).
2:{ destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as((V&_) &Equal);exact(conj V Equal).
- destruct(Transfer z _ Run eq_refl)as((Ev&Cur&Empty&_) &Az).
pose proof(YI _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoS entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Act)as(Keys&Keep2).
split;[unfold YE;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ev|].
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
Theorem YgTs input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygg s tx ->Yb1 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->Yr2 ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya5 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Yk9 pl bs msg cache ->YbQ s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YL3 ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Ye3 ev rec watch ->YE t ev/\memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb0)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YgTr main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ysb s h ev rec Data Live)as Stack.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Yby h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Yj3 input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeo=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(ArgsKeys:forall x,Yl x=Yl s ->Yby h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yb1 x bs tx ->account_key_phase true x tx target/\Yfm x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YgTj x bs pl rows n bo arr tx log builder msg fence first target(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx) (proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdY s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgTp h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yaa _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgHu h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfwc x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))Fr Px Tables(Sk _ _(Yaa _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwR)as ->.
destruct Tables as(Rx&_&Links).
pose proof(Yhd x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfYE(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yaa _ _ _ _ At))Order Call watch High).
- destruct(YgHv h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YXk h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YNL x target args p ls rt(Yda _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgGo input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yra x c ev rec eq_refl Px) (YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Yct h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiP x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgSw input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Yct h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiP x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- assert(Ix:Yb1 x bs tx).
{ destruct(YMU h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIG h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache YpG u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Ch Gh Rh(YdY s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdY end0 x bs tx Close).
exact(proj2(YgTI input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target YpG read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YBL pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgTJ input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YoJ s h ws bs Eq Placed)Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
- destruct(YgTq input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Position PW(YoJ s h ws bs Eq Placed)Loc(proj2(YgP s h tx msg Eq)Marks)Gh Rh(YdY s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix&_).
destruct(YSO h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yct h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcW x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target/\Yfm c bs target).
{ pose proof(YdY x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YgTj c bs pl rows n bo arr tx log builder msg fence first target(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc) (proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase&Block).
destruct(YgTK input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YC7 c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgHH h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgTR en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(destruct Position;[left;lia|now right])A K T(WidthLookup(WidthQuery(YgGp x args ls rt(Yda _ _ _ _(proj1 Mh)At)En)))Fr(Yra mid en ev rec Frame(KeepQuery ev rec Fr(Yra x c ev rec eq_refl Px)))Update)as(St&Words).
split;[exact(Yra fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End QbaP.
Module QbaQ.
Import Qb9h QcR QdV.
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
Import QbUx Qjn QLn Qhb QbYF QbZn QbNP Qzw Qt4 QbaK QbOJ QbUY QbZz Qba1 QbUZ QbUw Qba2 Qba0 QbUf QbVI QbaO QFt QbNy Qr2 Qih Qat Qci QZ QT Qan Qvk Qao Qcg QaE QaU QdI QQ Qa9 Qt5 Qac Qai QJ Qb0 Qeq Qab QY QN SiteTracker QG Qay Qbx Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgTt input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache ->Ygg h tx ->G h ->R h items ->Yb1 h bs tx ->w2n tx+72<=w2n address ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->YgD t/\YfV h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Range:forall y,G y ->YgD y).
{ intros y Gy;pose proof(RM y Gy)as(hp&_&_&_&H&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
exists hp;split;[exact H|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
pose proof(proj2(YgTE h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))as(Warm&Prefix).
refine(YgIF h t ev(fun u=>YgD u/\YfV h u tx msg)r lower M Ev Fr _ _(conj(Range h Gh)(YgP h h tx msg eq_refl))Run Good Time).
- intros x y Mx(Gl&Dom&Byte&W) (Hx&Cx).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
split;[apply(Yb27 x y);[now rewrite Gl|exact Hx]|].
exact(Yhg h x y tx msg Cx(YgPG x y tx msg ltac:(lia)ltac:(lia)Hx Dom Byte ltac:(now rewrite Gl)W)).
- intros site f args x p ls rt v z In At Here(Hx&Cx)En Body Bound.
cbn[YXl List.map List.In]in In.
assert(Split:(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage")by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto 8).
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+destruct(Prefix x site f args p ls rt v z At Here Allowed En Body)as(Post&Gl).
split;[apply(Yb27 x z);[now rewrite Gl|exact Hx]|exact Post].
+split.
*destruct(proj2(YgHu head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(Range z(proj1 Post)).
*exact(Warm x site args p ls rt v z At Here En Body).
+split.
*apply(Range z);exact(proj1(proj1(YgTI input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound))).
*exact(YgTF input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto) (proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+assert(Ix:Yb1 x bs tx).
{ destruct(YMU h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIG head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache YpG u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdY end0 x bs tx Close).
exact(proj2(YgTI input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpG read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
destruct(YgTH input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj(Range z A)Cz).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YSO h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgTq input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as(Gx&R0&Ix&_).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YC7 y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdY x y bs tx eq_refl Ix)as Iy.
pose proof(YgTk input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr KeyArg Older Body Bound)as Post.
exact(conj(proj1 Post)(Yhg h x z tx msg Cx(Yhg x y z tx msg(YgP x y tx msg eq_refl)(proj2 Post)))).
Qed.
End QbaQ.
Module QbaR.
Import Qm0 QcR QdV.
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
Import extra.
Import QjC QFe QLn QbZn Qy7 Qyx QbWm Qzw Qt4 QbYG QbaQ QFt QC8 Qr2 Qat QZ QT Qag QZy Qfb QSb Qayy Qayx Qan QaF Qao QyX QaE Qgy QaxP QdI QQ Qb9l Qac Qai Qaf Qc0 QJ QaW Qeq Qaj QY QaxO QN SiteTracker QG Qay Qbx Qd2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgTu input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yy7 s ev msg bs ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Ygg s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YfV s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb0)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgSz s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Lookup).
pose proof(proj2(Ygl s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(YgPI main sys s t ev rec tx msg(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ysb s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeo=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yj3 input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Yby h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Ygg h tx)by(exact(proj2(YgP s h tx msg Eq)Marks)).
destruct(YgTt input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yaa _ _ _ _ A))Safe Ptr Cell(YiP s h bs target Eq Account)Ch Sep Position PW(YoJ s h ws bs Eq Placed)Location Hm HereG(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (YdY s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as(Range&Records).
exact(conj(Yhg s h y tx msg(YgP s h tx msg Eq)Records)Range).
Qed.
End QbaR.
Module QbaS.
Import QcR QdV.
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
Import extra.
Import QLn QbaP QbZn Qy7 QbWm Qzw QbaR QC8 Qr2 Qat QZ QT QZy Qd3 Qfb Qan QaF Qaa Qao QaG QaE Qgy QdI QQ Qai QJ QN QG Qay Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgTv input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yy7 s ev msg bs ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Ygg s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YfV s t tx msg/\YE t ev/\Yj t ev 112=Yj s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call.
split;[exact(YgTu input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Call)|].
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgSz s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Lookup).
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->YE t ev/\memory t x=memory s x).
2:{ destruct(Watch _(or_introl eq_refl))as(A&W);exact(conj A(conj W(fun x H=>proj2(Watch x(or_intror H))))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(YcS s ev rec Sx)as Lo.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(YgTs input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache x D M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL GapK After O BA LowF Marks(proj2(proj2 Ix))Fr Gap Live R K Safe Ptr Cell Position Work PW Placed Location Prefix Sep Rows Gs Fetch Call _ ltac:(lia)ltac:(lia)Hd).
intros i I;apply Ne;cbn in I;lia.
Qed.
End QbaS.
Module QbaT.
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
Import QbND Qy7 QxV QbNA QbYr Qpu QbN9 QbIc QbId QbIb QT Qag QZy QfX Qd3 Qfb QSb Qayy Qayx QaF Qao Qaz0 QyX QaxP QaU QwR QfJ QdI QQ Qbd Qac Qai QaA Qaf Qc0 QJ QaW Qab QY QaxO QN QG Qap QkI Qt8 Qf0.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YgTw input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YOG start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YmL ev rec watch ->w2n rec<=w2n watch ->Ye3 ev rec watch ->cellP s ev rec watch(memory s watch) ->memory t watch=memory s watch.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Class High Hand Initial.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YLx input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YPt main sys s t _ _ _ sload_route Fn Path Fetch Ms Call)as Body.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 84)))).
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgDi start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(Yfuj input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfuO start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfgb start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfge input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfuL input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfgZ input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
set(en:=YaY s(n2w 84)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec watch(memory s watch)).
{ intros z r Eval Good.
refine(YzH en z _ _ _(fun x=>cellP x ev rec watch(memory s watch))r sload_route(Yxk _ _ Fn)eq_refl Ms(fun x y=>cellP_data x y ev rec watch(memory s watch))_ Eval Good).
intros u o B0 Flow.
refine(YgQx h u bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o watch Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi _ Order Frames Live B0 Flow Class High Initial).
intros p u0 At;exact(proj2(All p u0(reached_trans _ _ _ _ _ _ Body At))). }
destruct(YaD YF Yz s)as(kk&W).
destruct(YgS s t(n2w(84))kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Act)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 watch Hand);exact Az.
Qed.
End QbaT.
Module QbaU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcC Qpu QC8 Qat QZ QZy Qey Qab QN Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Lemma layout_head_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:FLOOKUP(globals s)Yeo=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YOG start(Yl s)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Key(ws&item&L&Work&_&Placed&Loc&Prefix&Gap&_)k H.
change(FLOOKUP(globals s)Yeo=Some(ValWord k))in H.
rewrite Key in H;injection H as<-.
exists ws,item;split;[exact Work|split;[|]].
2: { destruct Prefix as(Live&Clear&Buf&hp&old&fresh&warm&Lay&Sep).
split;[exact(YpV s(Yl s)ws item Live eq_refl eq_refl eq_refl)|].
split;[exact Clear|split;[exact Buf|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Lay as(P&Al&Lim&_).
exact(YrP s(Yl s)bs pl rows n bo arr tx log _ msg fence first hp hp old fresh warm Lay P Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros b len[(-> & ->)|Seg].
- destruct Placed as(_&_&_&tab&_&_&_&_&Ptr&Bound&_).
destruct Prefix as((_&_&_&_&_&_& (_&Slot) &_&Span&_) &_).
unfold Yj in Slot;rewrite Slot in Ptr;injection Ptr as<-;left;lia.
- pose proof(Gap bs 80 b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in*;tauto.
Qed.
End QbaU.
Module QbaV.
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
Import QLn QbYF Qci QT QU QfX QaF Qao Qcg QaU QQ Qbd QaA Qcp QJ Qab Qaj QrL QgM QN QJV Qap.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma linked_dispatch {F} main(start a out:state 64 F)ev rec op tx msg:List.In op YB2 ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n tx+72<=scratchStart ->w2n msg+176<=scratchStart ->let Q:=fun y=>YfV a y tx msg/\YgD y/\Ya6 y ev rec in(forall h y r,reached main start(Yh(YuK op))h ->Yl h=Yl a ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->Q y) ->evaluate(Yz,a)=(None,out) ->YfV a out tx msg.
Proof.
intros Byte Site Fetch M Fe Gap Low Tx Msg Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(I&R&St).
split;[exact(Yhg a x y tx msg I(YgP x y tx msg SF))|].
split;[apply(Yb27 x y);[now rewrite(f_equal globals SF:globals y=globals x)|exact R]|].
exact(YiC x y ev rec(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en z op _ _ ret(YGT op Byte)(YGS op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en z op _ _ exn(YGT op Byte)(YGS op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz&Range&Ez&Cz&Bz&Sz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(Yhg a z out tx msg Qz _).
refine(Yhg z u out tx msg _(YgP u out tx msg End)).
refine(YgPG z u tx msg Tx Msg Range D B _ _).
+apply Keys;cbn;tauto.
+intros loc Hi;apply Words;lia.
Qed.
End QbaV.
Module QbaW.
Import Qch QQk QbZw QCy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFe Qjn QLn QPE QbIP QbNl QbIQ QbZx QbIR QbZy Qat QT Qa2 Qxm Qww QDr Qaa Qao Qhq QdL QdI QQ Qa9 Qno Qbb Qt5 Qb9l Qac Qjo Qaq QJ Qab QN Qau SiteTracker Qay Qbx QdS Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)).
Hypothesis Order:Yal bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.
Local Abbreviation Cx:=(fun x:state 64 F=>YbQ x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YgTx(x y:state 64 F)site f args body ls rt v:lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YG0 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->Cx x ->YbD x msg ->Yb6 x tx ->FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\ YfV x y tx msg/\YbD y msg/\Yb6 y tx/\ (forall addr,Yfm x bs addr ->Yfm y bs addr) /\Cx y.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Fields.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YG0 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YwR)as ->.
pose proof(YVn h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfgA h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
split;[exact(eq_trans(YbP(strlit "ev")_(YbL _ 8)_ warm_ev c y _ C Run)Ex)|].
destruct(YgTD c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb Mx Fr Ex Sx(YiU x c fl ev a' b' eq_refl Car)L Order(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Warm Fields Run)as(Keep&Wy&Fy&Key&Cy).
exact(conj(Yhg x c y tx msg(YgP x c tx msg eq_refl)Keep) (conj Wy(conj Fy(conj(fun addr K=>Key addr(YiP x c bs addr eq_refl K))Cy)))). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/YdS x y(w2n kb)32 \/YdS x y(w2n(YD bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YWm x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxa guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
destruct(YLz c y v(YD bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En QDr.charge_lookup)as ->.
destruct(YIX c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W);split;[now rewrite Gl|].
exact(YgTC x y bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Cache Warm Fields Gl D B W).
Qed.
Theorem YgTy(x:state 64 F)site fn args: (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Cx h ->YbD h msg ->Yb6 h tx ->lreach(Yh guestFn_op_sload)h site x ->YN site fn args ->(YG0 fn=true \/fn=strlit "get_storage") ->YfV h x tx msg/\YbD x msg/\Yb6 x tx/\Cx x/\ (forall addr,Yfm h bs addr ->Yfm x bs addr).
Proof.
intros All Ch Wh Fh At Here AllowedSite.
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\YfV h u tx msg/\ YbD u msg/\Yb6 u tx/\Cx u/\ forall addr,Yfm h bs addr ->Yfm u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E&R&W&Fld&Cu&K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yhg h u z tx msg R(YgP u z tx msg Eq))|].
split;[change(YbD(Yl z)msg);rewrite Eq;exact W|].
split;[change(Yb6(Yl z)tx);rewrite Eq;exact Fld|].
split;[exact(YcT u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(YiP u z bs addr Eq(K addr A)). }
assert(Initial:P h)by exact(conj Ev(conj(YgP h h tx msg eq_refl)(conj Wh(conj Fh(conj Ch(fun addr A=>A)))))).
assert(Calls:YlG(Yh guestFn_op_sload)h P YG0).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E&Ru&Wu&Fu&Cu&K).
destruct(YgTx u z q f argv bdy ls rt v Visit Call Allowed En Run E(All q u Visit)Cu Wu Fu)as(Ez&Rz&Wz&Fz&Kz&Cz).
apply(Move z(Yl z)eq_refl).
exact(conj Ez(conj(Yhg h u z tx msg Ru Rz)(conj Wz(conj Fz(conj Cz(fun addr A=>Kz addr(K addr A))))))). }
assert(End:P(Yl x)).
{ destruct AllowedSite as[AllowedSite| ->].
2:{ exact(proj1(Yfw4 h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Calls At Here)). }
set(cut:=fun p=>forallb(fun q=>negb(YZB fn q))(subs p)).
assert(Test:contextual_prefix_check(fun _=>false)cut YG0(Yh guestFn_op_sload)=true).
{ unfold cut;apply existsb_exists in AllowedSite as(g&In&E);apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. }
destruct(YgTB(Yh guestFn_op_sload)h P(proj1 M)cut YG0 Calls Test(Move h(Yl h)eq_refl Initial)site x At)as[End|(p&y&Hit&Tail)];[exact End|exfalso;exact(YkS _ _ _ _ _ _ Hit Tail Here)]. }
destruct(Move(Yl x)x eq_refl End)as(_&Rx&Wx&Fx&Cache&Kx).
exact(conj Rx(conj Wx(conj Fx(conj Cache Kx)))).
Qed.
End Prelude.
End QbaW.
Module QbaX.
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
Import panLang.
Import QeR Qbf QFe Qjn QLn QbYF QbZt QbZn QbXD QtI Qy7 QbNk QbNl QbaW QbIV QbNx QbZx QbIR Qr2 Qih Qci QZ QT Qaw Qan Qao Qcg QgF QaU QdL QdI QQ QbO Qa9 Qno Qy6 QfH Qt5 Qb9l Qac Qai QdH Qcp Qaq QJ Qb0 Qaj QY QN Qau SiteTracker QG QKH Qay Qbx QdS Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgTz input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Qau.Yau(fun base len=>(base=tx/\len=72) \/(base=msg/\len=176))cache ->YbD h msg ->Yb6 h tx ->Ygg h tx ->w2n rec+104<=w2n ev ->Yh4 h ev rec ->YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->YfV h t tx msg/\YgD t/\Ya6 t ev rec.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache Sep Warm Fields Marks Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfgM h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
pose proof(proj1 Links)as(hp&_&_&_&HeadHp&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
assert(Range:YgD h).
{ exists hp;split;[exact HeadHp|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
set(Q:=fun y=>YfV h y tx msg/\YgD y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Keep&Hp).
split;[refine(Yhg h x y tx msg Keep _)|apply(Yb27 x y);[now rewrite(f_equal snd Eq:globals y=globals x)|exact Hp]].
split;[unfold Yj;now rewrite(f_equal fst Eq:memory y=memory x)|exact(Y7T x y tx Eq Dom Byte)]. }
assert(Post:Q t);[|exact(conj(proj1 Post)(conj(proj2 Post)(proj1(proj1 Bank))))].
refine(Y2W(Yh guestFn_op_sload)h Q Move YOF _ M sload_checked r t(conj(YgP h h tx msg eq_refl)Range)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Pre&Hx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(YeS _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Early:YG0 f=true \/f=strlit "get_storage" ->YfV h x tx msg/\YbD x msg/\Yb6 x tx/\ YbQ x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ (forall addr,Yfm h bs addr ->Yfm x bs addr)).
{ exact(YgTy h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x site f args(fun q u L=>All q u(Yaa _ _ _ _ L))Cache Warm Fields Visit Here). }
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Enter))as Root.
pose proof(Qaw.Yab _ _ _ D)as Base.
assert(PostHeap:Yb25 0 body(set_locals ls(dec_clock x))).
{ destruct(Yb2Q _ _ _ _ _ _ _ Here En(proj1 Mx))as[SafeBody|Writer].
- exact(YwY QG.entry_call start 0(proj1 Map)Base(Ywd start Map Base) (body,set_locals ls(dec_clock x))Root SafeBody).
- exact(Yb2S QG.entry_call start 0(proj1 Map)Base(Ywd start Map Base)_ _ _ _(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit At))Writer). }
refine(PostHeap _ _ Body _(N.le_0_l _)Hx).
destruct o as[[]|];exact Logic.I||contradiction. }
refine(Yhg h x z tx msg Pre _).
unfold YOF in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEu _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
exact(YgPG x z tx msg ltac:(lia)ltac:(lia)Hx Dom Byte(Keys(strlit "heap_ptr")ltac:(cbn;tauto))LowW).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[unfold Yj;now rewrite(f_equal fst Eq:memory z=memory x)|exact(Y7T x z tx Eq Dom Byte)].
- apply bool_decide_spec in Ch;subst f.
destruct(Early(or_introl eq_refl))as(_&Wx&Fx&Cx&_).
destruct(Yxa guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb ltac:(lia)Visit Here En Body Flow)as(Gl&Words).
exact(proj1(YgTC x z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 ltac:(lia)Order Cx Wx Fx Gl Dom Byte(or_intror(or_introl Words)))).
- apply bool_decide_spec in Ch.
assert(Quiet:YeV f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+destruct(Early(or_intror eq_refl))as(_&Wx&Fx&Cx&Keys).
pose proof(proj2(Yfw4 h x(fun _=>True)site args(proj1 M)Logic.I ltac:(unfold QdL.YlG;intros;exact Logic.I)Visit Here))as Shape;subst site.
pose proof(YgT0 h x ev cm target kb M Fr Ev Kb ltac:(lia)Safe Ptr Cell Visit)as T.
destruct(YfwR x target args body ls rt(proj1 Mx)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
refine(Yhg x c z tx msg(YgP x c tx msg eq_refl)_).
exact(YgT6 input ctxt s0 k sys c z bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Enter)U P Sponge PL Nib Work(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr(YiP x c bs target eq_refl(Keys target Key)) (All _ _ At)Order Fx(Y7T x c tx eq_refl eq_refl eq_refl(proj2 Pre Marks))Body ltac:(lia)).
+assert(Allowed:YG0 f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Early(or_introl Allowed))as(_&Wx&Fx&Cx&_).
exact(proj1(proj2(YgTx h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x z site f args body ls rt v Visit Here Allowed En Body(proj1 Current) (All _ _ At)Cx Wx Fx))).
Qed.
End QbaX.
Module QbaY.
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
Import extra.
Import QjC QbND QFe QLn QbaV QbZn Qy7 QbWm QbNA Qpu QbaU QbaX QC8 Qr2 QbN9 QbIc QbId QbIb Qat QZ QT Qag QZy Qfb QSb Qayy Qayx Qan QaF Qao QyX Qgy QaxP QdI QQ Qno Qb9l Qac Qai Qaf Qc0 QJ QaW Qab Qaj QY QaxO QN QG Qay Qbx QdS Qd2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgU0 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yy7 s ev msg bs ->Yb6 s tx ->YbD s msg ->Ygg s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YfV s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb0)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
destruct Layout as(ws&cache&items&Work&_&_&_&Prefix&Sep&_).
destruct(YgSz s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Lookup).
pose proof(proj2(Ygl s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(linked_dispatch main sys s t ev rec 84 tx msg ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ysb s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeo=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(YgDi start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 ltac:(lia) (Sk _ _(reached_root _ _))Order ltac:(rewrite Eq;exact Head))as Entry.
pose proof(Yfuj input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfuO start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfgb start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfge input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfuL input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfgZ input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Hw:YbD h msg)by(change(YbD(Yl h)msg);rewrite Eq;exact Warm).
assert(Hf:Yb6 h tx)by(change(Yb6(Yl h)tx);rewrite Eq;exact Fields).
assert(Hm:Ygg h tx)by(exact(proj2(YgP s h tx msg Eq)Marks)).
destruct(YgTz input ctxt s0 k lower sys h y bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL Sk Safe Ptr Cell(YiP s h bs target Eq Account)Ch ltac:(intros base len c count[A|A]Seg;apply(Sep base len c count);tauto)Hw Hf Hm Gap Stack Frames Eval Good End)as(Records&Range&Startup).
exact(conj(Yhg s h y tx msg(YgP s h tx msg Eq)Records)(conj Range Startup)).
Qed.
End QbaY.
Module QbaZ.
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
Import extra.
Import QLn Qy7 QbWm Qpu QbaT QbaU QbaY QC8 Qr2 Qat QZ QT QZy Qd3 Qfb Qan QaF Qaa Qao QaG Qgy QfJ QdI QQ Qno Qai QJ QN QG QkI QdS Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgU1 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yy7 s ev msg bs ->Yb6 s tx ->YbD s msg ->Ygg s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YfV s t tx msg/\YE t ev/\Yj t ev 112=Yj s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
split;[exact(YgU0 input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb D M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Fields Warm Marks K Layout Fetch Call)|].
pose proof(YgDj input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call)as((StackT&_) &_).
split;[exact(proj1(proj1 StackT))|].
assert(Watch:forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->memory t x=memory s x).
2:{ exact(conj(Watch _(or_introl eq_refl))(fun x H=>Watch x(or_intror H))). }
intros x Where.
pose proof(proj1 Live)as Sx.
pose proof(YcS s ev rec Sx)as Lo.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YmL ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YgTw input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End QbaZ.
Module Qbaa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qjr QbYo QbI6 QPE Qat QU QbI QaU QAF QQ Qac Qos QeN QJ Qab Qaj QN QdY.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgU2 {F} body(start s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b key sh f es q r:arithmetic_reader 5 f=true ->mapped start ->reached body start(panLang.DecCall key sh f es q)s ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->Yah r ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgQp s t ev/\YlP s t) /\(Yad s ev ->Yad t ev) \/exists u last w,reached body start q u/\mapped u/\Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\ (YgQp s u ev/\YlP s u) /\(Yad s ev ->Yad u ev) /\locals u=locals s|+ (key,w) /\evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yit body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(Y6U o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
pose proof(Yfe2 s _ _ bd ls rt _ z Ar Ms Entry Body)as Heap.
assert(Cells:YgQp s z ev).
{ refine(reader_invocation body start(fun u=>YgQp s u ev)f Ar _ Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site(fun _ _=>eq_refl)Entry Body Fl0).
intros x y Eq _ _ C i I;rewrite(f_equal fst Eq:memory y=memory x);exact(C i I). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Ygr o z t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)|split;[split;[intros i I;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z);exact(Cells i I)|exact(Yfe1 s z t Ft Heap)]|]]].
2:{ destruct(Yz9 s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
apply(Yed s t ev);rewrite(f_equal(@Yx _)Ft:Yx t=Yx z).
unfold Yx;now rewrite Mz,Gz. }
set(u:=set_var key v(set_locals(locals s)z))in*.
destruct(Yz9 s z _ _ bd ls rt _ Ar(proj1 Ms)Entry Body)as(Mz&Gz).
assert(Buf:Yad s ev ->Yad u ev).
{ apply(Yed s z ev);unfold Yx;now rewrite Mz,Gz. }
assert(Mu:mapped u).
{ assert(Bind:Yyp s u key f es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YTw _ _ _ _ _ Ms Bind). }
exists u,last,v;split;[exact Next|split;[exact Mu|split;[exact(Ygr o z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|split;[exact(conj Cells Heap)|exact(conj Buf(conj eq_refl(conj Tail Ft)))]]]].
Qed.
Lemma YgU3 {F}(s t u:state 64 F)ev:YgQp s t ev ->YgQp t u ev ->YgQp s u ev.
Proof. intros A B x H;exact(eq_trans(B x H)(A x H)). Qed.
Theorem YgU4 {F}(h t:state 64 F)q r root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b:mapped h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->evaluate(copy_bindings q,h)=(r,t) ->Yah r ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgQp h t ev/\YlP h t) /\Yad t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(YgQp h u ev/\YlP h u) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yl t=Yl last.
Proof.
intros Ms Buf0 Bh Run Good.
set(Post:=fun t:state 64 F=>Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\(YgQp h t ev/\YlP h t) /\Yad t ev \/exists u last c,reached(copy_bindings q)h q u/\mapped u/\Yad u ev/\Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\(YgQp h u ev/\YlP h u) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\Ya u(strlit "acc")c/\ evaluate(q,u)=(r,last) /\Yl t=Yl last).
change(Post t).
assert(Back:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Frame[(Fin& (K&H) &Bt)|(u&last&c&A&M&Buf&I&K&D&C&E&Eq)].
- left;split;[exact(Ygr h x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Frame Fin)|].
split;[|change(Yad(Yl y)ev);rewrite Frame;exact Bt].
split;[|exact(Yfe1 h x y Frame H)].
intros i Off;rewrite(f_equal(@memory 64 _)Frame:memory y=memory x);exact(K i Off).
- right;exists u,last,c;exact(conj A(conj M(conj Buf(conj I(conj K(conj D(conj C(conj E(eq_trans Frame Eq))))))))). }
assert(P0:YlP h h)by(repeat split;intros;reflexivity).
assert(G0:YgQp h h ev)by(intros i I;reflexivity).
pose proof(reached_root(copy_bindings q)h)as S0.
unfold copy_bindings in S0,Run.
destruct(YgQq _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done& (K&H) &Bt)|(u1&l1&v1&S1&M1&B1& (K1&H1) &Keep1&L1&R1&F1)];[left;exact(conj Done(conj(conj(YgU3 h h _ ev G0 K)(YN1 h h _ P0 H))(Bt Buf0)))|].
apply(Back _ _ F1).
pose proof(YgU3 h h u1 ev G0 K1)as G1.
pose proof(YN1 h h u1 P0 H1)as P1.
pose proof(Keep1 Buf0)as Buf1.
destruct(YgQs _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (K2&H2) &Keep2&A2&_&R2&F2).
apply(Back _ _ F2).
pose proof(YgU3 h u1 u2 ev G1 K2)as G2.
pose proof(YN1 h u1 u2 P1 H2)as P2.
pose proof(Keep2 Buf1)as Buf2.
destruct(YgQq _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S2 B2 R2 Good)as[(Done& (K&H) &Bt)|(u3&l3&v3&S3&M3&B3& (K3&H3) &Keep3&L3&R3&F3)];[left;exact(conj Done(conj(conj(YgU3 h u2 _ ev G2 K)(YN1 h u2 _ P2 H))(Bt Buf2)))|].
apply(Back _ _ F3).
pose proof(YgU3 h u2 u3 ev G2 K3)as G3.
pose proof(YN1 h u2 u3 P2 H3)as P3.
pose proof(Keep3 Buf2)as Buf3.
destruct(YgQq _ h u3 l3 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S3 B3 R3 Good)as[(Done& (K&H) &Bt)|(u4&l4&v4&S4&M4&B4& (K4&H4) &Keep4&L4&R4&F4)];[left;exact(conj Done(conj(conj(YgU3 h u3 _ ev G3 K)(YN1 h u3 _ P3 H))(Bt Buf3)))|].
apply(Back _ _ F4).
pose proof(YgU3 h u3 u4 ev G3 K4)as G4.
pose proof(YN1 h u3 u4 P3 H4)as P4.
pose proof(Keep4 Buf3)as Buf4.
destruct(YgQq _ h u4 l4 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S4 B4 R4 Good)as[(Done& (K&H) &Bt)|(u5&l5&v5&S5&M5&B5& (K5&H5) &Keep5&L5&R5&F5)];[left;exact(conj Done(conj(conj(YgU3 h u4 _ ev G4 K)(YN1 h u4 _ P4 H))(Bt Buf4)))|].
apply(Back _ _ F5).
pose proof(YgU3 h u4 u5 ev G4 K5)as G5.
pose proof(YN1 h u4 u5 P4 H5)as P5.
pose proof(Keep5 Buf4)as Buf5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(YgU2 _ h u5 l5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "sat_word")_ _ r Ar6 Ms S5 B5 R5 Good)as[(Done& (K&H) &Bt)|(u6&l6&v6&S6&M6&B6& (K6&H6) &Keep6&L6&R6&F6)];[left;exact(conj Done(conj(conj(YgU3 h u5 _ ev G5 K)(YN1 h u5 _ P5 H))(Bt Buf5)))|].
apply(Back _ _ F6).
pose proof(YgU3 h u5 u6 ev G5 K6)as G6.
pose proof(YN1 h u5 u6 P5 H6)as P6.
pose proof(Keep6 Buf5)as Buf6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(YgU2 _ h u6 l6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "words_of")_ _ r Ar7 Ms S6 B6 R6 Good)as[(Done& (K&H) &Bt)|(u7&l7&v7&S7&M7&B7& (K7&H7) &Keep7&L7&R7&F7)];[left;exact(conj Done(conj(conj(YgU3 h u6 _ ev G6 K)(YN1 h u6 _ P6 H))(Bt Buf6)))|].
apply(Back _ _ F7).
pose proof(YgU3 h u6 u7 ev G6 K7)as G7.
pose proof(YN1 h u6 u7 P6 H7)as P7.
pose proof(Keep7 Buf6)as Buf7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(YgU2 _ h u7 l7 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "extend_memory_cost1")_ _ r Ar8 Ms S7 B7 R7 Good)as[(Done& (K&H) &Bt)|(u8&l8&v8&S8&M8&B8& (K8&H8) &Keep8&L8&R8&F8)];[left;exact(conj Done(conj(conj(YgU3 h u7 _ ev G7 K)(YN1 h u7 _ P7 H))(Bt Buf7)))|].
apply(Back _ _ F8).
pose proof(YgU3 h u7 u8 ev G7 K8)as G8.
pose proof(YN1 h u7 u8 P7 H8)as P8.
pose proof(Keep8 Buf7)as Buf8.
destruct(YgQr _ h u8 l8 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S8 B8 R8 Good)as[(Done& (K&H) &Bt)|(u9&l9&v9&S9&M9&B9& (K9&H9) &Keep9&L9&R9&F9)];[left;exact(conj Done(conj(conj(YgU3 h u8 _ ev G8 K)(YN1 h u8 _ P8 H))(Bt Buf8)))|].
apply(Back _ _ F9).
pose proof(YgU3 h u8 u9 ev G8 K9)as G9.
pose proof(YN1 h u8 u9 P8 H9)as P9.
pose proof(Keep9 Buf8)as Buf9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(YgU2 _ h u9 l9 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _(strlit "add_sat")_ _ r Ar10 Ms S9 B9 R9 Good)as[(Done& (K&H) &Bt)|(u10&l10&v10&S10&M10&B10& (K10&H10) &Keep10&L10&R10&F10)];[left;exact(conj Done(conj(conj(YgU3 h u9 _ ev G9 K)(YN1 h u9 _ P9 H))(Bt Buf9)))|].
apply(Back _ _ F10).
pose proof(YgU3 h u9 u10 ev G9 K10)as G10.
pose proof(YN1 h u9 u10 P9 H10)as P10.
pose proof(Keep10 Buf9)as Buf10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact Buf10|split;[exact B10|split;[exact(conj G10 P10)|]]]]].
split.
- unfold Ya in*.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat(rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold Ya;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qbaa.
Module Qbab.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr Qlt QbYq Q9p QbI5 QYV Qbaa QC9 QHa QbI0 QbWl QrA Qat QfK QZ QT QU Qaw Qcq Qaa QcT QbI Qah Qql QaU QfJ Qbm QsP QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qbl QY Qls QN Qau QG QcI Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgU5 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b c:mapped s ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "acc")c ->evaluate(YGm,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyA s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(YgDw en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yid s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
Theorem YgU6 input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YeN ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ylk h t bs tx msg fence first ev rec addr \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ylk h u bs tx msg fence first ev rec addr/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Clear Lo Cell Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Zero:Yfk h h bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof Clear as(Cls&Unt&Rx&_).
destruct(YgU4 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|split].
- exact(YW3 h h t _ _ _ _ _ H Zero).
- exact(YgQu h t ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 Done))))K). }
assert(W3:Ylk h u3 bs tx msg fence first ev rec addr).
{ split;[exact(YW3 h h u3 _ _ _ _ _ H3 Zero)|].
exact(YgQu h u3 ev rec addr _ Fr Unt Cell(proj1(proj1(proj1(proj2 B3))))K3). }
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(watch_frame h l3 t _ _ _ _ _ _ _ _ F3(watch_stack Yfj h u3 l3 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Lf W3)). }
apply(Ygr h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YP0 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfj 2 _ Cc M3 B3 E Lf). }
pose proof(watch_stack Yfj h u3 u4 ev rec 2 _ _ _ _ _ _ addr Cc M3 Fr Gap Clear E Logic.I W3)as W4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first Yfj 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfer u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "acc")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgLa u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Reg5.
pose proof(YgU5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as High.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfj u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
split;[exact(YqH h u4 u5 _ _ _ _ _(proj1 W4)Reg5)|].
apply(YPp u4 u5 ev rec addr _ Fr Gap Rx(proj2 W4)(proj1(proj1 I5))).
intros x A;apply High;change(w2n Yy)with scratchStart;lia.
Qed.
End Qbab.
Module Qbac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr Qlt Q9p QDT Qat QT QU QbZ QbI2 QbI3 Qan Qah QaE Qgy QtX QQ QbO Qa9 Qac Qai QJ Qeq QgS Qab QY QaL QN QG Qay Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgU7 input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YaB ex ev rec ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Yfk ex ef bs tx msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run.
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
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj1(Y84 input ctxt s0 k en z v1 lower ev rec bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia) (Yey ex en ev rec eq_refl Prefix)RMen Sponge target Kp Kb Kaddr))as CacheZ.
assert(R0:Yfk ex ex bs tx msg fence first)by(intros owns R;exists owns;auto).
pose proof(YqH ex en z _ _ _ _ _(Yvk ex ex en _ _ _ _ _ eq_refl R0)CacheZ)as PostZ.
destruct(YfeI input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yvk ex last1 ef bs tx msg fence first Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Yf5 en2 tx(YD bs))by exact(YjB u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YgPD en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)Gap After Me2 Sk Body2)as Keep.
pose proof(YqH ex en2 z2 _ _ _ _ _(Yvk ex z en2 _ _ _ _ _ eq_refl PostZ)Keep)as Cache2.
apply(Yvk ex last2 last1 bs tx msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Yvk ex u2 last2 bs tx msg fence first Final(Yvk ex z2 u2 bs tx msg fence first eq_refl Cache2)).
Qed.
End Qbac.
Module Qbad.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qlt QbYq QYV Qbab QbIB QbT1 QC9 QbI4 QbYp Qbac Qat QT QU Qoo QiP Qan Qaa QbI Qah QaE QaU QfJ QQ Qa9 QbF Qac Qai QJ QaW Qab Qaj Qbl QY QN QbH4 QG QdY Qay Qak Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgU8 input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeN ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ylk h t bs tx msg fence first ev rec addr \/YAU fb h ev(strlit "warm_after_charge") /\YAU fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAw u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ylk h u bs tx msg fence first ev rec addr/\ evaluate(YAw,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Clear Lo Cell Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgU6 input ctxt s0 k Yun h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ left;exact Done. }
unfold Yun in S,Rx.
destruct(YlA _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgCw x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YAx x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgLd start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(Y41 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygr h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yed y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yit _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgU7 input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After(proj1(proj1(proj1(proj2 Ben))))RM CodeCache Idx Order Kaddr Hi Fit Body)as RegZ.
pose proof(YgQt input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D(reached_trans _ _ _ _ _ _ Sys CodeSite)U P(N.le_trans _ _ _ Time Ct)Sponge N(proj1(proj2 Ben))RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
destruct(YfeQ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfcY input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
assert(WatchZ:Ylk h z bs tx msg fence first ev rec addr).
{ split;[exact(YqH h en z _ _ _ _ _(proj1 WatchEn)RegZ)|].
exact(YPp en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn) (proj1(proj1(proj1(proj2 Bz))))HighZ). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygr h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|]]].
exact(conj(watch_frame h z u _ _ _ _ _ _ _ _ eq_refl WatchZ)(conj Tail(eq_trans F Ft))).
Qed.
End Qbad.
Module Qbae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbYq Q9p QbI5 QYV QC9 Q8K QbWS QqN QbDR QfK QT QmF QbIC QbI QaU QfJ Qbm QkD QQ QbF Qfd Qac Qcp Qaq QJ QbD Qaj QN QkG QdY Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgU9 {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r addr:YeN ev rec addr ->Ylk h x bs tx msg fence first ev rec addr ->panSem.code x=Yi ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\Ylk h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNG x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
split;[exact(YW3 h x z _ _ _ _ _(conj G(conj D(conj B Low))) (proj1 Watch))|].
exact(YPp x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 Watch) (proj1(proj1(Yfeu x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)))High). }
split;[exact N|split;[exact(Yfeu x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YUa x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgUA {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r addr:YeN ev rec addr ->Ylk h x bs tx msg fence first ev rec addr ->mapped x ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->Ya6 z ev rec/\Ylk h z bs tx msg fence first ev rec addr.
Proof.
intros Clear Watch M B Buf Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\Ylk h u bs tx msg fence first ev rec addr).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);split;[exact(Y6U h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yed s t ev E Fp)|split].
- exact(YW3 h s t _ _ _ _ _(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))) (proj1 G)).
- exact(cellP_data s t ev rec addr _ E(proj2 G)). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgU9 u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o addr Clear K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yu9 copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Watch))E Logic.I)as(I&_&K).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YP0 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(watch_stack copy_pc h y z ev rec 3 r _ _ _ _ _ addr CheckPC My Fr Gap Clear R Lf K).
Qed.
End Qbae.
Module Qbaf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr Qlt Q9p Qbad QbT6 QbT7 QC9 Q8K QbWS Qbae QT QU QkL QfX Qd3 Qan QaF QaG QbI Qah Qql QaE QaU QfJ QsP QdI QdN QQ Qa9 QbF Qbd Qe8 QxQ Qac Qai QaA Qaq QJ QaW Qab Qaj QrL QgM QY QN QJV QG Qap QdY Qay Qf0 Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgUB input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yem h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeN ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ylk h y bs tx msg fence first ev rec addr.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Clear Lo Cell Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgU8 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Sys Site Time Order Bh Live Floor U V Before KeyGap After Clear Lo Cell Run Good Ty)as[(Done&Saved)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&Tail&Frame)].
- exact Saved.
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9l h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgDS h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgUA u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r addr Clear Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(watch_frame h last y _ _ _ _ _ _ _ _ Frame Cl).
Qed.
Theorem YgUC input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yem s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeN ev rec addr ->Ye3 ev rec addr ->cellP s ev rec addr(memory s addr) ->Yfk s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=60).
assert(Byte:List.In op YB2)by(unfold op;cbn;auto 8).
set(en:=YaY s(n2w op)).
pose proof(Yix _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuK op))h ->Yl h=Yl s ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->Ylk s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YkF s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhw s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(YjV s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yed s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:Yem h).
{ intros child A;change(Yzc(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YE(Yl s)child);rewrite<-Eq;exact A. }
assert(E:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite E;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YgUB input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Clear Lo Ch Run Good)as(Reg&Cy).
split;[|now rewrite E in Cy].
refine(YqH s h y _ _ _ _ _(Yvk s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ylk s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main sys en z op _ _ ret(YGT op Byte)(YGS op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main sys en z op _ _ exn(YGT op Byte)(YGS op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaD YF Yz s)as(kk&W).
destruct(YgS s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(Yvk s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yvk s u t _ _ _ _ _ End _).
refine(YqH s z u _ _ _ _ _ Reg _).
destruct(Yup entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(YtW z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qbaf.
Module Qbag.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr QW0 Qbaf QZ QT Qfb Qan QaF Qaa QaG QbI Qah QaE QQ QbO Qa9 QbF Qbd Qai QJ QN QG Qay Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Lemma YgUD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Yem s ->Yad s ev ->Y7 s ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YE t ev/\Yj t ev 112=Yj s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main KeyGap After Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Live as(N&J& ((Ev&Cur&Empty&St) &L) &Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(YcS s ev rec Sx)as Rec.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(Yvr s ev Buf Arena(Copy ev Ev))as(H32&_&_&Align&_).
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Site(surjective_pairing(evaluate(main,sys)))Call))as Low.
destruct(YgE1 ReadCopy input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D M Sys Site Time Copy Buf Live Floor U P Fetch Call Low(ex_intro _ _(conj H32 Align)))as(((New&_) &Obs) &_).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,Yo in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold Yj.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(proj2(YgUC input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b(ev+n2w 112)%w D Copy Buf Sys Site U P Time Floor Order N Rec J Ix L Fetch Call Before KeyGap After(conj _(conj _(conj _(conj _ _))))_(conj Sx(conj _ eq_refl)))).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- apply Ne;lia.
- apply Ne;lia.
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- destruct St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&_).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;rewrite Off by lia;lia.
Qed.
End Qbag.
Module Qbah.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import ListNotations.
Import QeR QbYO QPE Qat QfK Qao Qbm QQ Qfd Qcp Qab Qbi QN QKH Qae.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@YHo F bs pl rows n bo arr tx log builder msg fence first).
Lemma YgUE(o s t:state 64 F):Yl t=Yl s ->E o s ->E o t.
Proof.
intros Frame A.
exact(Y4d bs pl rows n bo arr tx log builder msg fence first o s t A(YgPc bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.
Lemma YgUF(o s t:state 64 F):E o s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp&_&_&_&H&Al&Max&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YXc s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H ltac:(unfold Yn;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max) (K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(Y4d bs pl rows n bo arr tx log builder msg fence first o s t A(YgPd bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.
Lemma YgUG(o s t:state 64 F):YlP s t ->E o s ->E o t.
Proof.
intros(G&D&B&W)A;refine(YgUF o s t A D B _ W);intros;now rewrite G.
Qed.
Lemma YgUH stmt(o s t:state 64 F)ev rec fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->Ya6 s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->E o s ->E o t.
Proof.
intros Static M Fr St Run Flow A.
destruct(Yt1 stmt s t ev rec fuel r Static M Fr St Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgUF o s t A D B _ W);intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Steps.
End Qbah.
Module Qbai.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbYO QbI5 QYV QbI6 QtI QL4 Qbah QbI0 QbYR QrA Qat QfK QZ QU Qaw Qet QcT QbI Qah Qql QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qaj Qbl QY QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgUI input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YHo bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YHo bs pl rows n bo arr tx log builder msg fence first h t/\(YdH h ev ->Yie h t ev rec) \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YHo bs pl rows n bo arr tx log builder msg fence first h u/\(YdH h ev ->Yie h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdH h ev ->Yie h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YfeU h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YgUG bs pl rows n bo arr tx log builder msg fence first h h t H Rows)|intro Al;exact(YqE h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YgUG bs pl rows n bo arr tx log builder msg fence first h h u3 H3 Rows)as Rows3.
assert(G3:YdH h ev ->Yie h u3 ev rec)by(intro Al;exact(YqE h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yel(effect_function YtU 2)Yfj=true)by(vm_compute;reflexivity).
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(YgUE bs pl rows n bo arr tx log builder msg fence first h l3 t F3(YgUH bs pl rows n bo arr tx log builder msg fence first Yfj h u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Yny h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YHf h u3 l3 ev rec(G3 Al)(YEn Yfj u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygr h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YP0 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfj 2 _ Cc M3 B3 E Lf). }
pose proof(YgUH bs pl rows n bo arr tx log builder msg fence first Yfj h u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first Yfj 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfer u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "acc")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(YgPr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as KeepRecords.
pose proof(Y4d bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4(conj RM5 KeepRecords))as Rows5.
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfj u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YqE h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YHf h u3 u4 ev rec(G3 Al)(YEn Yfj u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End Qbai.
Module Qbaj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbYO Qbah QiP QQH QbI QzK QQ QbF Qir QJ Qb5T QN Qds QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Example expand_counter_frame:List.Forall YdFA rollback_counter_keys.
Proof. repeat(apply Forall_cons;[unfold YdFA;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YgUJ {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args Ydb ls rt ->evaluate(Ydb,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->YHo bs pl rows n bo arr tx log builder msg fence first o x ->YHo bs pl rows n bo arr tx log builder msg fence first o t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Rows.
refine(YgUF bs pl rows n bo arr tx log builder msg fence first o x t Rows Dom Be _ Low).
intros key I;apply K;cbn in I|-*;tauto.
Qed.
End Qbaj.
Module Qbak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez QaC Qbf QaD QLn QbYN QDT QbZo QbXD QZ QT QU Qbc Qd8 Qbj QQv QtX QQ QcW Qax QYh Qac QbJ Qaj Q9J Q6h QaL Qaiu QN Qay QaT Qak Qa0 Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Lemma YgUK {F}(s t:state 64 F)tx msg:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YfV s t tx msg.
Proof.
intros E D B;split;[unfold Yj;now rewrite(f_equal fst E:memory t=memory s)|exact(Y7T s t tx E D B)].
Qed.
Theorem YgUL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->YfV s t tx msg.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
pose proof Prefix as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgUK s t tx msg Data D B).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSW s en bs tx msg fence first O Prefix Before De Be)as Pre.
assert(Ce:Yf5 en tx buf)by(apply(Yw0 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YhI en entry _ _ _ _ _ _ eq_refl Pre)as Re.
pose proof(YdZY entry z bs pl rows n bo arr tx log builder msg fence first Re Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Yf5 entry tx buf)by(exact(Yw0 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZZ entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Yf5 u tx buf)by(exact(Yw0 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YhI z u bs tx msg fence first O eq_refl Ck)as Tu.
destruct Cu as(h&item&P&Slot&Row&Size&Older).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
pose proof(proj1(Yf3M u mid bs pl rows n bo arr tx log builder msg fence first O(Build_record_table 40 52 56 8) "k" buf item h(YhI z u _ _ _ _ _ _ eq_refl Ck)BsR TxR MsgR Member Slot P Row ltac:(left;left;rewrite Size;lia)Mu Key Write))as Tmid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(Yhg s en t tx msg(YgUK s en tx msg Before De Be)_).
refine(Yhg en entry t tx msg(YgP en entry tx msg eq_refl)_).
refine(Yhg entry z t tx msg _ _).
+exact(YgT1 entry z bs pl rows n bo arr tx log builder msg fence first Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around Re).
+refine(Yhg z u t tx msg(YgP z u tx msg eq_refl)_).
refine(Yhg u mid t tx msg _(YgUK mid t tx msg All D B)).
exact(YgPa u mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8) "k" buf Tu Tmid ltac:(unfold tx_rows;cbn[List.In];tauto) (or_intror eq_refl)Mu Key Write).
Qed.
End Qbak.
Module Qbal.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr QbYO QLn Qbak Qat QT QU QbI3 Qan Qah Qgy QtX QQ QbO Qa9 Qac Qai QJ Qeq QgS Qab QY QaL QN QG Qay Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QbYV QEZ.
Theorem YgUM input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YfV ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Key0 Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target)by exact(YCn ex en _ _ _ Key0 eq_refl eq_refl eq_refl).
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(proj2(YgPh input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target Kp Kb Kaddr RMen))as CacheZ.
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Yf5 en2 tx(YD bs))by exact(YjB u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YgUL en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
refine(Yhg ex en ef tx msg(YgP ex en tx msg eq_refl)_).
refine(Yhg en z ef tx msg CacheZ _).
refine(Yhg z en2 ef tx msg(YgP z en2 tx msg eq_refl)_).
refine(Yhg en2 z2 ef tx msg Cache2 _).
refine(Yhg z2 last2 ef tx msg(YgP z2 last2 tx msg Final)_).
exact(YgP last2 ef tx msg(eq_trans Ft1 Ft2)).
Qed.
Theorem YgUN input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YfV ex ef tx msg.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr High Fit Run.
exact(YgUM input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge RM C Idx Order Addr(or_introl(conj High Fit))Run).
Qed.
End Qbal.
Module Qbam.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYO QLn Qat QT QU Qan QtX QbO Qa9 Qai QJ Qeq Qab QY QaL QN QG Qay Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qbal.
Theorem YgUO input ctxt s0 k sys ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YfV ex ef tx msg.
Proof.
intros D start Sys Visit.
exact(YgUN input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log builder msg fence first target D(QY.reached_trans _ _ _ _ _ _ Sys Visit)).
Qed.
End Qbam.
Module Qban.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbYO QYV Qbai QbIB Qbaj QbT1 Qbam QbI4 QtI QL4 Qbah Qat QT QU Qoo QiP Qan Qet Qaa QbI Qah QzK QaU QQ Qa9 QbF Qac Qai QJ QaW Qab Qaj Qbl QY QN QbH4 QG QdY Qak Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgUP input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YHo bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YHo bs pl rows n bo arr tx log builder msg fence first h t/\(YdH h ev ->Yie h t ev rec) \/YAU fb h ev(strlit "warm_after_charge") /\YAU fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAw u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YHo bs pl rows n bo arr tx log builder msg fence first h u/\(YdH h ev ->Yie h u ev rec) /\ evaluate(YAw,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgUI input ctxt s0 k Yun h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Root Buf Bh U P Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Yun in S,Rx.
destruct(YlA _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgCw x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YAx x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgUJ start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval RowsX)as RowsY.
destruct(Y41 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygr h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yed y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yit _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YgUO input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body)as RecZ.
destruct(YfeQ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
pose proof(Y4d bs pl rows n bo arr tx log builder msg fence first h en z(YgUE bs pl rows n bo arr tx log builder msg fence first h y en Frame RowsY) (conj(proj1(proj2(proj1(proj2(proj2 Bz)))))RecZ))as RowsZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfcY input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdH h ev ->Yie h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydb dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ysz start dx C Inside)as(amount&Arg&Small).
pose proof(Y1E start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yny h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(YqE h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygr h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(YgUE bs pl rows n bo arr tx log builder msg fence first h z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End Qban.
Module Qbao.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbYO QbI5 QYV Q8K Qbah QqN QbDR QfK QT QmF QbIC QbI QaU Qbm QkD QQ QbF Qfd Qac Qcp Qaq QJ QbD Qaj QN QkG QdY Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YgUQ {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:YHo bs pl rows n bo arr tx log builder msg fence first h x ->panSem.code x=Yi ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YHo bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNG x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(YgUG bs pl rows n bo arr tx log builder msg fence first h x z(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(Yfeu x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YUa x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma YgUR {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:YHo bs pl rows n bo arr tx log builder msg fence first h x ->mapped x ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->Ya6 z ev rec/\YHo bs pl rows n bo arr tx log builder msg fence first h z.
Proof.
intros Rows M B Buf Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YHo bs pl rows n bo arr tx log builder msg fence first h u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y6U h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yed s t ev E Fp)(YgUG bs pl rows n bo arr tx log builder msg fence first h s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YgUQ u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yu9 copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I&_&K).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YP0 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YgUH bs pl rows n bo arr tx log builder msg fence first copy_pc h y z ev rec 3 r CheckPC My Fr St R Lf K).
Qed.
End Qbao.
Module Qbap.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbYO Qbam QbI4 QT QU Qan Qaa Qa9 QbF Qai Qcp QJ QaW QN QG Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgUS input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Y7 en ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->let Rows:=YHo bs pl rows n bo arr tx log builder msg fence first o in Rows en ->Ya6 z ev rec/\Rows z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Rows Pre.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaM _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YfeR input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&Post&_) &_).
split;[exact Stack|].
refine(Y4d bs pl rows n bo arr tx log builder msg fence first o en z Pre(conj Post _)).
pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YgUO input ctxt s0 k sys en z v lower bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge R Cache Idx Order Key Hi Fit Run).
Qed.
End Qbap.
Module Qbaq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QeR Qjr QbYO QXJ QbI5 Qbah QbI0 QbYR Qat QfK QT QU QkL Qoo Qaw Qan Qaa QcT Qah Qql Qgy QaU Qbm QsP QdN QQ QbO Qa9 QbF Qfd Qac Qai Qcp QJ Qeq QY QN QkG QG Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgUT input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(if ext then strlit "code" else strlit "a")(YR7 ext)(Yxw ext)[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true -> (Yel(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->let Rows:=YHo bs pl rows n bo arr tx log builder msg fence first h in(ext=true ->forall en z v aa ak,reached main sys(YB8 ext)en ->Y7 en ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YB8 ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya6 z ev rec/\Rows z) ->Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yfe4 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(YgUG bs pl rows n bo arr tx log builder msg fence first h h t Done Init)|apply(YgUE bs pl rows n bo arr tx log builder msg fence first h l1 t F1)].
pose proof(YgUG bs pl rows n bo arr tx log builder msg fence first h h u1 Keep1 Init)as Rows1.
destruct(Yfe7 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(YgUE bs pl rows n bo arr tx log builder msg fence first h l2 l1 F2).
pose proof(YgUG bs pl rows n bo arr tx log builder msg fence first h u1 u2 Keep2 Rows1)as Rows2.
destruct(Yfe5 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(YgUG bs pl rows n bo arr tx log builder msg fence first h u2 l2 Done Rows2)|apply(YgUE bs pl rows n bo arr tx log builder msg fence first h l3 l2 F3)].
pose proof(YgUG bs pl rows n bo arr tx log builder msg fence first h u2 u3 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YgUH bs pl rows n bo arr tx log builder msg fence first chg h u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3). }
pose proof(YgUH bs pl rows n bo arr tx log builder msg fence first chg h u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxW u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "c")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(Y4d bs pl rows n bo arr tx log builder msg fence first h u4 u5 Rows4(conj(proj1(proj2(proj1(proj2(proj2 B5))))) (YgPr u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5(proj1(proj2(proj1(proj2(proj2 B5))))))))as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxw ext)=Some([(strlit "addr",One)],(YB8 ext,YR7 ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(Yxw ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yin(Yxw ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(YgUE bs pl rows n bo arr tx log builder msg fence first h last l3 Ft).
pose proof(YjV u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YB8 ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YgUE bs pl rows n bo arr tx log builder msg fence first h u5 en eq_refl Rows5).
assert(HZ:Ya6 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yec en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygl en bs tx _(YdY u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(Y4d bs pl rows n bo arr tx log builder msg fence first h en z RowsE(YgPh input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge _ Kp Kb Kaddr(proj1 RowsE))). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(YgUH bs pl rows n bo arr tx log builder msg fence first T h u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr(YiC z u6 ev rec eq_refl(proj1 HZ))Tail Lf(YgUE bs pl rows n bo arr tx log builder msg fence first h z u6 eq_refl(proj2 HZ))).
Qed.
End Qbaq.
Module Qbar.
Import Qbap QWe.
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
Import Qjr QbYO Qbaq QbI5 Qbah QbT0 QT QU QfX Qan QaF Qao Qah QaU QsP QdI QQ Qa9 QbF Qbd Qe8 Qac Qai QaA Qcp QJ QaW Qab Qaj QrL QgM QY QN QJV QG Qap.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YgUU {F} main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:List.In op YB2 ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->let Q:=YHo bs pl rows n bo arr tx log builder msg fence first a in(forall h y r,reached main start(Yh(YuK op))h ->Yl h=Yl a ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->Q y/\Ya6 y ev rec) ->evaluate(Yz,a)=(None,out) ->Q out.
Proof.
intros Byte Site Fetch M Fe Gap Low Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x/\Ya6 x ev rec ->Q y/\Ya6 y ev rec).
{ intros x y SF(I&St);split;[exact(YgUE bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(YiC x y ev rec(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z/\Ya6 z ev rec).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en z op _ _ ret(YGT op Byte)(YGS op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en z op _ _ exn(YGT op Byte)(YGS op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj1(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz&Sz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(YgUE bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(YgUF bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+intros key I;apply Keys;apply in_or_app;now left.
+intros addr Hi;apply Words;lia.
Qed.
Theorem YgUV input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YHo bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YB2)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YgUU main sys s t ev rec op bs pl rows n bo arr tx log builder msg fence first Byte At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YgPc bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(YfeT input ctxt s0 k _ YCb Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YfeT input ctxt s0 k _ hash_tail Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YfeT input ctxt s0 k _ size_tail YBa true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
}
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[|exact(proj1 Ly)].
refine(Y4d bs pl rows n bo arr tx log builder msg fence first s h y(YgPc bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)_).
destruct Kind as[->|[->| ->]].
- exact(YgUT input ctxt s0 k _ YCb Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)Bh).
- exact(YgUT input ctxt s0 k _ hash_tail Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty ltac:(discriminate)Bh).
- refine(YgUT input ctxt s0 k _ size_tail YBa true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgUS input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' D Sys Visit U V Time Floor Order Arena Ben Addr Body Rows).
Qed.
End Qbar.
Module Qbas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr QbYO Qban QbT6 QbT7 Q8K Qbao Qbar Qbah QT QkL Qan QaF QaG QbI Qah Qql QaU QsP QdI QdN QQ Qa9 QbF Qbd Qe8 Qac Qai Qcp Qaq QJ QaW Qab Qaj QY QN QG QdY.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgUW input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yem h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YHo bs pl rows n bo arr tx log builder msg fence first h h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya6 y ev rec/\YHo bs pl rows n bo arr tx log builder msg fence first h y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgUP input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site Time Order Bh Live Floor U V Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9l h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgDS h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgUR u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiC last y ev rec(f_equal(@Yx _)Frame)St)(YgUE bs pl rows n bo arr tx log builder msg fence first h last y Frame Cl)).
Qed.
Theorem YgUX input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yem s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YHo bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
refine(YgUU main sys s t ev rec 60 bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 8)At Fetch Ms Fr Gap Lo _ Call).
intros h y r Site Eq Run Good.
pose proof(YkF s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhw s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YgPc bs pl rows n bo arr tx log builder msg fence first h h(proj1(proj2 LF))eq_refl)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(YjV s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yed s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:Yem h).
{ intros child A;change(Yzc(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YE(Yl s)child);rewrite<-Eq;exact A. }
destruct(YgUW input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Ch0 Run Good)as(Stack&Ry);exact(conj(Y4d bs pl rows n bo arr tx log builder msg fence first s h y(YgPc bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)Ry)Stack).
Qed.
End Qbas.
Module Qbat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QOr QUt QZ Qd3 QlQ Qd5 QaF Qaa QaG QU6 QwR QfJ QQ QbF Qbd QCk Qb9 QJ QN QG QkI QvS.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YgUY(op:word 8):YeqW op ->YqV(w2n op)=true \/w2n op=53 \/exists c,w2n op=YGu c.
Proof.
intros[Static|[Push|[Swap|[Data|[Jump|(e&Ex)]]]]];[ | | |now right;left|now right;right|].
all:left;unfold YqV,YdBb,YdAr.
- do 3(apply orb_true_iff;right);exact Static.
- apply orb_true_iff;right;apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- apply orb_true_iff;right;apply orb_true_iff;left;apply andb_true_iff;split;apply N.leb_le;lia.
- rewrite Ex;destruct e;reflexivity.
Qed.
Lemma YgUZ input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (w2n op=53 \/exists c,w2n op=YGu c) ->eval a Yar=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->YE out ev/\Yj out ev 112=Yj a ev 112/\ (forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
Proof.
intros D start Site Test Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(proj1 Live)as Sx.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
set(x:=(ev+n2w 112)%w).
assert(X:w2n x=w2n ev+112)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite X,Off in E by lia;lia).
assert(Cls:YmL ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP a ev rec x(memory a x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
assert(Post:YdL a out ev rec/\memory out x=memory a x).
{ destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(conj(YfKN input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call) (YfKs input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfKr input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls ltac:(lia))Site Fetch M Fe Gap Hd Cell Call)).
- rewrite Jump in Fetch.
exact(conj(YfJO c a out ev rec Fetch M Fe Gap Sx Call) (YfKU c a out ev rec x Fetch M Fe Gap Cls(Ne 0 ltac:(lia)ltac:(lia))Hd Cell Call)). }
destruct Post as((Wo&Obs) &Ptr).
split;[exact(proj1(proj1 Wo))|split;[exact Ptr|]].
intros addr High;apply Obs;split;[right;exact High|intro E;subst addr;lia].
Qed.
End Qbat.
Module Qbau.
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
Import QcC Qb4n Qfk QbWZ QbRu QZ Qnn QfI QaG QaE Qxw Qwk QeK QN Qar Qae Qbs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YgUa {F}(s t:state 64 F)ev rec:YcC s ev rec -> (forall a,Yep s ev a ->memory t a=memory s a) ->forall b len,YcK t ev b len ->YcK s ev b len.
Proof.
intros Pk Keep b len[Del|(l&cap&Slot&Data&Size&Rest)].
- left;exact(YfGQ s t ev rec b len Pk Keep Del).
- destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
right;exists l,cap.
unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data(conj Size Rest))).
Qed.
Lemma YgUb {F}(s t:state 64 F)ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo:YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YE s ev ->YE t ev ->(forall b len,YcK t ev b len ->YcK s ev b len) -> (forall l data cap,Yj t ev 88=panSem.Word l ->Yj t l 0=panSem.Word data ->Yj t l 16=panSem.Word(n2w cap) ->Yj s ev 88=panSem.Word l/\Yj s l 0=panSem.Word data/\Yj s l 16=panSem.Word(n2w cap)) ->table_heap_frame s t hp stop -> (forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> ((exists ws item,Yaz s ws item) \/hp=stop) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((Res&Pack) &Clear&Capacity)E Et Back Log Frame Keys W Earlier Before After.
assert(Id:forall e,YE t e ->e=ev).
{ intros e A;unfold YE in A,Et;rewrite Et in A;now injection A. }
pose proof Frame as[Ptr Top Al Span Bs Ts Dom Byte Words].
split;[split|split].
4:{ intros e Ae l data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct(Log l data 1 Slot Data Tiny)as(S0&D0&Tiny0);exact(Capacity ev E l data S0 D0 Tiny0). }
- intros e A l data cap Slot Data Size Small Heap;rewrite(Id e A)in Slot.
destruct(Log l data cap Slot Data Size)as(Slot0&Data0&Size0).
destruct(Res ev E l data cap Slot0 Data0 Size0 Small Heap)as(H&owns&Rt&O).
split;[exact H|exists owns;split;[|exact O]].
exact(YF7 s t bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Byte Words).
- intros e A;rewrite(Id e A).
refine(Yg8c bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp stop(Pack ev E)Frame _ _ _ Before After _);try(apply Keys;cbn;tauto).
intros b len U;left;exact(Back b len U).
- intros e A(w&q&b&len&c&k&Cache&Alloc&Seg&Rest);rewrite(Id e A)in Alloc.
destruct Earlier as[(ws&item&C)|EqHp].
2:{ subst stop;apply(Clear ev E);exists w,q,b,len,c,k;split;[|exact(conj(Back b len Alloc)(conj Seg Rest))].
destruct Cache as(h&H&Aligned&Cap&Low&Ready).
unfold Yn in Top,H;rewrite Top in H;injection H as<-.
exists hp;refine(conj Ptr(conj Aligned(conj Cap(conj Low _)))).
refine(YiR t s hp hp w q Ready(N.le_refl _) (eq_sym W) (eq_sym Dom) (eq_sym Byte)_).
intros base bytes a Region Fit;symmetry;apply Words.
pose proof(YlB t hp w q Low Ready base bytes Region);unfold YA in Fit;lia. }
assert(Ct:Yaz t ws item).
{ destruct C as(h&H&_&_&Low&Ready).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;refine(conj Top(conj Al(conj(proj2 Span)(conj Low _)))).
refine(YiR s t hp stop ws item Ready(proj1 Span)W Dom Byte _).
intros base bytes a Region Fit;apply Words.
pose proof(YlB s hp ws item Low Ready base bytes Region);unfold YA in Fit;lia. }
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj C(conj(Back b len Alloc)(conj Seg Rest))).
Qed.
Lemma YgUc {F}(s t:state 64 F)ev rec hp stop bs pl rows n bo arr tx log buf address msg fence first lo:YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YE s ev ->YE t ev ->YcC s ev rec -> (forall a,Yep s ev a ->memory t a=memory s a) ->table_heap_frame s t hp stop -> (forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (exists ws item,Yaz s ws item) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Head E Et Pk Keep Frame Keys W Earlier Before After.
refine(YgUb s t ev hp stop bs pl rows n bo arr tx log buf address msg fence first lo Head E Et(YgUa s t ev rec Pk Keep)_ Frame Keys W(or_introl Earlier)Before After).
intros l data cap Slot Data Size.
destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
Qed.
End Qbau.
Module Qbav.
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
Import QTM QeR QX2 QfK QZ QT QU Qd3 Qhj QbZ Qwf Qaa QbL QfI Qmd Qbm QQ QbF Qfd QdO Qwk QAk QbAh QaS QrL QlS Qar Qds QKH QkI QLw Qf0 Qae Qad.
Open Scope N_scope.
  Definition logFields {F}(Q:state 64 F)(x:state 64 F)(ev:word 64):=Yj x ev 112=Yj Q ev 112/\ (forall a,w2n ev+280<=w2n a ->memory x a=memory Q a) /\ forall l data cap,Yj x ev 88=panSem.Word l ->Yj x l 0=panSem.Word data ->Yj x l 16=panSem.Word(n2w cap) ->Yj Q ev 88=panSem.Word l/\Yj Q l 0=panSem.Word data/\ Yj Q l 16=panSem.Word(n2w cap).
Lemma logFields_refl {F}(s:state 64 F)ev:logFields s s ev.
Proof. split;[reflexivity|split;[intros;reflexivity|intros;auto]]. Qed.
Theorem packet_state_preciseLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail hp:nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->memaddrs t=memaddrs s ->(forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,Yep s ev a ->memory t a=memory s a) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len,List.In(p,r)tail ->YeP s p b len ->forall a,YA b len a ->memory t a=memory s a) ->Yj t ev 112=Yj s ev 112 ->logFields Q s ev ->YuS t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp Dom Mono Own High Seg Ptr(Slot0&Upper&Sq);split;[exact(YUg s t root stack ev rec tail hp N Ps Hp Dom Mono Own High Seg)|].
split;[exact(eq_trans Ptr Slot0)|split;[intros a A;exact(eq_trans(High a A)(Upper a A))|]].
intros l data cap Slot Data Size;apply Sq;unfold Yj in Slot,Data,Size.
all:pose proof(proj1 Ps)as(tab&keys&nodes&ord&max&size&stride&Name&_);rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
- exact Slot.
- rewrite Own in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]);exact Data.
- rewrite Own in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]);exact Size.
Qed.
Theorem swap_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail i j sp hp rv:nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->mapped s ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaB s ev rec -> (forall base cap,Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap -> (forall l,Yj s ev 88=panSem.Word l ->w2n l+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104) ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->YuS t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp M I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Place Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct(Ye08 s t ev i j sp b c rv M Fe Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
pose proof Ps as(Act&Tl&_).
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low A;unfold YaK in*;rewrite G;exact A.
- intros a A;apply Keep;unfold Ymu.
destruct(YTt s ev rec b(w2n c)hp(Yfg s ev rec Act)Fe Hp Floor Fit(Place b c B C)a A)as[X|X];lia.
- intros a A;apply Keep;unfold Ymu;lia.
- intros p r b0 len In Rs a Cw;apply Keep;unfold Ymu.
destruct(YH7 s p r b0 len a(Yfg s p r(Tl p r In))Rs Cw)as(h2&H2&Lo2&Hi2).
change(w2n Yy)with scratchStart in Hi2;left;lia.
- unfold Yj;apply Keep;unfold Ymu.
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem stack_phrase_packetLog {F}(Q:state 64 F)stmt(s t:state 64 F)root stack ev rec tail l hp fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->Y3e s ev rec ->Yj s ev 88=panSem.Word l ->YDI s ev rec l ->evaluate(stmt,s)=(r,t) ->YaZ r ->logFields Q s ev ->YuS t ev rec tail/\logFields Q t ev.
Proof.
intros Check M N Ps Hp Live L88 Place Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
pose proof Live as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(Yt1 stmt s t ev rec fuel r Check M Fe(proj1 Live)Run Flow)as(_&Keys&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YuM s ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YmL ev rec a ->YuM s ev a ->memory t a=memory s a)by(intros a K A;exact(Yf8X stmt s t ev rec fuel r a Check M Fe Gap Live A K Run Flow)).
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YmL ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(cbv[YSe Yd8U Yi7 YmO];cbn;auto 8));exact(conj H Bd).
- intros a A.
pose proof(YTt s ev rec base(w2n cap)hp(Yfg s ev rec Act)Fe Hp Low Fit ltac:(destruct(Place base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(Yf8Y s ev rec hp a(Yfg s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
- intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia].
- intros p q b len In Rs a Cw.
destruct(YH7 s p q b len a(Yfg s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb.
apply KeepC;[apply Kc;left;lia|apply Ba;left;lia].
- unfold Yj;apply KeepC;[split|apply Ba;right;rewrite Off by lia;lia].
+right;rewrite Off by lia;lia.
+intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
Qed.
Theorem exception_keeps_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail hp err rv:nested_frames root stack((ev,rec)::tail) ->YuS s ev rec tail ->Yn s hp ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->logFields Q s ev ->YuS t ev rec tail/\logFields Q t ev.
Proof.
intros N Ps Hp M Em Ev Cur Rlow Err Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Ps as(Act&Tl&_).
destruct(YoS s t ev rec err rv[strlit "heap_ptr"]ltac:(vm_compute;reflexivity)M Em Ev Cur Fe Gap Err Run)as(Keys&Keep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/w2n ev+280<=w2n x) ->Ye3 ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in X by lia;lia|intro E;subst x;rewrite R32 in X;lia]. }
apply(packet_state_preciseLog Q s t root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- intros low(h&H&Bd);exists h;rewrite(Keys _(or_introl eq_refl));exact(conj H Bd).
- intros a A;exact(Keep a(Yf8V s ev rec hp a(Yfg s ev rec Act)Fe Hp Rlow A)).
- intros a A;apply Keep,Gen;right;exact A.
- intros p q b len In Rs a Cw;apply Keep,Gen;left.
destruct(YH7 s p q b len a(Yfg s p q(Tl p q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yy)with scratchStart in Hb;lia.
- unfold Yj;apply Keep;split.
+intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
+intro E;apply(f_equal(@w2n 64))in E;rewrite R32,Off in E by lia;lia.
Qed.
End Qbav.
Module Qbaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QTM QeR Qbav QfK QZ QT Qag QU Q2L Q2y QfX QlQ Qfb QbZ QRx QEy QbAk Qd5 QaF Qaa Qao QfI QMP QMI Qn3 QKE Q2m QMj Q0A QaU QaY Qbm QQ QbF Qbb Qbd Qfd QdO QAk QgR QaA QOz Qaj QaS QlN QlS QN Qar Qap QbAj QU4 QLw Qad.
Open Scope N_scope.
Definition xinvLog {F}(Q:state 64 F)(ev rec:word 64)tail l(x:state 64 F):=xinv ev rec tail l x/\logFields Q x ev.
Lemma logFields_mem {F}(Q:state 64 F)(x y:state 64 F)ev:memory y=memory x ->logFields Q x ev ->logFields Q y ev.
Proof.
unfold logFields,Yj;intros Mem;now rewrite Mem.
Qed.
Lemma xinvLog_data {F}(Q:state 64 F)(x y:state 64 F)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->Yx y=Yx x ->memaddrs y=memaddrs x ->xinvLog Q ev rec tail l x ->xinvLog Q ev rec tail l y.
Proof. intros N D A(X&S);exact(conj(Ygw x y root stack ev rec tail l N D A X)(logFields_mem Q x y ev(f_equal fst D)S)). Qed.
  Lemma logFields_scratch {F}(Q:state 64 F)(s t:state 64 F)ev rec:YcC s ev rec ->YH ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->logFields Q s ev ->logFields Q t ev.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&T&_&_& (l&data&count&max&Name&_&Low&Top&_) &_)Fr Keep(Ptr&Upper&Sq).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split.
- unfold Yj;rewrite Keep by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);exact Ptr.
- split;[intros a A;rewrite Keep by lia;exact(Upper a A)|].
intros header d c Slot Data Size;unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yj in Name;rewrite Name in Slot;injection Slot as<-.
rewrite Keep in Data,Size by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(Sq l d c Name Data Size).
Qed.
Lemma xinv_phraseLog {F}(Q:state 64 F)stmt(x y:state 64 F)root stack ev rec tail l fuel rr:nested_frames root stack((ev,rec)::tail) ->Yel(effect_function YcP fuel)stmt=true ->mapped x ->xinvLog Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaZ rr ->xinvLog Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx&Sq)E Good;split;[exact(Yf8u stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YSX x ev rec tail Px)as(hp&Hp).
exact(proj2(stack_phrase_packetLog Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.
Lemma xinv_caughtLog {F}(Q:state 64 F)(z t:state 64 F)root stack ev rec tail l exn:mapped z ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l z ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwF,z)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Mz N(Lz&Sq)Er Handler;split;[exact(Yf91 z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(Yh5 z t exn(proj1 Mz)Er Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
pose proof Lz as(Sz&Pz&_&_).
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcS z ev rec Sz)as Rlow.
destruct(YSX z ev rec tail Pz)as(hpz&Hpz).
destruct(exception_keeps_packetLog Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_&Su).
exact(logFields_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.
Theorem xinv_immediate_suffixLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinvLog Q ev rec tail l s ->evaluate(YRs,s)=(r,t) ->Yah r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live&Sq)Run Good.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(Ls&Ps&Pl&L88).
pose proof(YcS s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5m,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAa s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAc s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdS x u(w2n hp)(w2n nbytes) /\evaluate(YSF,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAb x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAd x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yy)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:YaB u ev rec).
{ apply(Ydz0 s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act&Tl&_).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->YeP s p b len ->forall a,YA b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YCZ s p q)by(destruct In as[E|In];[injection E as<- <-;exact(Yfg s ev rec Act)|exact(Yfg s p q(Tl p q In))]).
destruct(YH7 s p q b len a Pp Rs Cw)as(h&H&Lo2&_).
rewrite Hp in H;injection H as<-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(Yf8L s u root stack ev rec tail hp N Ps Hp(YA3 s u M Mu)).
+intros low L;unfold YaK in*;rewrite Gl;exact L.
+intros a A;apply KeepU;right;lia.
+exact Seg.
- intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yj;rewrite Fk by lia;exact L88. }
assert(Flow:YaZ r)by(destruct r;exact Good||exact Logic.I).
assert(Squ:logFields Q u ev)by exact(logFields_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseLog Q YSF u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvLog_data Q z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply YA3;[exact(YI _ _ _ _ Tail Mu)|exact(YI _ _ _ _ Run M)].
Qed.
Lemma xinv_immediate_bodyLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp nbytes r:mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->xinvLog Q ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->xinvLog Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YbVD s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRs,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(xinv_phraseLog Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(xinv_phraseLog Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yh8 s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixLog Q u t root stack ev rec tail l hp nbytes r(YI _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem xinv_immediate_dispatchLog {F}(Q:state 64 F)b(s t:state 64 F)root stack ev rec tail l hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YbtM b Range)as L.
unfold routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtP b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybti b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(xinv_immediate_bodyLog Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvLog_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply YA3;[exact(YI _ _ _ _ Body M)|exact(YI _ _ _ _ Run M)].
Qed.
Theorem xinv_push_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp b:95<=b<=127 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchLog Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Theorem xinv_static_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l op fuel:Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvLog Q ev rec tail l z).
{ intros z r Run Flow;unfold Yxl in Check;destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(xinv_phraseLog Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Theorem swap_dispatch_packetLog {F}(Q:state 64 F)b(s t:state 64 F)root stack ev rec tail l r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->xinvLog Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvLog Q ev rec tail l x).
change(P t).
refine(Yf8e ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvLog_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx&_) &_);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx&Px&Plx&Lx) &Sq)E.
destruct(YSX x ev rec tail Px)as(hp&Hp).
destruct(Ye0C x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye08 x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ymu;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 -> (forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py&Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+unfold Yj in*;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.
Theorem swap_byte_packetLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l b:144<=b<=159 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=YaY s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvLog Q ev rec tail l z)by(intros z r Run Good;exact(swap_dispatch_packetLog Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
Lemma xinv_positionsLog {F}(Q:state 64 F)(x y:state 64 F)root stack ev rec tail l i j sp rv:nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvLog Q ev rec tail l x ->evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvLog Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0&Sq)E;split;[exact(Yf8v x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx&Px&Plx&Lx).
destruct(YSX x ev rec tail Px)as(hp&Hp).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 -> (forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetLog Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.
Lemma xinv_positionedLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvLog Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->xinvLog Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(xinvLog_data Q u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsLog Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem extended_swap_packetLog {F}(Q:state 64 F)exchange(s t:state 64 F)root stack ev rec tail l:eval s Yar=Some(ValWord(n2w(YMk exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(en:=YaY s(n2w(YMk exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->xinvLog Q ev rec tail l z).
{ intros z r Run Good;destruct(Ye1R exchange)as(Route&Look).
apply(Yf8t en z _ _ _(xinvLog Q ev rec tail l)r Route Look eq_refl M(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:xinvLog Q ev rec tail l entry)by exact Live.
destruct exchange; [refine(Yf8s ev rec(xinvLog Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|refine(Yf8r ev rec(xinvLog Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinvLog Q ev rec tail l x)=>proj1(proj1(proj1 w))) |exact(fun x y D A=>xinvLog_data Q x y root stack ev rec tail l N D A) |exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedLog Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl) |exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseLog Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw) |idtac].
}
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w(YMk exchange))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtLog Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.
  Theorem xinv_extended_bank_byteLog {F}(Q:state 64 F)(s t:state 64 F)root stack ev rec tail l hp b:YqV b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->xinvLog Q ev rec tail l s ->evaluate(Yz,s)=(None,t) ->xinvLog Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(extended_swap_packetLog Q false s t root stack ev rec tail l Fetch M N Live Call).
+exact(extended_swap_packetLog Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetLog Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
exact(xinv_push_byteLog Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
*exact(xinv_static_byteLog Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End Qbaw.
Module Qbax.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qnf Qfb QaF FrameIterationWork Qa5 QbU Qbr QaR QQ QbF Qbd QaA Qb9 QN Qap Qae.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import Qcn Qam QbXD QaL Qbi QaT Qau Qaa Qab.
Lemma YgUd {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yam x bs pl rows n bo arr tx log builder msg fence first ->Yn x hp ->YgMK x y tx ->exists a,w2n a+8<=w2n hp/\memory y a<>memory x a.
Proof.
intros(top&_&_&_&H&_&_&_&Tx&Fence&Msg&End&_)Ptr(spec&old&r&stop&broken&Kind&Hp&Slot& ((Low&Width&Stride&Rep) &_) &_&_&_&_&_&Damage).
unfold Yn in Ptr,H,Hp;rewrite Ptr in H,Hp;injection H as<-;injection Hp as<-.
destruct Damage as[Cell|(base&len&a&Seg& (Lo&Hi) &Diff)].
- exists(tx+n2w(record_offset spec))%w;split;[|exact Cell].
assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- exists a;split;[|exact Diff].
destruct(YcF x hp _ _ _ _ Rep Low Stride base len Seg)as(_&_&Bound);lia.
Qed.
Definition YgUe {F}(x y:state 64 F):Prop:=exists j,source_work YF YR x=Some j/\ (YbE x y j \/exists pc(op:word 8),eval x(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX x)pc)Yar=Some(ValWord(w2w op)) /\ ~Ye5(Ybg(YaX x)pc)op).
Lemma YgUf {F}(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf address lo:mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YR,s)=(None,t) ->YgMK s t tx ->YgUe s t.
Proof.
intros M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) &_)R Run Bad.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaD YF YR s)as(j&W).
exists j;split;[exact W|].
destruct(YlL s t j(proj1 M)Run W)as[Finish|(pc&u&op&k&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
right;exists pc,op;refine(conj Pc(conj Fetch _));intro Priced.
pose proof R as(hp&_&_&_&H&_&Max&_).
destruct(YgUd s t _ _ _ _ _ _ _ _ _ _ _ _ hp R H Bad)as(a&Limit&Diff).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec(proj1 Xs))as Low.
destruct(YGE(Ybg(YaX s)pc)u ev rec hp op Priced Fetch M Fr Low Gap(proj1(proj1 Xs))H Max Call)as(_&_&Keep).
apply Diff;rewrite(f_equal memory End:memory t=memory u);exact(Keep a Limit).
Qed.
End Qbax.
Module Qbay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QOG QZ QlQ QbZ QaF Qaa Qao QaG QQ Qbd Qb9 QN Q8S QgD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma YgUg {F}(en out:state 64 F)ev rec(op:word 8): (Ysw en op \/Ysj en op) ->eval en Yar=Some(ValWord(w2w op)) ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->YaB en ev rec ->evaluate(Yz,en)=(None,out) ->YE out ev/\Yj out ev 112=Yj en ev 112/\ (forall a,w2n ev+280<=w2n a ->memory out a=memory en a).
Proof.
intros Short Fetch M Fe Gap Sx Call.
destruct(Yfdy en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(_&Cells).
assert(Bank:YdL en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfdw en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YE in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg1p en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
destruct Fe as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[exact(proj1(proj1 Wo))|split].
- unfold Yj;apply Cells;split.
+intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia.
+rewrite Off by lia;lia.
+intros k In E;apply(f_equal w2n)in E;cbn in In;rewrite !Off in E by lia;lia.
+intro E;apply(f_equal w2n)in E;rewrite Off,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros a High;apply Obs;split;[right;exact High|].
intro E;subst a;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbay.
Module Qbaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QTM QbFa QLH Qg6 QUt Qd3 Qfb Qd5 QaF Qaa QfI QlY QQ QbF Qbd Qwk QAk QgR QJ QeK QlS QN Qar QG QkI Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Lemma YgUh(op:word 8):Yk0 op ->YfYt(w2w op)=true/\Y1X(w2w op)=true.
Proof.
unfold w2w;intros[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];vm_compute;split;reflexivity.
Qed.
Theorem YgUi input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfYt op=true ->Y1X op=true ->eval a Yar=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->forall x,Yep a ev x ->memory out x=memory a x.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
destruct(Y7G input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yy)with scratchStart in Hi.
pose proof Ps as(Act&Tl&_).
destruct(YfYz input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuM a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
  assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeP a p b len ->forall x,YA b len x ->w2n ws+640<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YCZ a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfg a ev rec Act)|exact(Yfg a p r(Tl p r I))]).
destruct(YH7 a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YA in Cw;split;lia. }
intros x A.
destruct(Yzx a ev rec hp x(Yfg a ev rec Act)Fe Hp A)as[X|X].
+destruct(YKS a ev rec hp x(Yfg a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YTt a ev rec base(w2n cap)hp(Yfg a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]]; [rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YmL ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfYv input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
End Qbaz.
Module Qbb0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QbFa Qbaz QbXD Qg6 QbY5 QZ QQm Qd3 Qfb Qd5 QaF Qaa QaG QlY QbF Qbd QJ Qbi QaL QN QG QkI QaT Qae QdS Qa0 Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgUj(s t:S) (ev bs:word 64):Prop:=YE t ev/\ (forall hp,Yn s hp ->w2n hp<=w2n Yy ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\ (forall a,a=(ev+n2w 112)%w \/w2n ev+280<=w2n a ->memory t a=memory s a).
Lemma YgUk input ctxt s0 k(s t:S)root stack ev rec tail l(op:word 8)bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Yk0 op ->eval s Yar=Some(ValWord(w2w op)) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=scratchStart ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->YgUj s t ev bs.
Proof.
intros D start Site Read Fetch Bs Low N Live Call.
destruct(YgUh op Read)as(Check&_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(proj1 Live)as Sx.
pose proof(YcS s ev rec Sx)as Rec.
destruct(Y7G input ctxt s0 k s D Site)as(bsg&ws&Bsg&W&Fit).
rewrite Bs in Bsg;injection Bsg as<-.
destruct(YfYz input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fe Rec Gap(proj1 Sx)W Call)as((New&_) &_&Keep).
split;[exact New|split;[intros hp _ Max a Lo Hi;change(w2n Yy)with scratchStart in Max;apply Keep;lia|]].
intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YmL ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(YfYv input ctxt s0 k s t ev rec x ws _ D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj _ eq_refl))Call).
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia.
Qed.
Lemma YgUl(s t:S)ev bs tx:w2n bs<=w2n tx ->YgUj s t ev bs ->YgUj s t ev tx.
Proof.
intros Le(Act&Low&High);split;[exact Act|split;[|exact High]].
intros h H Max a L U;exact(Low h H Max a(N.le_trans _ _ _ Le L)U).
Qed.
Lemma YgUm(s t:S)ev bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb6 s tx ->YE s ev ->YgUj s t ev tx -> (Ywl s msg bs ->Ywl t msg bs) /\~YgMK s t tx.
Proof.
intros(top&_&_&_&H&_&Max&BT&Tx&Fence&Msg&End&_)Order Ev(New&Low&High).
specialize(Low top H Max).
split.
- intros Located child Act.
unfold YE in Act,New;rewrite New in Act;injection Act as<-.
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr;unfold Yj;rewrite High by now left.
refine(conj Slot(conj _(conj Key Place))).
destruct Place as[->|Above];[rewrite Low by(rewrite Yo by(pose proof(w2n_lt top);lia);lia)|rewrite High by now right];exact Field.
- intros(spec&hp&r&stop&broken&Kind&Hp&Slot& (Ready&_) &_&_&_&_&_&Damage).
unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
destruct Damage as[Cell|(base&len&a&Seg& (Lo&Hi) &Diff)].
+assert(Fit:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold Yj;apply Low;rewrite Yo by(pose proof(w2n_lt top);lia);lia.
+assert(Mem:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
pose proof(Order spec _ Mem Slot)as Floor.
pose proof(Yue s top r base len Ready Seg)as Bound.
destruct Ready as(Base&_&Stride&Rep).
destruct(YcF s top _ _ _ _ Rep Base Stride base len Seg)as(_&_&Upper).
apply Diff;apply Low;lia.
Qed.
End Qbb0.
Module Qbb1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ6 Qbb0 QbSL QbRt Q9v Qd3 Qd5 QaF Qaa Qah QfJ QQ QbF Qbd QJ QeK QN QG QkI QbEE Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgUn input ctxt s0 k(s t:S)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->(op=64 \/op=92) ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yg8Z s bs tx msg fence first ->evaluate(Yz,s)=(None,t) ->YgUj s t ev tx.
Proof.
intros D start Site Test Fetch M N Live Chain Prefix Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 Live)as Sx.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(lookup_effects input ctxt s0 k s t ev rec op bs tx msg fence first D Site Test Fetch M Fe Gap Sx Prefix Call)as((Ok1&Ok2) &_&_&Low).
split.
- destruct Test as[->| ->].
+pose proof(YfLK input ctxt s0 k s t root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked ltac:(vm_compute;reflexivity)Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
+pose proof(YfSG input ctxt s0 k s t root stack ev rec tail l bs tx msg fence first D Site Fetch M N Live Chain Call)as Y.
exact(proj1(proj1(proj1 Y))).
- split;[intros hp Ptr _ a L U;apply(Low hp Ptr);[lia|exact U|right;lia]|].
pose proof Prefix as(P& (h&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&_) &_).
change(w2n Yy)with scratchStart in Hi.
intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YmL ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia. }
destruct Test as[->| ->].
+exact(YfLF start s t ev rec x bs(n2w 64)M0 Site ancestor_byte_checked Fetch Fe Gap Cls Hd Bs ltac:(lia)ltac:(right;lia)Cell Call).
+exact(YfS4 input ctxt s0 k s t ev rec x D Site Fetch M Fe Gap Cls Hd ltac:(lia)Cell Call).
Qed.
End Qbb1.
Module Qbb2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QhU Qb4n Qbau QbWZ QC8 Q9v QUt Qag Qd3 Qfb Qd5 QaF Qaa QfI QaG QaE QfJ QQ QbF Qbd QdO Qir QAk QN QkI Qae Qwk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Definition YgUo {F}(a out:state 64 F)ev rec:=forall x,YmL ev rec x ->Ye3 ev rec x ->w2n rec<=w2n x ->x<>(ev+n2w 32)%w ->x<>(ev+n2w 40)%w -> (forall i,List.In i YSv ->Ymu(w2n ev+i)8 x) ->cellP a ev rec x(memory a x) ->memory out x=memory a x.
Lemma YgUp {F}(a out:state 64 F)root stack ev rec tail l hp:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yn a hp ->YgUo a out ev rec -> (forall x,Yep a ev x ->w2n x+8<=w2n hp ->memory out x=memory a x) ->forall x,Yep a ev x ->memory out x=memory a x.
Proof.
intros N Live Hp Cells Wint.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuM a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
intros x A.
destruct(Yzx a ev rec hp x(Yfg a ev rec Act)Fe Hp A)as[X|X];[exact(Wint x A X)|].
pose proof(YTt a ev rec base(w2n cap)hp(Yfg a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLJ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YSv ->Ymu(w2n ev+i)8 x).
{ intros i I;unfold Ymu;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(Cells x Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out(conj Sx(conj(Ba x Bm)eq_refl))).
Qed.
Lemma YgUq {F}(start a out:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->eval a Yar=Some(ValWord op) ->evaluate(Yz,a)=(None,out) ->storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW a bs pl rows n bo arr tx log buf address msg fence first lo ->YTH op=true ->YE out ev -> (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) -> (forall x,w2n x+8<=scratchStart ->memory out x=memory a x) ->YgUo a out ev rec ->YfW out bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Before After M N Live Fetch Call(ws&item&L&_&_&_&_& (Cache&_) &_)Head Check Active Keys Wint Cells.
pose proof Cache as(hp&Hp&Al&Hi&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(YgUc a out ev rec hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head(proj1(proj1 Sx))Active Act _ _(YTN a out _ M Fetch Check Call) (Yap _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Call) (ex_intro _ ws(ex_intro _ item Cache))Before After).
2:{ constructor;[exact Hp|unfold Yn;rewrite Keys by(clear;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|intros x I;apply Wint;lia]. }
apply(YgUp a out root stack ev rec tail l hp N Live Hp Cells).
intros x _ Bound;apply Wint;lia.
Qed.
End Qbb2.
Module Qbb3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb4n Qbb2 QgG QbST QbSQ QmF QbZ QaF Qao QbI Qoc QXH QQ Qoe Qbd QgA QJ QN QG QkT QmS Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma YgUr input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yz s ->Ym8 s v -> ~(v=81 \/exists rev,v=YMA rev) ->QXH.Y5v s ->mapped s ->Y7 s ->YaB s ev rec ->Yad s ev ->eval s Yar=Some(ValWord(n2w v)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(Yz,s)=(None,t) ->YTH(n2w v)=true/\YgUo s t ev rec.
Proof.
intros Decl Site Kind Other Kready M A X Buf Fetch Fr Lo Gap Call.
split.
{ destruct Kind as[->|[(Copy&_)|[Eq|[Rev|(Store&_)]]]].
- apply YgAO;clear;cbn;tauto.
- apply YgAO;clear - Copy;cbn;intuition congruence.
- exfalso;apply Other;now left.
- exfalso;apply Other;now right.
- destruct Store as[->| ->];[exact(YgAC true)|exact(YgAC false)]. }
pose proof(proj1 X)as St;pose proof(proj1 St)as E.
intros x Cls Out Rx N32 N40 _ Cp.
destruct Kind as[->|Kind].
- exact(YfW0 input ctxt s0 k s t ev rec _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Kready Call).
- destruct Kind as[(Copy&Ready)|Kind].
+destruct(Yvr s ev Buf A(Ready ev E))as(Lc&Gc&GM&Al&Roof).
destruct Copy as[->|[->|[->| ->]]].
*exact(YfNl input ctxt s0 k s t true ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfNl input ctxt s0 k s t false ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
*exact(YfNT input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
*exact(YfTV input ctxt s0 k s t ev rec _ _ _ Decl Site Fetch M Fr Gap Lo Cls Out Rx N32 N40 Buf A Cp Lc Gc GM Al Roof Call).
+destruct Kind as[Eq|[Rev|(Store&Check)]].
*exfalso;apply Other;now left.
*exfalso;apply Other;now right.
*destruct(Ye25 s ev rec Fr St Buf(Check ev E))as(cur&gas&Lc&Gc&GM&Al&Roof).
destruct Store as[->| ->].
-- exact(YfMh s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
-- exact(YfMX s t ev rec _ cur gas Fetch M Fr Gap Cls Out Rx N32 N40 Buf A Lc Gc GM Al Roof Cp Call).
Qed.
End Qbb3.
Module Qbb4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbb0 Qbb2 Qbb3 QgG Qaw Qd3 Qfb QbZ Qan QaF Qaa Qao QbI Qah Qm8 QQ QmL Qbd QdO Qir QgA QJ QN QG QkI Qae Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgUs input ctxt s0 k(s t:S)ev rec(op:word 8) (bs hp:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ym8 s(w2n op) ->eval s Yar=Some(ValWord(w2w op)) ->Yn s hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs ->mapped s ->Y7 s ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->YgUj s t ev bs.
Proof.
intros D start Site Read Fetch Ptr Max Low M Arena Buf Fe Gap Sx Call.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YT4 start s M0(Yab guestAst _ s0 D)Site)as KR.
pose proof(YcS s ev rec Sx)as Rec.
assert(Cells:YgUo s t ev rec).
{ destruct(classic(w2n op=81 \/exists rev,w2n op=YMA rev))as[Basic|Other].
2:{ exact(proj2(YgUr input ctxt s0 k s t(w2n op)ev rec D Site Read Other KR M Arena Sx Buf Fetch Fe Rec Gap Call)). }
change(eval s Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Basic as[Eq|(rev&Eq)];rewrite Eq in Fetch.
- intros a Cls Hd Ra N32 N40 _ Cell.
exact(YfLa s t ev rec a Fetch M Fe Gap Cls Hd Ra N32 N40 Buf Arena Cell Call).
- intros a Cls Hd Ra N32 N40 Out Cell.
exact(YfN5 input ctxt s0 k s t rev ev rec a D Site Fetch M Fe Gap Cls Hd Ra N32 N40 Out Buf Arena Cell Call). }
destruct(YgDX input ctxt s0 k s t(w2n op)ev rec hp D Site Read KR M Arena Sx Buf Fetch Fe Rec Gap Ptr Max Call)as(St1&_&Mem).
split;[exact(proj1 St1)|split].
- intros h H _ a L U;unfold Yn in H;rewrite Ptr in H;injection H as<-;apply Mem;lia.
- intros x At.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(X:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct At as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YmL ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
refine(Cells x Cls Hd ltac:(lia) (Ne 32 ltac:(lia)ltac:(lia)) (Ne 40 ltac:(lia)ltac:(lia))_(conj Sx(conj _ eq_refl))).
+intros i I;unfold Ymu;cbn[YSv List.In]in I;lia.
+intros b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;lia.
Qed.
End Qbb4.
Module Qbb5.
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
Import BBCopy QbSq QbSt QbSu QJN QZ Qd5 Qcq QaF Qaa QaG QbI Qey QQ QbF Qbd QJ Qab QN QG Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgUt(start s u t:S)root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached QG.entry_call start Yz s ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->Y7 s ->Yem s ->YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->Ykp s bs tx msg fence first ev ->evaluate(Yz,s)=(None,u) ->Yl t=Yl u ->YE t ev/\Yj t ev 112=Yj s ev 112/\ (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) /\ (forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End.
pose proof X as(((Ev&_) &_) & (Act&_) &_&L).
pose proof(YgCa s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act L Res Lay)as Storage.
destruct(Yvr s ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
destruct(Y7R start s u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms Nest X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as((New&_) &_&_&Keep&Slots&_).
assert(Mem:memory t=memory u)by exact(f_equal(@memory _ _)End).
split;[change(YE(Yl t)ev);rewrite End;exact New|].
split;[unfold Yj;rewrite Mem;exact(Slots 112(or_introl eq_refl))|].
split;[|rewrite Mem;exact Keep].
intros a Above;rewrite Mem.
destruct(YgCM start s u root stack ev rec tail l op _ _ M Site Range Fetch Ms Nest X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as((_&High) &_).
apply High;split;[now right|].
destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
intro Eq;rewrite Eq,Yo in Above by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qbb5.
Module Qbb6.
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
Import BBCopy Qbb5 QbXD QJN QbY5 QZ Qd5 QaF Qaa QaG QbI QQ QbF Qbd QJ Qab Qcv QaL QN Qar QG QaT QbA Qa0 Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgUu(start s u t:S)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first:mapped start ->reached QG.entry_call start Yz s ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->Y7 s ->Yem s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ykp s bs tx msg fence first ev ->evaluate(Yz,s)=(None,u) ->Yl t=Yl u -> (Ywl s msg bs ->Ywl t msg bs) /\~YgMK s t tx.
Proof.
intros M Site Range Fetch Ms Nest X Buf Arena Copy(hp&old&fresh&warm&Lay)Res Call End.
pose proof(proj1(proj1(proj1 X)))as Ev.
destruct(YgUt start s u t root stack ev rec tail l op hp old fresh warm bs pl rows n bo arr tx log builder msg fence first M Site Range Fetch Ms Nest X Buf Arena Copy Lay Res Call End)as(New&Slots&High&Keep).
destruct Lay as(Ptr&_&_&_&Fit&FM&Top&Bound&_&_&_&Tx&_&Group&_).
split.
- intros Located child Active.
unfold YE in Active,New;rewrite New in Active;injection Active as<-.
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans Slots Slot)(conj _(conj Key Place))).
unfold Yj;destruct Place as[->|Above].
+rewrite Keep;[exact Field|right;right;left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
+rewrite High by exact Above;exact Field.
- intros(spec&h&r&stop&broken&Kind&H&Slot& (Ready&_) &_&_&_&_&_&Damage).
destruct Damage as[Cell|(base&len&a&Seg&W&Diff)].
+assert(Small:record_offset spec+8<=72)by(destruct Kind as[->| ->];cbn;lia).
apply Cell;unfold Yj;apply Keep;right;left;unfold YA.
rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybo _ _ _ _ spec Tx Member)as(pre&row&post&Eq&Binding).
assert(InRow:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Field;rewrite Slot in Field;injection Field as Same.
pose proof(Ya8 s h hp r row Ready(proj1(proj1 Group row InRow))Same)as Id;subst row.
apply Diff;apply Keep;right;right;right;exists r,base,len;auto.
Qed.
End Qbb6.
Module Qbb7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbax Qlk QJ QG Qcn Qam Qnf Qbav QbY5 FrameIterationWork QbU QaG QQ QbF Qbd QaA Qb9 Qab QaL QN Qap.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QpS QbRt Qbb1 Qe5 Qbb4 QgG QbI Qas Qan Qad QaF Qg6 Qbb0 QbXD QdS.
Import Qbb6 Qrp Qp7 BBCopy Qah QE4 Qfj.
Definition YgUv(s t:S):Prop:=exists j,source_work YF YR s=Some j/\ (YbE s t j \/ ~YbE s t j/\exists pc(op:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w op)) /\ ~Ye5(Ybg(YaX s)pc)op/\ List.In(w2n op)YfP/\ ~ (160<=w2n op<=164)).
Lemma YgUw input ctxt s0 k(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR s ->mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb6 s tx ->w2n YG<=w2n bs ->Y7 s ->Yem s ->log_ready s bs tx msg fence first -> (forall v,~YgAa s v) -> (forall e,YE s e ->Yad s e) ->evaluate(YR,s)=(None,t) -> ((Ywl s msg bs/\~Ywl t msg bs) \/YgMK s t tx) ->YgUe s t ->YgUv s t.
Proof.
intros D start Site M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &Prefix&_)R Order Sponge Arena Copy Logs Ranges Buf Run Bad(j&W&Cases).
exists j;split;[exact W|].
destruct(classic(YbE s t j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
destruct Cases as[Done|(pc&op&Pc&Fetch&Other)];[contradiction|].
exists pc,op;refine(conj Pc(conj Fetch(conj Other _))).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YlL s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybg(YaX s)pc)in*.
pose proof R as(hp&_&_&_&Ptr&_&Max&BT&Tx&Fence&Msg&Bound&Bs&_).
change(w2n Yy)with scratchStart in Max.
pose proof(Yka _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
assert(NotLog:~(160<=w2n op<=164)).
{ intro Range.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YgUu start en u t root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log builder msg fence first M0 Dispatch Range Fetch M Nest Xs(Buf ev Ev)Arena Copy(Yzr s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl R) (Ys3 s en bs tx msg fence first ev eq_refl(Logs ev Ev))Call End)as(Target&Marks).
destruct Bad as[(Before&After)|Damage];[exact(After(Target Before))|apply Marks].
destruct Damage as(spec&h&r&stop&broken&Kind0&H&Slot&Tr&Rest).
exists spec,h,r,stop,broken;refine(conj Kind0(conj H(conj Slot(conj _ Rest)))).
exact(YeM s en h r Tr eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
split;[|exact NotLog].
apply NNPP;intro Excluded.
assert(Kind:(w2n op=64 \/w2n op=92) \/Yk0 op \/Ym8 s(w2n op)).
{ apply NNPP;intro No.
assert(Case:YH2(w2n op))by(exact(YgAk _ op(fun A=>No(or_intror(or_introl A))) (fun B=>No(or_introl(or_introl B)))(fun T=>No(or_introl(or_intror T)))Other)).
destruct(YgDa s _(fun B=>No(or_intror(or_intror B)))Case)as[Writers|(_&Fail)].
- exact(Excluded Writers).
- exact(Ranges _ Fail). }
assert(Fields:YgUj en u ev tx).
{ destruct Kind as[Lookup|Rest].
{ exact(YgUn input ctxt s0 k en u root stack ev rec tail l(w2n op)bs tx msg fence first D Dispatch Lookup Fetch M Nest Xs(Yi3 s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill)))) (owned_packet_frame s en _ _ _ _ _ eq_refl Prefix)Call). }
apply(YgUl en u ev bs tx ltac:(lia)).
destruct Rest as[Ar|Mem].
- exact(YgUk input ctxt s0 k en u root stack ev rec tail l op bs D Dispatch Ar Fetch Bs ltac:(lia)Nest Xs Call).
- destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
exact(YgUs input ctxt s0 k en u ev rec op bs hp D Dispatch Mem Fetch Ptr Max Sponge M Arena(Buf ev Ev)Fe Gap(proj1 Xs)Call). }
destruct Fields as(Active&Low&High).
assert(Keep:YgUj s t ev tx).
{ split;[change(YE(Yl t)ev);rewrite End;exact Active|].
split.
- intros h H MaxH a L U;rewrite(f_equal memory End:memory t=memory u);exact(Low h H MaxH a L U).
- intros a A;rewrite(f_equal memory End:memory t=memory u);exact(High a A). }
destruct(YgUm s t ev bs pl rows n bo arr tx log builder msg fence first R Order Ev Keep)as(Target&Marks).
destruct Bad as[(Before&After)|Damage];[exact(After(Target Before))|exact(Marks Damage)].
Qed.
End Qbb7.
Module Qbb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbYq QOG QbT0 QT QU QfX Qd3 QWe Qan QaF Qah QaU QfJ QsP QdI QQ Qa9 QbF Qbd Qe8 Qac Qai QaA QJ QaW Qab Qaj QgM QY QN QJV QG Qap QkI Qf0.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem YgUx input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->YmL ev rec addr ->Ye3 ev rec addr ->YNz ev addr ->w2n rec<=w2n addr ->cellP s ev rec addr(memory s addr) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Cls Hand Unt Rx Live Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YB2)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(en:=YaY s(n2w op)).
pose proof(Yix _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuK op))h ->Yl h=Yl s ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->cellP y ev rec addr(memory s addr)).
{ intros h y r Site Eq Run Good.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H.
assert(Ty:lower<=clock y)by exact(N.le_trans _ _ _ Time H).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Visit.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yx _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
- destruct Yzw as(Cc&Ka&Kc).
exact(YgQv false input ctxt s0 k _ Ykl YCb h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct Yzw as(Cc&Ka&Kc).
exact(YgQv false input ctxt s0 k _ Ykl Qjr.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
- destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(YgQv true input ctxt s0 k _ YBa size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _ D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Cls Unt Rx Lo Ch).
}
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->cellP z ev rec addr(memory s addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main sys en z op _ _ ret(YGT op Byte)(YGS op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main sys en z op _ _ exn(YGT op Byte)(YGS op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(cellP_data y z ev rec addr _(f_equal(@Yx _)Fin)(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaD YF Yz s)as(kk&W).
destruct(YgS s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qbb8.
Module Qbb9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr QW0 Qbb8 QZ QT Qfb Qan QaF Qaa QaG QbI Qah QQ QbO Qa9 QbF Qbd Qai QJ QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Lemma YgUy input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Yem s ->Yad s ev ->Y7 s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YE t ev/\Yj t ev 112=Yj s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D start main Kind Sys Site U P Time Floor Order Live Copy Buf Arena Fetch Call.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Live as(N&J& ((Ev&Cur&Empty&St) &L) &Ix).
pose proof(proj1(proj1 J))as Sx.
pose proof(YcS s ev rec Sx)as Rec.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(Yvr s ev Buf Arena(Copy ev Ev))as(H32&_&_&Align&_).
assert(Price:exists code,YTp code=(n2w op:word 64)).
{ destruct Kind as[->|[->| ->]];[exists ReadBalance|exists ReadHash|exists ReadSize];reflexivity. }
destruct Price as(code&Id).
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Site(surjective_pairing(evaluate(main,sys)))Call))as Low.
destruct(YgE1 code input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D M Sys Site Time Copy Buf Live Floor U P ltac:(now rewrite Id)Call Low(ex_intro _ _(conj H32 Align)))as(((New&_) &Obs) &_).
split;[exact(proj1 New)|split].
2:{ intros x Above;apply Obs;split;[now right|].
intro E;rewrite E,Yo in Above by(pose proof(w2n_lt ev);lia);lia. }
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,i<=232 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia).
unfold Yj.
refine(YgUx input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ D Kind Sys Site U P Time Floor Order N Rec J Ix L _ _ _ _(conj Sx(conj _ eq_refl))Fetch Call).
- split;[right;rewrite Off by lia;lia|intros i I;apply Ne;cbn in I;lia].
- split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;rewrite R32,Off in E by lia;lia].
- split;[apply Ne;lia|rewrite Off by lia;lia].
- rewrite Off by lia;lia.
- destruct St as(base&sp&cap&fp&top&B&Sp&C&Size&Limit&Lw&Fitb&_).
intros base' cap' Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;right;rewrite Off by lia;lia.
Qed.
End Qbb9.
Module QbbA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy Qbb9 Qnf QbY5 QZ QT Qan QaF Qcn FrameIterationWork QbU Qam QaG QbI QyX Qn2 QQ Qbd Qai QaA QpS Qlk QJ Qab QY QN QG Qap Qas.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgUz(s t:S)msg:Prop:=forall j pc(op:word 8),source_work YF YR s=Some j -> ~YbE s t j ->eval s(Ybb(strlit "ev")0)=Some pc ->eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w op)) ->w2n op=49 \/w2n op=63 \/w2n op=59 -> (exists ev,YE s ev/\Yj s ev 112=panSem.Word msg/\ YE t ev/\Yj t ev 112=panSem.Word msg) /\ Yj t msg 32<>Yj s msg 32.
Lemma YgV0 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Y7 s ->Yem s ->(forall e,YE s e ->Yad s e) ->evaluate(YR,s)=(None,t) ->Ywl s msg bs ->~Ywl t msg bs ->YgUz s t msg.
Proof.
intros D start main Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)Joint Arena Copy Buf Run Located Bad j pc op W Non Pc Fetch Kind.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YlL s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybg(YaX s)pc)in*.
pose proof(Yka _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YpD bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YE s child)in E';unfold YE in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k en bs tx D(reached_trans _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
destruct(YgUy input ctxt s0 k sys en u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Sys Dispatch U P Time Floor Order(conj Nest(conj(conj Xs(conj(Yi3 s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))(conj(conj(proj1 Live)L)Ix)))Copy(Buf ev Ev)Arena Fetch Call)as(New&Ptr&High).
assert(Et:YE t ev)by(change(YE(Yl t)ev);rewrite End;exact New).
assert(Keep:Yj t ev 112=Yj s ev 112)by(unfold Yj;rewrite(f_equal memory End:memory t=memory u);exact Ptr).
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
assert(Diff:Yj t pm 32<>Yj s pm 32).
{ intro Same;apply Bad;intros child Act.
unfold YE in Act,Et;rewrite Et in Act;injection Act as<-.
exists pm,addr;exact(conj(eq_trans Keep Slot)(conj(eq_trans Same Field)(conj Key Place))). }
destruct Place as[->|Above].
- split;[exists ev;rewrite Keep;auto|exact Diff].
- exfalso;apply Diff;unfold Yj;rewrite(f_equal memory End:memory t=memory u);exact(High _ Above).
Qed.
End QbbA.
Module QbbB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QLn Qbb7 Qnf Qbar QbbA QT Qan QaF Qcn FrameIterationWork QbU Qam QaG QyX Qn2 QQ Qbd Qai QaA QpS Qlk QJ QY QN QG Qap.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgV1(s t:S):Prop:=exists j pc(op:word 8),source_work YF YR s=Some j/\ ~YbE s t j/\eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w op)) /\ (w2n op=49 \/w2n op=63 \/w2n op=59).
Definition YgV2(s t:S):Prop:=YgUv s t/\~YgV1 s t.
Lemma YgV3(s t:S)tx msg:YgUv s t ->YgUz s t msg -> (YgV1 s t ->YfV s t tx msg) ->YgV2 s t.
Proof.
intros Res Root Keep;split;[exact Res|intro Hit].
pose proof(proj1(Keep Hit))as Same.
destruct Hit as(j&pc&op&W&Non&Pc&Fetch&Kind).
exact(proj2(Root j pc op W Non Pc Fetch ltac:(tauto))Same).
Qed.
Lemma YgV4 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->evaluate(YR,s)=(None,t) ->YgV1 s t ->YfV s t tx msg.
Proof.
intros D start main Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)Joint Run(j&pc&op&W&Non&Pc&Fetch&Kind).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YlL s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybg(YaX s)pc)in*.
pose proof(Yka _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YpD bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YE s child)in E';unfold YE in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k en bs tx D(reached_trans _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
pose proof(YgUV input ctxt s0 k sys en u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Sys Dispatch U P Time Floor Order Nest Lo(conj Xs(conj(Yi3 s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl)))Ix L Fetch Call)as Effect.
exact(Yhg s en t tx msg(YgP s en tx msg eq_refl) (Yhg en u t tx msg(proj2 Effect) (YgP u t tx msg End))).
Qed.
End QbbB.
Module QbbC.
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
Import QbYO Qbah QT QU QfX Qd3 QaF Qao QaG QaU QfJ QQ Qbd QaA QJ Qab Qaj QrL QgM QN QJV Qap Qf0.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YgV5 {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:List.In op YB2 ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ye3 ev rec addr ->let Q:=YHo bs pl rows n bo arr tx log builder msg fence first a in(forall h y r,reached main start(Yh(YuK op))h ->Yl h=Yl a ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->Q y/\cellP y ev rec addr(memory a addr)) ->evaluate(Yz,a)=(None,out) ->Q out/\YE out ev/\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x/\cellP x ev rec addr(memory a addr) ->Q y/\cellP y ev rec addr(memory a addr)).
{ intros x y SF(I&St);split;[exact(YgUE bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _(f_equal(@Yx _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z/\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en z op _ _ ret(YGT op Byte)(YGS op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en z op _ _ exn(YGT op Byte)(YGS op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(I& ((E&_) &_) &_&Same).
exact(conj(YgUE bs pl rows n bo arr tx log builder msg fence first a z(set_locals(locals a)z)eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz& ((Ez&Cz&Bz&Sz) &_) &_&Same).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
destruct(YoS entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv&Keep).
split.
2:{ split.
- unfold YE;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(YgUE bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(YgUF bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+intros key I;apply Keys;apply in_or_app;now left.
+intros loc Hi;apply Words;lia.
Qed.
End QbbC.
Module QbbD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeR QXI QfK QZ QT QU Qoo Qaa Qao QaG QaU Qbm QQ Qbd Qfd QJ Qab QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Local Opaque guestAst.
  Theorem YgV6 {F} root(start s t:state 64 F)ev msg target r(P:state 64 F->Prop):reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev -> (w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yj s ev 112=Word msg ->Yj s msg 32=Word target -> (forall x,P x ->YE x ev) -> (forall x y,Yl y=Yl x ->P x ->P y) -> (forall stmt x y o fuel,Yel(effect_function YcP fuel)stmt=true ->mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaZ o ->P y) -> (forall en z v,reached root start(Yh guestFn_get_account)en ->Ya en(strlit "addr")target ->P en ->evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yah r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YsX,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase YsX s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase YsX s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yj mid ev 112=Word msg).
{ unfold Yj;rewrite(YfYl s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid msg 32=Word target).
{ unfold Yj;rewrite(YfYl s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yo ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YGZ]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YGZ])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfYm mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YGZ](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter en z v GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YI _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yin(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QbbD.
Module QbbE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QbFW QbYO Qlt QbYq QGC Qbah QbbD QZ QT QkL Qan Qah Qql Qni Qgy QaU QfJ QsP QdI QdN QQ Qa9 QbF Qe8 Qac Qai QJ QaW Qaj QY QN QkG QG QkI.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YgV7 input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YcL bs target ->YmL ev rec addr ->w2n rec<=w2n addr ->let P:=fun s=>cellP s ev rec addr(memory h addr) /\ YHo bs pl rows n bo arr tx log builder msg fence first h s/\rj_inv h ev rec tail l bs tx msg fence first s/\ YeT s bs pl rows n bo arr tx log builder msg fence first/\ Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Cl High P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YgV6 body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cell&Rows&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(cellP_data x y ev rec addr _(f_equal(@Yx _)F)Cell)|].
split;[exact(YgUE bs pl rows n bo arr tx log builder msg fence first h x y F Rows)|].
exact(conj(YjV x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkF x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(Yhw x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cell&Rows&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Y3V stmt x y ev rec fuel o addr _ Check Mx Fr Gap Cl Cell Call Flow)|].
split;[exact(YgUH bs pl rows n bo arr tx log builder msg fence first stmt h x y ev rec fuel o Check Mx Fr St Call Flow Rows)|].
exact(conj(Yt5 x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(Ytd stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cell&Rows&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfo en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yec en bs tx target).
{ destruct TK as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
pose proof(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
pose proof(proj2(Y84 input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key))as Keep.
split;[exact(YPp en z ev rec addr _ Fr Gap High Cell(proj1(proj1 Jz))Keep)|].
split.
{ refine(Y4d bs pl rows n bo arr tx log builder msg fence first h en z Rows _).
exact(YgPh input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor target Kp Kb Key(proj1 Rows)). }
split.
+exact Jz.
+exact(YfYj input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QbbE.
Module QbbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbYO QbWm QbbC QbbE QZ QT Qd3 Qan QaF Qaa QaG Qah QfJ QsP QdI QQ Qa9 QbF Qe8 Qac Qai QJ Qaj QY QN QG QkI.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YgV8 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->Yy7 s ev msg bs ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->YHo bs pl rows n bo arr tx log builder msg fence first s t/\YE t ev/\memory t x=memory s x.
Proof.
intros D start main body Sys At U V Time Floor Order N(cm&target&C&Target&TK&Place)Lo J Ix L Fetch Call x Where.
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 L)as(hp&_&_&_&_&_&Top&_&_&_&Msg&Bound&_).
change(w2n hp<=scratchStart)in Top;lia. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof(proj1(proj1 J))as Sx.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YmL ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
refine(YgV5 main sys s t ev rec 71 x bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Gap Lo Hd _ Call).
intros h y r Site Eq Run Good.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(YgPc bs pl rows n bo arr tx log builder msg fence first h h(proj1 Lh)eq_refl)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(Chx:cellP h ev rec x(memory h x))by(rewrite Mem;exact(cellP_data s h ev rec x _(f_equal(@Yx _)Eq)Cell)).
destruct(YgV7 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b x D Sys Site U V Time Floor Order N Lim Ch Th TK Cls ltac:(lia) (conj Chx(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh))))Run Good)as(Cy&By&Jy&_).
rewrite Mem in Cy.
exact(conj(Y4d bs pl rows n bo arr tx log builder msg fence first s h y(YgPc bs pl rows n bo arr tx log builder msg fence first s h(proj1 L)Eq)By)Cy).
Qed.
End QbbF.
Module QbbG.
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
Import QaC QLn QZ QT QU QJU Qaa QaE Qiq QQ Qcv Qmk QrW Qbi QaL QN Qar Qau Qb9Q QaT Qae QbA Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YgV9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->(forall spec,call_mark spec ->record_offset sp<>record_offset spec) ->Yj s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->YfV s t tx msg.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Post Sp Off Field M T Body.
destruct(Ybo _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\ forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->YA b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yau(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Yk7 s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End(proj1(YfH _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(Ywu s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YA,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
refine(YgMN s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold Yj;apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybo _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya8 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
assert(Ne:Yq item<>Yq q).
{ rewrite map_app in ND;pose proof(proj1(YOm _ _ ND))as Dist;rewrite map_app in Dist.
exact(Yf2p s tx _ _ Tx(proj2(YOm _ _ Dist))sp spec _ _ Sp Member(Off spec Kind)Sl(proj1 Binding)). }
pose proof(proj2 Group item q In I Ne)as Peer.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.
Lemma YgVA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp next:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->YSI s t hp next log ->YfV s t tx msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&_&TF&FM&MF&FH&_&_&_&Tx&_&Group&_)Post Hp After D B W.
unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-.
refine(YgMN s t bs pl rows n bo arr tx log builder msg fence first Post D B _ _ _).
- unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind;assert(Small:record_offset spec<=56)by(destruct Kind as[->| ->];cbn;lia).
unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros spec Kind h r Ph Slot Tr b len a Seg Cell.
assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybo _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(Iq:List.In q fresh)by(rewrite Eq;apply in_elt).
assert(I:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
pose proof(proj2(proj1 Binding))as Read;rewrite Slot in Read;injection Read as Same.
pose proof(Ya8 s h hp r q(proj1 Tr) (proj1(proj1 Group q I))Same)as Id;subst r.
destruct(proj1(proj1 Group q I))as(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
pose proof(proj2(proj1 Group q I)log YP b len Own Seg)as Apart.
unfold YA in Cell;unfold YU in Apart;apply W;lia.
Qed.
End QbbG.
Module QbbH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qlt QbNV QXO Qat QZ QT Q70 QU QPH QvH Qvk Qaa QaE Qiq Qm4 QQ Qha Qac QbC QJ Qab Qcv Qb3O Qb8Z QbLm QkQ QjI Qajg QnA QaQ QN Qar Qau QG Qay QaT Qae Qfj QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YTu {F}(s t:state 64 F)bs tx msg fence first owns:Yl t=Yl s ->YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns.
Proof.
intros Eq Rt.
apply(Yjg s t bs tx msg fence first owns Rt(f_equal(@memaddrs 64 F)Eq)(f_equal(@be 64 F)Eq)).
- intros k _;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals s)k);now rewrite Eq.
- intros a _;change(memory(Yl t)a=memory s a);now rewrite Eq.
Qed.
Lemma YgVB {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns:mapped s ->YZ s bs tx msg fence first owns ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->owns log YP ->YuG s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yj s tx 64=Word tab ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->memaddrs en=memaddrs s ->be en=be s ->YSI s en hp top log ->YZ en bs tx msg fence first owns/\Yn en top/\Yj en tx 64=Word tab/\exists r,Yq r=tab/\YaR en top r.
Proof.
intros M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Yde s hp h H Ptr)as Eq;subst h.
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YW8 s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YYT en hp top r);[|exact(proj1 Span)].
apply(YeM s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjf s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YU in*;lia.
Qed.
Theorem YgVC {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbK s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yfk s t bs tx msg fence first.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:YZ s bs tx msg fence first owns)by exact(Yrg s bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(Own:owns log YP)by(right;left;left;unfold Ybz;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEt QG.entry_call start s t hp log tab(YD bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgVB s en bs tx log msg fence first hp next _ rn tab owns M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
assert(Buf:owns(YD bs)64)by(right;left;left;unfold Ybz;right;right;right;left;left;left;split;reflexivity).
destruct(Yf0X en fin bs tx msg fence first(Build_record_table 64 52 56 8)tab(YD bs)value rv owns ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto) (path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (YfvZ en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)Se Te Ke Ve Ev)as(Pfin&_).
exact(YTu fin t bs tx msg fence first owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfqN QG.entry_call start s t hp log tab(YD bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YW8 s t bs tx msg fence first hp hp owns log Pair H _ Al(conj(N.le_refl _)Lim)Before After Own _ _ Dom Byte _).
*unfold Yn;rewrite Glob;exact H.
*now rewrite Glob.
*now rewrite Glob.
*intros a _ _;now rewrite Mem.
+destruct(YgVB s en bs tx log msg fence first hp next _ rn tab owns M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
apply(YTu fin t bs tx msg fence first owns Ft).
refine(proj1(Yezu en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields(Build_record_table 64 52 56 8)tab rv owns ltac:(intros;now right)Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te Ev _)).
intros _ h q _((_&Field) &_)Ready;change(Yj en tx 64=Word(Yq q))in Field;rewrite Se in Field.
assert(q=r)by(apply(Ya8 en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End QbbH.
Module QbbI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QLn Qbak QbbG QbbH Qat QZ QT QU Qvk QaE QQ Qac QJ QgS QbLm QkQ QaL QN QG Qay QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgVD {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbK s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YfV s t tx msg.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEt QG.entry_call start s t hp log tab(YD bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgVB s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Yhg s en t tx msg(YgVA s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp next R Pen H After De Be Jf)_).
refine(Yhg en fin t tx msg _(YgP fin t tx msg Ft)).
refine(YgV9 en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen(Ycr t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YD bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfqN QG.entry_call start s t hp log tab(YD bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YgUK s t tx msg Same Dom Byte).
+destruct(YgVB s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Yhg s en t tx msg(YgVA s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp next R Pen H After De Be Jf)_).
refine(Yhg en fin t tx msg _(YgP fin t tx msg Ft)).
refine(YgV9 en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen(Ycr t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QbbI.
Module QbbJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QLn QFt QbbI QbNg Qat QU QLG Qww Qvk Qhq QaE QQ Qj6 Qaf Qaq QbLs QJ QgS QaL QN QG Qay Qaz QanG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YgVE {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=Yfvv::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YD bs) ->YbK u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YfV u t tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeV3 u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfvu u f Yfvv rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcW u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Yhg u en _ tx msg(YgP u en tx msg eq_refl)_).
refine(Yhg en z _ tx msg _(YgP z(empty_locals(set_locals(locals u)z))tx msg eq_refl)).
refine(YgVD start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycr(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qj6.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV5)as ->.
destruct(YfqT false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV6)as ->.
right;exact(conj Visit Body).
Qed.
End QbbJ.
Module QbbK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbw Qbf QaD QLn QbZo QFt QbNi QbIS QbFM QbbJ Qex Qat QT QU Qw8 Qd8 QvH Qvk Qnr Qhq QaE QQ Qa9 Qax Qac QId Qj6 QJ QgS QY QaL QN SiteTracker QG Qay Qbx QHD Qae Qad.
Import QCA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Theorem YgVF {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YBf e ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YBf,e)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->YfV e t tx msg.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YF0 in Hi;lia).
cbn[YBf Yh guestFn_set_transient_storage body]in Run.
destruct(Yxj YBf e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _ C En1 YeV9)as ->.
destruct(YjL(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YFw(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yda _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb2 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDR e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YgT1 e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia) (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YD bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-YfV _ ?last _ _=>pose proof(Ycr last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;refine(Yhg e t2 last tx msg _(YgP t2 last tx msg eq_refl))end.
destruct(YfgF _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(Yhg e x2 t2 tx msg Pair2 _).
exact(YgVE start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Yda _ _ _ _ C Ln)as C2.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeSp _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoO in D.
injection D as<-;injection E as<-;apply YeKY;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(stop:=Yac h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(Yxr x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yac;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-YfV _ ?last _ _=>pose proof(Ycr last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;refine(Yhg e t4 last tx msg _(YgP t4 last tx msg eq_refl))end.
assert(K5:Ya x5(strlit "k")(YD bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Yhg e x2 t4 tx msg Pair2 _).
refine(Yhg x2 x5 t4 tx msg _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(YgMO x2 x5 bs pl rows n bo arr tx log builder msg fence first h RM2 RM5 _(eq_trans D5 D4') (eq_trans B5 B4) (fun a _=>Keep a)).
unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YgVE start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbbK.
Module QbbL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QkO QeR Qbf QbYO QbYq QLn QbNm QtI QPE QbNk Qbah QFt QbIR QbbK QbNj QbIU QbOE QbIT Qat QZ QT Qa2 QDr Qvk Qaa Qao QFv Qhq QaE QaU QfJ QqW QQ Qa9 Qy6 QfH Qac QdH Qj6 QJ Qaj QfU Qb5T QY QN Qar Qyv SiteTracker QG QKH QkI Qay Qbx Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgVG {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx -> (forall tab,Yj h tx 64=Word tab ->w2n log+YP<=w2n tab) ->scratchStart<=w2n rec ->(YmL ev rec addr/\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->YHo bs pl rows n bo arr tx log builder msg fence first h t/\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfxc bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\YHo bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Yfxc bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ exact(YgUG bs pl rows n bo arr tx log builder msg fence first h x y(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x)))))PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(Yzk x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
pose proof(YgPc bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(Y2W(Yh guestFn_op_tstore)h P Move YL8 _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YL8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yt8;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YEu _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(YgUF bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YDv _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(Yxr x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbL key 7 f((proj1(forallb_forall _ _))Check f(YCi f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb2 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxa guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7o x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof(Y7o x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(proj1 PairX)as(top&_&_&_&Ptr&_).
refine(Y4d bs pl rows n bo arr tx log builder msg fence first h x z PairX(YgPd bs pl rows n bo arr tx log builder msg fence first x z top(proj1 PairX)RMz Ptr D B _)).
intros;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YPp x z ev rec addr _ Fr Gap(proj2 Clear)Current(YKD x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVI h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YPp x z ev rec addr _ Fr Gap(proj2 Clear)Current(YKD x z ev rec Fr Gap(YfgD x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeV(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(Qyv.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeVJ)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
destruct(Yfvy start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qj6.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfxd bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcW x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Y4d bs pl rows n bo arr tx log builder msg fence first h x z PairX(conj RMz _)).
refine(Yhg x en z tx msg(YgP x en tx msg eq_refl)_).
exact(YgVF start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qj6.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcW x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QbbL.
Module QbbM.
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
Import QbYO QbbC QFt QbbL Qat QZ QT Qag QZy Qd3 Qwf QSb QJ8 Qayy Qayx QDr QI6 Qvk QaF Qaa Qao QaG Qaz0 QyX QaE QaxP QfJ QQ Qbd Qac Qai Qcp Qaf Qc0 QJ Qaj QY QaxO QN QG QkI QaT QdS.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YgVH input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya6 s ev rec ->Yb6 s tx ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) -> (YmL ev rec addr/\w2n rec<=w2n addr) ->Ye3 ev rec addr ->cellP s ev rec addr(memory s addr) ->YHo bs pl rows n bo arr tx log builder msg fence first s t/\YE t ev/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeVj input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YLx input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(YgV5 main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 9)Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiC s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YgVG start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
exact(Y4d bs pl rows n bo arr tx log builder msg fence first s h y(YgPc bs pl rows n bo arr tx log builder msg fence first s h R Eq)Reg).
Qed.
Theorem YgVI input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Y3e s ev rec ->Yb6 s tx ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->forall x,x=(ev+n2w 112)%w \/w2n ev+280<=w2n x ->YHo bs pl rows n bo arr tx log builder msg fence first s t/\YE t ev/\memory t x=memory s x.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call x Where.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+112 \/w2n ev+280<=w2n x)by(destruct Where as[->|A];[left;apply Off;lia|now right]).
assert(Ne:forall i,i<=232 ->i<>112 ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YmL ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:Ye3 ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YgVH input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Fields Rows Fetch Call(conj Cls RxBound)Hd Cell).
Qed.
End QbbM.
Module QbbN.
Import Qm0 Qac Qb9 Qe5 QbZj QJN Qrp Qb8T Qr2 QbaS Qzw Qt4 QbaZ QC8 QbWV Qno Qd2 QZy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import BBCopy QLn Qbag Qbas Qbb7 QbXD QbbB Qnf QbbF QFt QbY5 QbbM Qat QZ QT Qaw Qan Qvk QaF Qcn FrameIterationWork QbU Qam QaG QbI Qah QyX QaE Qn2 QsP QQ QbF Qbd Qai QaA QpS Qlk QJ Qab QY QN QG Qap Qay QdS Qas.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgVJ(s:S)bs pl rows n bo arr tx log buf(address:word 64)msg fence first:Prop:=exists head cell dir floor packet stop,Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s/\ w2n log<=w2n bo/\w2n bo+88<=w2n arr/\w2n log<=floor/\w2n tx+72<=w2n address.
Definition YgVK(s t:S):Prop:=exists j pc(op:word 8),source_work YF YR s=Some j/\ ~YbE s t j/\eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w op)) /\ (w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255).
Lemma YgVL input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log msg fence first buf address lo items kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Y7 s ->Yem s ->(forall e,YE s e ->Yad s e) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yb6 s tx ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgVJ s bs pl rows n bo arr tx log buf address msg fence first ->YbD s msg ->Ygg s tx -> (forall e,YE s e ->Ykp s bs tx msg fence first e) ->evaluate(YR,s)=(None,t) ->Ywl s msg bs ->YgVK s t ->YfV s t tx msg/\Ywl t msg bs.
Proof.
intros D start main builder Sys Site U P Time Floor M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &Chain) &_)Joint Arena Copy Buf KeyGap After Fields Rows SP Nib Kpl PL Kglobal Layout Context85 Warm Marks ResLog Run Located(j&pc&op&W&Non&Pc&Fetch&Kind).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YlL s t j(proj1 M)Run W)as[Finish|(p&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybg(YaX s)pc)in*.
pose proof(Yka _ _ _ _ j pc(proj1 M)Site Run W Non Pc)as Dispatch.
destruct(YpD bs pl rows n bo arr tx log builder msg fence first s en eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
change(YE s child)in E';unfold YE in E';rewrite Ev in E';injection E' as<-.
change(FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r))in R';rewrite Cur in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k en bs tx D(reached_trans _ _ _ _ _ _ Sys Dispatch)Bs Ts BT ltac:(lia))as Order.
change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch.
assert(J:rj_inv en ev rec tail l bs tx msg fence first en).
{ exact(conj Xs(conj(Yi3 s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(Chain ev rec tail(conj Ev(conj Cur Spill))))(fun _ _=>eq_refl))). }
assert(Both:YfV en u tx msg/\YE u ev/\Yj u ev 112=Yj en ev 112/\ (forall x,w2n ev+280<=w2n x ->memory u x=memory en x)).
{ destruct Kind as[Kind|[Kind|[Kind|[Kind|[Kind|Kind]]]]];rewrite Kind in Fetch.
- pose proof(YgV8 input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Dispatch U P Time Floor Order Nest(Located ev Ev)Lo J Ix L Fetch Call)as Effect.
destruct(Effect _(or_introl eq_refl))as((_&Records) &Act&Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x(or_intror Above))))))).
- split.
+exact(proj2(YgUX input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy(Buf ev Ev)Sys Dispatch U P Time Floor Order Nest Lo J Ix L Fetch Call)).
+exact(YgUD input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D KeyGap After Sys Dispatch U P Time Floor Order(conj Nest(conj J(conj(conj(proj1 Live)L)Ix)))Copy(Buf ev Ev)Arena Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(YcW s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After eq_refl Rows)as Ren.
pose proof(YgVI input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items D M0(Qaw.Yab guestAst _ s0 D)Sys Dispatch Cut U P After Fe Gap Lo(proj1 Xs)Fields Ren Fetch Call)as Effect.
destruct(Effect _(or_introl eq_refl))as((_&Records) &Act&Slot).
exact(conj Records(conj Act(conj Slot(fun x Above=>proj2(proj2(Effect x(or_intror Above))))))).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yvr s ev(Buf ev Ev)Arena(Copy ev Ev))as(Len&_&_&Mod&_).
exact(YgU1 input ctxt s0 k lower sys en u bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb D M0(Qaw.Yab guestAst _ s0 D)Sys Dispatch Time U P SP Nib Kpl PL Fr Sep(conj Live(ex_intro _ _(conj Len Mod)))L(proj1 Ix) (Located ev Ev)Fields Warm(Y7T s en tx eq_refl eq_refl eq_refl Marks)Kglobal(YjF start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)Fetch Call).
- destruct Context85 as(head&cell&dir&floor&packet&stop&Gs&O&BA&Low&Older).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yvr s ev(Buf ev Ev)Arena(Copy ev Ev))as(Len&_&_&Mod&_).
pose proof(Yj3 input ctxt s0 k sys _ s D Sys Site)as HandlerOrigin.
assert(LocalG:Yby s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Gs)(conj(proj1(proj2 Gs))(fun _ _=>eq_refl))). }
exact(YgTv input ctxt s0 k lower sys s en u bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M0(Qaw.Yab guestAst _ s0 D)Sys Dispatch Time U P SP Nib HandlerOrigin Kpl PL Fr Sep(conj Live(ex_intro _ _(conj Len Mod)))L(proj1 Ix) (Located ev Ev) (Yct s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl LocalG)KeyGap After O BA Low Older(Y7T s en tx eq_refl eq_refl eq_refl Marks)Kglobal(YjF start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout)Fetch Call).
- assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(YgSu input ctxt s0 k main sys en u start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Sys U P(path_mapped _ _ _ _ M0 Sys)Dispatch Fetch(conj Nest(conj J(conj(conj(proj1 Live)L)Ix))) (Located ev Ev)Order Floor Time(YjF start s en bs pl rows n bo arr tx log buf address msg fence first lo kb ltac:(pose proof(proj1 Order);lia)After eq_refl Layout) (Y8a msg tx s en eq_refl(conj Warm Fields)) (Y7T s en tx eq_refl eq_refl eq_refl Marks) (Ys3 s en bs tx msg fence first ev eq_refl(ResLog ev Ev))Call). }
destruct Both as(Records&Act&Slot&High).
pose proof(Yhg s en t tx msg(YgP s en tx msg eq_refl) (Yhg en u t tx msg Records(YgP u t tx msg End)))as R.
split;[exact R|].
assert(Et:YE t ev)by(change(YE(Yl t)ev);rewrite End;exact Act).
intros child Active;unfold YE in Active,Et;rewrite Et in Active;injection Active as<-.
destruct(Located ev Ev)as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;split;[unfold Yj in Slot|-*;rewrite(f_equal memory End:memory t=memory u),Slot;exact Ptr|].
split;[|exact(conj Key Place)].
destruct Place as[->|Above];[rewrite(proj1 R);exact Field|].
unfold Yj;rewrite(f_equal memory End:memory t=memory u),(High _ Above);exact Field.
Qed.
  Definition YgVM(s t:S):Prop:=exists j,source_work YF YR s=Some j/\ (YbE s t j \/ ~YbE s t j/\exists pc(op:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX s)pc)Yar=Some(ValWord(w2w op)) /\ ~Ye5(Ybg(YaX s)pc)op/\ (w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250)).
Lemma YgVN s t:YgV2 s t ->~YgVK s t ->YgVM s t.
Proof.
intros((j&Work& [Clean|(Non&pc&op&Pc&Fetch&Price&Writer&NoLog)]) &NoRead)NoLocal.
- exists j;split;[exact Work|now left].
- exists j;split;[exact Work|right;split;[exact Non|]].
exists pc,op;refine(conj Pc(conj Fetch(conj Price _))).
assert(A:~(w2n op=49 \/w2n op=63 \/w2n op=59)).
{ intro H;apply NoRead;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
assert(B:~(w2n op=71 \/w2n op=60 \/w2n op=93 \/w2n op=84 \/w2n op=85 \/w2n op=255)).
{ intro H;apply NoLocal;exists j,pc,op;exact(conj Work(conj Non(conj Pc(conj Fetch H)))). }
cbn[YfP List.In]in Writer;lia.
Qed.
End QbbN.
Module QbbO.
Import QbY6 QbY5 Qae QLn.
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
Import QcX QU QbRs QbbN QgB QdQ QT FrameIterationWork QaF QbU Quv Qcw Qge Qam QaR QQ Qb8 Qbd Qac QaB Qb9 QaZ Qab Qlk QJ QN Qyy Qa5 Qn6 Ql3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YgVO(s t:S)tx msg bs:Prop:=exists mid fin ep en z,reached YR s Ybq mid/\Yl mid=Yl s/\ Ya mid(strlit "done")(n2w 1) /\evaluate(Ybq,mid)=(None,fin) /\ Yl t=Yl fin/\clock t=clock fin/\ evaluate(epilogue_call,mid)=(None,ep) /\eval ep YlE=Some(ValWord(n2w 0)) /\ reached Ybq mid Yf8 ep/\evaluate(Yf8,ep)=(None,fin) /\ Yl en=Yl ep/\reached Yf8 ep Qcw.finish_body en/\ YfV s en tx msg/\YfV z t tx msg/\ (Ywl z msg bs ->Ywl t msg bs) /\ ((exists rv,evaluate(Qcw.finish_body,en)=(Some(panSem.Return rv),z) /\Yl fin=Yl z) \/ (exists exn,evaluate(Qcw.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) /\ exists h u,Yl h=Yl z/\evaluate(YxA,h)=(None,u) /\Yl fin=Yl u)).
Definition YVL(s t:S):Prop:=exists pc(op:word 8)u,let en:=Ybg(YaX s)pc in eval s(Ybb(strlit "ev")0)=Some pc/\eval en Yar=Some(ValWord(w2w op)) /\ ~Ye5 en op/\ (w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250) /\ reached YR s Yz en/\evaluate(Yz,en)=(None,u) /\ Yl t=Yl u.
Theorem YgVP(s t:S)tx msg bs:mapped s ->evaluate(YR,s)=(None,t) ->Yan Yaq t=true -> (forall mid ep,Yl mid=Yl s ->evaluate(epilogue_call,mid)=(None,ep) ->YfV mid ep tx msg) ->Ycp t -> (exists hp,Yn t hp/\w2n hp<=scratchStart/\w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp) ->YgVM s t ->YgVO s t tx msg bs \/YVL s t.
Proof.
intros M Run Again Restore Stack Heap(j&W& [(mid&fin&k&Select&Done&Frame&Finish&_&End&_)| (Non&pc&op&Pc&Fetch&Price&Kind)]).
- left.
pose proof(reached_root YR s)as Iter.
destruct(YbMR _ _ _ _ _ _ _ _ Iter Run)as(x&y& [= <-] &Sq&Body&Final).
destruct(Ya1 _ _ _ _ Body)as(m&A&B).
change(evaluate(Ye2,YaX s)=(None,m))in A.
rewrite Select in A;injection A as<-.
change(evaluate(Ybq,mid)=(None,y))in B.
rewrite Finish in B;injection B as<-.
assert(Site:reached YR s Ybq mid).
{ eapply reached_child;[exact Sq|apply seq_right_run;exact Select]. }
assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;rewrite Final in Again;destruct(Ye8 _ Again)as(ww&Test&Pos&_).
pose proof(Ycw s fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yaq eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
destruct(YetV mid fin Done Finish)as(ep&_&Epi& [(Stop&_)|(Test&At&Arm)]);[contradiction|].
pose proof(YI _ _ _ _ Epi(path_mapped _ _ _ _ M Site))as Me.
destruct(Yg8T ep fin Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Yhg s mid en tx msg(YgP s mid tx msg Frame) (Yhg mid ep en tx msg(Restore mid ep Frame Epi)(YgP ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:YfV z t tx msg/\ (Ywl z msg bs ->Ywl t msg bs)).
{ destruct Exit as[(v&R&Eq)|(ex&R&h&u&H&Catch&U)].
- apply(YgOs z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
left;exact(eq_trans End Eq).
- apply(YgOs z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj(f_equal(@clock 64 _)Final) (conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit(conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
- right.
destruct(YlL s t j(proj1 M)Run W)as[Clean|(q&u&byte&cost&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
exists pc,op,u;exact(conj Pc(conj Fetch(conj Price(conj Kind(conj(Yka _ _ _ _ j pc(proj1 M)(reached_root _ _)Run W Non Pc)(conj Call End)))))).
Qed.
End QbbO.
Module QbbP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qar Qae QZ QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaL Qcv.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaE Qb4m Qy9 QaQ Qb99 Qxr Qb4i QUM QdQ QQ QaC Qb4h QN Qab.
Local Opaque evaluate Yi.
Import QbFP Qvk Qmq QcC Qat Qb3 Qyx QC8 QbOJ Qt4 QQ Qag QnX.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R:= (fun s prior=>Yr8 s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Local Abbreviation Rows:= (fun s L=>YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Lemma YgVQ prior:R y prior ->YS2 lo prior ->exists L,Rows y L/\ (forall r,List.In r L ->Ygm prior(Yq r)).
Proof.
intros State Floor.
pose proof State as(rn&rows0&Key&Cap&Dir&Hist&RM&OH&Ext&Cover).
destruct(YfYY prior rows0)as(L&I).
exists L;split.
2:{ intros q InL;exact(proj2(proj1(I q)InL)). }
exists prior;split;[exists rn|exact Floor].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
- intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(L++(old++fresh)++warm) ->List.In q(rows0++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
+intros q Hit;exact(Each q(Sub q Hit)).
+intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
+intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
- intros a R;destruct(Cover a R)as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
Qed.
Lemma YgVR prior:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(epilogue_call,x)=(None,y) ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Run Rm.
destruct(YeXo x y(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
+exact(YJ6 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Rm).
+apply(YJ6 w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YJ6 x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yer5 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
Lemma YgVS prior owns b len:R x prior ->YZ x bs tx msg fence first owns ->owns b len ->YJK x y log -> (forall h q,Yn x h ->Ybj x h q ->Ygm prior(Yq q) ->forall c k,YV q c k ->YU b len c k) -> (forall a,YA b len a ->memory y a=memory x a) /\ (forall h q,Yn y h ->Ybj y h q ->Ygm prior(Yq q) ->forall c k,YV q c k ->YU b len c k).
Proof.
intros Rm Rt O Pass Clear.
assert(Sep:YGt x tx log b len).
{ intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn&inners&N&_& (_&outer&_&_&_&Id& (_& (_&SlotO) &_) &_) &Hist&_).
rewrite Name in N;injection N as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite Slot in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ d m S).
}
pose proof(Yf1f x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(Ygm prior)Rm Rt O Sep(fun _ T=>T)Clear)as G.
destruct Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
destruct(Pass b len _ Lo Size FitAll G)as(Next&Keep).
split;[exact Keep|]. intros hp r;exact(Yf1h y log b len _ hp r Next).
Qed.
End Replay.
Import Parameters.
Theorem YgVT {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->evaluate(epilogue_call,x)=(None,y) ->YkO x y ->YJK x y log ->Ycc x y bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\ exists ws item,Yaz x ws item/\Yaz y ws item/\Yk9 pl bs msg item.
Proof.
intros M Low Before After Ord Run(_&_&Dom&Mono)Pass Preserve(ws&item&L&Work&PW&Placed&Loc&C&Gap&prior& (rn&State) &Floor).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YFS x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:Yr8 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)by(exists rn,L;exact State).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(YgVR x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia)Ord Low Reg Before After Run Rx)as Ry.
destruct(YgVQ y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/Yop ws item b len -> (forall a,YA b len a ->memory y a=memory x a) /\ (forall top r,Yn y top ->Ybj y top r ->Ygm prior(Yq r) ->forall c k,YV r c k ->YU b len c k)).
{ intros b len O.
refine(YgVS x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Ya8 x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YU,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+pose proof(Gap c k b len ltac:(do 7 right;exists r;auto)S)as Clear.
unfold YU in*;tauto. }
assert(New:Yaz y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(YiR x y hp stop ws item Cache Grow _ Dom Byte _).
+exact(Yap _ _(proj1 decoder_keeps_ws) (epilogue_call,x)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj(proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YA,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YP5 y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold YU in*;tauto.
Qed.
End QbbP.
Module QbbQ.
Import Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcC QnS Qjv Qat QT Qag FrameIterationWork Qa5 Qao Qbr Qey QaR QQ QaI Qb9 QJ Qab QN Qar Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import Qyx QC8 QFt Qb4n QaE.
Import QgB Qaz QfX Qhj QbL Qb9 QN QQ QrL Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qzw QbW QaG Qb4i Qat QaE Qds QbWV.
Lemma YgVU {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->Ycp t ->evaluate(YxA,s)=(None,t) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Ms Stack Run Storage.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yaf true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yup en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
assert(J:forall key,List.In key Qb4n.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
apply(YjF start u(set_locals(locals s)u)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl).
destruct(YjF start s en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Storage)as(ws&item&Ls&Work&PW&Placed&Loc&Cx&SepL&Rows).
clear A. pose proof Cx as((h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in P;rewrite H in P;injection P;auto).
subst h.
assert(W:forall a,w2n a+8<=w2n hp ->memory u a=memory en a)by(intros;apply Words;change(w2n Yy)with scratchStart in Max;lia).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yn u hp)by(unfold Yn;rewrite Keys;[exact H|unfold Yi7,YmO;cbn;tauto]).
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhn en u ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cx Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
refine(Yxr en u hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Ls Rows _ J Before After).
constructor;[exact H|exact Hb|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;unfold Yi7,YmO;cbn;tauto|apply Keys;unfold Yi7,YmO;cbn;tauto|exact D|exact B|exact W]. }
split.
+exists hp;refine(conj Hb(conj A(conj Cap(conj L _)))).
refine(YiR en u hp hp ws item R(N.le_refl _)_ D B _).
*set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(strlit "ws")allow _(Ynl,en)(proj1 Ms)_ _ _ Body);vm_compute;reflexivity.
*intros c len q Seg Fit;apply W.
pose proof(YlB en hp ws item L R c len Seg)as(_&_&End).
unfold YA in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YrP en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
*apply Keys;unfold Yi7,YmO;cbn;tauto.
*apply Keys;unfold Yi7,YmO;cbn;tauto.
*intros q Cell;apply W;exact(YtT en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.
End QbbQ.
Module QbbR.
Import Qab QU QaG QJ Qzs Quz.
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
Import QN Qao QQ QaP Qb1 Qn2 Qql QbI Qzw QzM Qat QbOW QdY QZ QT QbRg Q95 QbRh QP5 Qc1 QK4 Qcw QeK QfI QXV Qcp Q2M QrL Qds QbW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbWW QC8 QaE Qr6.
Theorem YgVV {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Ya6 s child rec ->Yjd s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YV5 s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcC s parent previous ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->Yvf s parent fence -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->C s -> (forall u,Yl u=Yl(YfL s parent previous) ->reached finish_body s Yef u ->YE u parent ->Ya u(strlit "kind")kind ->Ya u(strlit "child")child ->Ya u(strlit "msg")message ->mapped u ->G u ->C u ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->Yvf u parent fence ->forall p v o,(p=Yke \/p=YlQ) ->reached finish_body s p u ->evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->C v) ->C t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run.
intros Layout Before After Cs Arms.
refine(YgKp initial bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After s t child rec parent previous kind message result M Cs Stack Link Kind Fr Flow Run _).
intros u Frame At Ev Ki Ch Ms Off Size Mu Lu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YvS;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yer u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(Yjm s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
split;[exact(Arms u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok)|].
intro Eq;subst o.
exact(Yg82 head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm).
Qed.
End QbbR.
Module QbbS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcC Qb4n Qyx QFt QC8 QbWW Qat QZ QA9 Qa2 QT8 Q7x QC0 Qye Qao Qaki Qql QaE Qbm Qey QQ QUk Qzs Qi0 Quz QSB QbEC QN Qar QKH Qae Qbs QR9 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import QcC Qb4n Qyx QFt QC8 QbWW Qat QZ QA9 Qa2 QT8 Q7x QC0 Qye Qao Qaki Qql QaE Qbm Qey QQ QUk Qzs Qi0 Quz QSB QbEC QN Qar QKH Qae Qbs QR9 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcC Qb4n Qyx QFt QC8 QbWW Qat QZ QA9 Qa2 QT8 Q7x QC0 Qye Qao Qaki Qql QaE Qbm Qey QQ QUk Qzs Qi0 Quz QSB QbEC QN Qar QKH Qae Qbs QR9 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Section ReturnStorage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YgVW(a b:state 64 F)hp stop:table_heap_frame a b hp stop -> (forall k,List.In k(strlit "ws"::rollback_counter_keys) ->FLOOKUP(globals b)k=FLOOKUP(globals a)k) ->Layout a ->Layout b.
Proof.
intros Frame Keep(ws&item&Ls&Work&PW&Placed&Loc&C&SepL&Rows).
pose proof Frame as[Ptr Hb Align Span BG TG D B W].
pose proof C as((h&H&A&Cap&L&R) &KeyAway&BufAway&ptr&old&fresh&warm&Lay&Sep).
pose proof Lay as(P&Al&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in Ptr;rewrite H in Ptr;injection Ptr;auto).
assert(ptr=hp)by(unfold Yn in Ptr;rewrite P in Ptr;injection Ptr;auto).
subst h ptr.
exists ws,item,Ls;split;[exact Work|split;[exact PW|split]].
- apply(Yhn a b ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros;apply W;lia.
- split;[exact Loc|split].
2:{ split;[exact SepL|].
exact(Yxr a b hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Ls Rows Frame(fun k I=>Keep k(or_intror I))Before After). }
split.
+exists stop;refine(conj Hb(conj Align(conj(proj2 Span)(conj L _)))).
refine(YiR a b hp stop ws item R(proj1 Span)_ D B _).
*apply Keep;now left.
*intros c len q Seg Fit;apply W.
pose proof(YlB a hp ws item L R c len Seg)as(_&_&End).
unfold YA in Fit;lia.
+split;[exact KeyAway|split;[exact BufAway|]].
exists stop,old,fresh,warm;split;[|exact Sep].
refine(YrP a b bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Hb Align Span BG TG D B _).
intros q Cell;apply W;exact(YtT a bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay q Cell).
Qed.
Lemma YgVX(s t:state 64 F)ev rec:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(Ypv,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Fr Ix Zero Run Ls.
destruct(YfRC s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YgVW s t hp top _ _ Ls).
2:{ intros k I;refine(YbP k _(YbL k 8)Ypv _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
constructor;[exact Ptr|exact Hst|exact Al|exact Span|exact BG|exact TG|exact D|exact B|].
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydeg s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply YqX;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUs s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Yddx s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem YgVY(s t:state 64 F)p ev rec r: (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->Layout s ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Layout t.
Proof.
intros Q M Fr Ix Zero Inv Run Flow.
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YgVX s u ev rec M Fr Ix Zero SetData Inv)as GU.
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1(Yz6 p)u t ev rec 1 r(Ydea p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
apply(YgKj start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u t D B);[|exact Low|exact GU].
intros k I;refine(YbP k _(YbL k 8)(Yz6 p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
End ReturnStorage.
End QbbS.
Module QbbT.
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
Import QaC Qb9C Qb9G Qb8h Qi5 Qb1 QT Qa2 QU Quw QvH Qvk Qao QaE QQ QbDq QaA Qcv Qb8e QN Qar Qau Qap Qae QbA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgVZ {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L child bound account storage ret:mapped s ->w2n log+YP<=w2n tx ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Ch Fr Access Links Run.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf1m s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHd(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaD YF(Yh guestFn_rollback_child_access)s)as(k&Work).
destruct(YfQJ s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Work)as(_&Own&Keep&_&hp&o&f&Initial&Cold).
pose proof Initial as(H&_&_&_&_&_&_&_&_&_&_&Bind&_&Gr0&_).
assert(Mutable:Yf24 s t tx hp).
{ intros off r I Slot R b len a Seg Cell.
destruct(YYl off I)as(spec&Tin&_&Eq);subst off.
destruct(Ybo s tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sl) &_)).
assert(Iq:List.In q(o++f))by(apply in_or_app;right;rewrite E;apply in_elt).
assert(q=r)by(apply(Ya8 s hp hp q r(proj1(proj1 Gr0 q(in_or_app _ _ _(or_introl Iq))))(proj1 R));congruence).
subst q;apply Cold;do 3 right;exists r,b,len;auto. }
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbP key _(YbL key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Keys;exact H).
pose proof(N.le_refl(w2n hp))as Grow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf1n s t bs pl rows n bo arr tx log builder msg fence first L hp hp RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yde s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yde t hp top Ptr Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf25 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf06 t hp _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name _;apply Keys.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
End QbbT.
Module QbbU.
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
Import QbbT Qmq QcC Qyx QC8 QbWV QbWW Qat Qi5 Qb1 QHU QT Qa2 QU Qxm QC0 Qao QaG QaE QQ Qi0 Quz QbDq QaA Qab QN Qar Qap Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Storage.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YgVa(s t:state 64 F)child bound account storage ret:mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Run(ws&item&L&Work&PW&Placed&Loc&C&Gap&Rows).
pose(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaD YF(Yh guestFn_rollback_child_access)s)as(k&Debit).
destruct(YfQJ s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)as(_&Own&Keep&_).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbP key _(YbL key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
pose proof(proj1 C)as(_&_&_&_&Base&_);unfold sourceBase in Base.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;right;right;right;right;right;split;reflexivity.
+unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first _(proj1(proj2 C))(proj1(proj2(proj2 C)))Own).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(proj1 C)as(hp&H&A&Cap&Low&R).
exists hp;split;[unfold Yn;rewrite Keys;exact H|].
refine(conj A(conj Cap(conj Low(YiR s t hp hp ws item R(N.le_refl _) (Keys _)D B _)))).
intros b len a Seg;exact(Keep b len a(or_intror Seg)).
- exact(YgVZ s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L child bound account storage ret M After Rows Ch Fr Access Links Run).
Qed.
Lemma YgVb(s t:state 64 F)child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->evaluate(Yir,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXs s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Move:forall a b:state 64 F,Yl b=Yl a ->Layout a ->Layout b).
{ intros a b;apply(YjF start a b bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
apply(Move last(set_locals(locals s)last)eq_refl).
exact(YgVa en last child bound account storage ret M Name Fr(YiU s en bound child account storage eq_refl Access)Links Body(Move s en eq_refl L)).
Qed.
Lemma YgVc(s t:state 64 F)ev:mapped s ->YE s ev ->YH ev ->evaluate(YoL,s)=(None,t) ->Layout s ->Layout t.
Proof.
intros M Ev Fr Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YgKj start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t D B).
- intros k I;refine(YbP k _(YbL k 8)YoL _ s t _(proj1 M)Run).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
- intros a Bound;apply(YNn s t ev None(proj1 M)Ev Run).
intros i I;apply YqX;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia].
Qed.
End Storage.
End QbbU.
Module QbbV.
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
Import QC8 QbbS QbbU Qat Qi5 Qb1 QZ QA9 QVa QU QC0 Qaa Qao QaG QbI Qql QaE Qn2 QQ Quz QaA QN Qap QUV QcI QR9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Theorem YgVd {F}(start s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yj u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->C u ->evaluate(Yke,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->C t.
Proof.
intros builder C BL LT Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Cu Run Flow.
assert(Valid:Yy8 u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaD YF Yir u)as(k&W).
destruct(Yf5w s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydec a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf5e a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YNn a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfp u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u bound x Mem Dom Be Ra)(conj(Yid s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgVb start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT u a child bound x y M Name Fc Ru(Yoq s u child msg Mem Links)Roll Cu)as Ca.
pose proof(YgVc start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT a c parent Ma Act Fr Account Ca)as Cc.
exact(YgVY start bs pl rows n bo arr tx log buf address msg fence first lo kb BL LT c t YA1 parent previous r(or_introl eq_refl)Mc Fr Ic FC Cc End Flow).
Qed.
End QbbV.
Module QbbW.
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
Import QbOW Q95 QU Ql8 Qnn Qao QfI Qql QUA QQ Qi0 QRs QBW QXV Q85 QeK QN QbAN Q84 QPw.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YgVe {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcC u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->forall hp old fresh warm,YYf u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->evaluate(Ydl,u)=(None,t) ->forall q, (YfyT bs tx msg((old++fresh)++warm)parent fence q \/ (w2n q+8<=w2n hp/\forall b len,YcK u parent b len ->w2n q+8<=w2n b \/w2n b+len<=w2n q)) ->memory t q=memory u q.
Proof.
intros C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Run q Q.
set(Extra:=fun a:word 64=>w2n a+8<=w2n hp/\forall b len,YcK u parent b len ->w2n a+8<=w2n b \/w2n b+len<=w2n a).
set(R:=fun a=>YfyT bs tx msg((old++fresh)++warm)parent fence a \/Extra a).
assert(Sites:Yje u parent R/\Yvy u R).
{ refine(YfyW u child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Gap Ch I Logs Floor hp old fresh warm L Extra R(fun _ H=>H) (fun _ H=>proj1 H)_ _).
- intros l data cap Slot Data Cap Fit Low a(_&Away).
apply(Away data(8*cap));right;exists l,cap;auto 8.
- intros b len Seg a(_&Away);apply(Away b len);now left. }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
pose proof(Yf68 u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[[B|B]|[B _]];[exact(Yf6G u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia|now left]. }
assert(Away:forall a,R a ->YBX parent a/\a<>(parent+n2w 96)%w).
{ intros a[[[Read| ->]|Low]|[Low _]].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all:change(w2n hp<=scratchStart)in Limit;split;[intros i J;apply YqX;[exact Fr|cbn in J;intuition lia|lia]|apply YqX;[exact Fr|lia|lia]]. }
exact(Yf6c u t parent child hp R M Fr Gap(proj1(proj1 I))Ch Ptr Limit Band(or_introl(or_introl(or_intror eq_refl)))Away(proj1 Sites)(proj2 Sites)Run q Q).
Qed.
End QbbW.
Module QbbX.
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
Import QaC QcC Qjn Qhb QbSv Qyx QbOJ QbNy QC8 Q95 QbbW Qat QZ Qa2 QU Ql8 QPQ QvH Qvk Qnn Qao QfI Qql QaE Qm4 Qey QQ QXV Qb0 QeK Qbi QaL QN Qar Qau QbAE Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaC QcC Qjn Qhb QbSv Qyx QbOJ QbNy QC8 Q95 QbbW Qat QZ Qa2 QU Ql8 QPQ QvH Qvk Qnn Qao QfI Qql QaE Qm4 Qey QQ QXV Qb0 QeK Qbi QaL QN Qar Qau QbAE Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YgVf {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L:YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->YgV s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->w2n log+YP<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,YgCe bs tx msg log(L++(old++fresh)++warm)a ->memory t a=memory s a) ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Rows Lay After Dom Byt Counters Bs Ts Keep Pt At Span.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
assert(Row:forall r,List.In r(L++(old++fresh)++warm) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg Cell;apply Keep;left;right;right;right;exists r,b,len;auto. }
assert(Layt:YgV t bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YrP s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt At Span Bs Ts Dom Byt).
intros a[B|[T|[M|(r&b&len&I&Seg&Cell)]]].
- apply Keep;left;now left.
- apply Keep;left;right;now left.
- apply Keep;left;right;right;now left.
- exact(Row r(in_or_app _ _ _(or_intror I))b len a Seg Cell). }
assert(Keys:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ts";strlit "bs"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply Counters;cbn;tauto]. }
apply(Yf1y s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm L Rows Lay Layt(proj1 Span)After Dom Byt Keys).
- intros a Cell;apply Keep;left;right;now left.
- intros a Cell;apply Keep;now right.
- intros _;split.
2:{ intros r I;apply(Row r);apply in_app_or in I;apply in_or_app;destruct I as[I|I];[now left|right;apply in_or_app;left;apply in_or_app;now right]. }
assert(Gt:Ydc t stop(YS bs pl rows n bo arr tx log builder fence first)(L++(old++fresh)++warm)).
{ apply(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byt).
intros r b len x I Seg Cell;exact(Row r I b len x Seg Cell). }
intros hq o2 f2 w2 Lay2.
pose proof Layt as(_&_&_&_&_&_&_&_&_&_&Bl&Tl&Wl&_).
pose proof Lay2 as(Hq2&_&_&_&_&_&_&_&_&_&Bo&To&Wo&Gr2&_).
pose proof(Yde t stop hq Pt Hq2)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybj t stop x)by(intros x I;exact(proj1(proj1 Gt x(in_or_app _ _ _(or_intror I))))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybj t stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yy3 t bs _ stop stop o2 old Bo Bl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yy3 t tx _ stop stop f2 fresh To Tl);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yy3 t msg _ stop stop w2 warm Wo Wl);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2;exact(conj Gt Ne).
Qed.
Definition YgVg {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:=exists ws item L,Ya5 start ws/\w2n pl+64<=w2n ws/\ Ych s ws bs/\Yk9 pl bs msg item/\ YbQ s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yhe bs pl bo tx log msg fence L item/\ YbK s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L/\ Yau(YcK s parent)item/\ (forall r,List.In r L ->Yau(YcK s parent)r).
Theorem YgVh {F}(start s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yer s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcC s parent previous ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->Yvf s parent fence ->w2n log+YP<=w2n tx ->YgVg start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(Ydl,s)=(None,t) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After(ws&item&L&Work&PW&Placed&Loc&Prefix&Gap&Rows&ItemAway&RowAway)E.
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgVe s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf66 s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbP k _(YbL k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yau(YcK s parent)r ->forall b len a,YV r b len ->YA b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YA in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
exists ws,item,L;split;[exact Work|split;[exact PW|split]].
- apply(Yhn s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia.
- split;[exact Loc|split].
2:{ split;[exact Gap|].
refine(YgVf s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
+apply Early;unfold YA in B;lia.
+apply Early;unfold YA in T;lia.
+apply LK;right;right;now left.
+apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcF s hp _ _ _ _ Rep Base Wide b len S)))).
+apply Early;unfold YA in J;lia. }
split.
+destruct Cache as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(YiR s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YA in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(YlB s hp ws item Low C0 b len(or_intror Seg))))).
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(YrP s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte LK).
Qed.
End QbbX.
Module QbbY.
Import QZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnS Qat QT FrameIterationWork Qa5 Qao Qbr QaR QaI QJ Qab QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import QFt Qb4n QaE.
Import QN Qao QJ QaP Qzw Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbs Qds QP5 QbQy Qnn Qvk QlS QbWW Qcv Qau.
Lemma switch_packet_live {F}(a b:state 64 F)parent previous bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:Yl b=Yl(YfL a parent previous) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->packet_live a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->packet_live b b parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros Eq Before After Live.
destruct(YMC a a parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live)as(L&Rows&Clear).
assert(Mem:memory b=memory a)by exact(f_equal(@memory _ _)Eq).
assert(Keep:forall k,List.In k storage_keys ->FLOOKUP(globals b)k=FLOOKUP(globals a)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Eq:globals b=globals(YfL a parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold storage_keys,YmO,rollback_counter_keys in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Keys:forall k,List.In k YmO ->FLOOKUP(globals b)k=FLOOKUP(globals a)k)by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(Post:YbK b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L).
{ pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&wm&Ptr&Al&Max&_) &_) &_).
refine(Yxr a b hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rows _ _ Before After).
- constructor;[exact Ptr|unfold Yn;rewrite Keys;[exact Ptr|cbn;tauto]|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact(f_equal(@memaddrs _ _)Eq)|exact(f_equal(@be _ _)Eq)|intros;now rewrite Mem].
- intros k I;apply Keep;right;apply in_or_app;now right. }
destruct Post as(prior& (rn&State) &Low).
exists prior;split;[exists rn,L;exact State|split;[exact Low|]].
intros hp r P R Reg.
destruct State as(_&_&_&_& (top&os&fs&wm&Lay) &_&Ext&Cv).
destruct(Cv _ Reg)as(q&J&Addr).
pose proof(proj1(proj1(proj1(Ext top os fs wm Lay))q(in_or_app _ _ _(or_introl J))))as Q.
assert(q=r)by exact(Ya8 b top hp q r Q R Addr);subst q.
intros base len c k Alloc;apply(Clear r J base len c k).
unfold YcK,YeP,Yj in*;now rewrite Mem in Alloc.
Qed.
End QbbY.
Module QbbZ.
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
Import Qjn Qhb QbOJ QC8 Qat QvH Qnn Qao Qau.
Open Scope N_scope.
Import QbbX QbOS QbbP QbQy Qb4h Qcv.
Lemma YgVi {F}(start s:state 64 F)parent bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo -> (forall ws item,Ych s ws bs ->Yk9 pl bs msg item ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yau(YcK s parent)item) ->YgVg start s parent bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder(ws&item&L&Work&PW&Pl&Loc&C&Gap&prior& (rn&State) &Floor) (other&Live&_&Clear)Sep.
destruct(YfyH s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior other(ex_intro _ rn(ex_intro _ L State))Live)as(small&Meet&Spec).
assert(Low:YS2 lo small)by(intros p R;exact(Floor p(proj1(proj1(Spec p)R)))).
destruct(YgVQ s bs pl rows n bo arr tx log address builder msg fence first lo small Meet Low)as(L' &Rows&Only).
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(ExtY top os fs wm Layout)))as Each.
exists ws,item,L';refine(conj Work(conj PW(conj Pl(conj Loc(conj C(conj _(conj Rows(conj(Sep ws item Pl Loc C)_)))))))).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
destruct State as(_&_&_&_&_&_&Ext&Cv).
destruct(Cv _(proj1(proj1(Spec _)(Only r I))))as(q&J&Eq).
pose proof(proj1(proj1(proj1(Ext top os fs wm Layout))q(in_or_app _ _ _(or_introl J))))as Q.
pose proof(proj1(Each r(in_or_app _ _ _(or_introl I))))as R.
assert(q=r)by exact(Ya8 s top top q r Q R Eq);subst q.
apply(Gap b len c k);[do 7 right;exists r;auto|exact S].
- intros r I;exact(Clear top r(proj1 Layout)(proj1(Each r(in_or_app _ _ _(or_introl I)))) (proj2(proj1(Spec _)(Only r I)))).
Qed.
End QbbZ.
Module Qbba.
Import QC0 Qab QU QaG QJ Qzs.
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
Import QN Qao QQ QaP Qql QbI Qzw Qat QbOW QZ QT Q95 QbRh QP5 Qc1 Qcw QeK QfI QXV Qcp Q2M.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbWW QC8 QaE Qr6 Ql8 QbRd QbbR QbbV QbbS QJN Qye Q84 QA9 QbbX Qnn QbbY QbbZ QbQy Qau Qhb QbOJ Qjn.
Section Child.
Context {F:Type}(initial head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=fun a=>storage_layout initial a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Definition YgVj(s:state 64 F):Prop:=forall child rec parent previous kind message,Ya6 s child rec ->Yjd s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YH parent ->Ykp s bs tx msg fence first parent ->forall u,Yl u=Yl(YfL s parent previous) ->reached finish_body s Ydl u ->YE u parent ->Ya u(strlit "child")child ->mapped u ->G u ->C u ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->Yvf u parent fence ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->forall c,evaluate(Ydl,u)=(None,c) ->forall ws item,Ych u ws bs ->Yk9 pl bs msg item ->YbQ u ws item kb bs pl rows n bo arr tx log builder msg fence first -> ~Yau(YcK u parent)item ->C c.
Theorem YgVk(s t:state 64 F)result:mapped s ->G s ->C s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yg7s bs pl rows n bo arr tx log buf msg fence first s -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) -> (forall rec parent,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->memory s rec=panSem.Word parent ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)) ->YgVj s ->C t.
Proof.
intros M Gs Cs BL LT Pl Bo(Joint&child&rec&parent&previous&kind&message&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog)Flow Run Live Merge.
refine(YgVV head s t child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop initial address kb M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo Chain Pk Logs Floor Flow Run BL LT Cs _).
intros u Frame At Ev Ki Ch Ms Mu Gu Lu Iu Bu Cu Pu Fu p v o Which Site Arm Ok.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YgVd initial s u v child parent previous o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb BL LT Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu Zero ltac:(now rewrite Mem,Dom,Byte)Lu Arm Ok).
- unfold YlQ in Arm,Site.
destruct(Yqs Ydl YuQ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&End).
pose proof(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)as LogsU.
assert(Lc:C c).
{ destruct(classic(C c))as[Done|Bad];[exact Done|].
pose proof(switch_packet_live s u parent previous bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Frame BL LT(Live rec parent(proj1(proj2 Stack)) (proj1 Link)))as Safe.
assert(Layout:YgVg initial u parent bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
{ refine(YgVi initial u parent bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Lu Safe _).
intros ws item Placed Loc Prefix;apply NNPP;intro Conflict;apply Bad.
exact(Merge child rec parent previous kind message Stack Link Kind Above Fr Rlog u Frame(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Ev Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ ws item Placed Loc Prefix Conflict). }
exact(YgVh initial u c child parent previous bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Mu Fr Above Ch Iu Cu Pu LogsU Fu LT Layout Succ). }
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu LogsU Fu)as Sites.
destruct(YfyU head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YBe;cbn;tauto);exact Zero).
exact(YgVY initial bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb BL LT c v YuQ parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Ic ZeroC Lc End Ok).
Qed.
End Child.
End Qbba.
Module Qbbb.
Import Qcp Qaj QbR QbR0 Q2i Qb99 Qb4m Qb8i Qb3.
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
Import QN QQ Qzw Qat QT Qcw.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaQ QbRd QcM QZ Qt4 QoD QaE Qab QJ QAm QcK QgB FrameIterationWork QdQ Quv Qn6 Qb9 QU Qge Ql3.
Import QbRs QC8 QbWV QbbP QbbQ Qbba Qnf QbRx QnS QJN Qb1 Qc1 QzM QaP Qn2 QaC QbWX.
Section StorageFinish.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start(F:=F).
Let Layout:= (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Definition YgVl(x:state 64 F):Prop:=forall child rec parent previous kind message rest,YaI x child rec((parent,previous)::rest) ->Yjd x rec parent previous kind message ->kind<>n2w 2 ->Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykp x bs tx msg fence first parent.
Definition YgVm(x y:state 64 F):Prop:=forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq x Yf8 ep ->evaluate(Yf8,ep)=(None,y) ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en ->mapped en ->G en ->Layout en ->YkO x en -> ((exists rv,result=panSem.Return rv/\Yl y=Yl z) \/ (exists exn,result=Exception(strlit "EvmErr")exn/\exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u)) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->Layout z \/ (YgVl x/\ (forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yj en ptr 16=panSem.Word(n2w 2) ->Layout z) /\ (Yg7s bs pl rows n bo arr tx log buf msg fence first en -> (exists child rec parent prev rest,YaI x child rec((parent,prev)::rest) /\YgKr x parent msg) ->YgVj start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb en)).
Theorem YgVn(x y:state 64 F):mapped x ->G x ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybq,x)=(None,y) ->~Ya y(strlit "go")(n2w 0) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (exists pre,Yl x=Yl(dec_clock pre) /\clock x<=clock pre/\ YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\ YbX start pre/\ Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)) ->Ycp y ->Layout x ->YgVm x y ->Layout y.
Proof.
intros M Gx Lx Fit Before After Low Addr Done Run Go Pl Bo(pre&X&Cut&Sep&Buffer&Joint)Stack Cx Child.
destruct(YetV x y Done Run)as(ep&_&Epi& [(Stop&_)|(Test&At&Arm)]);[contradiction|].
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YgVT start x ep bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb M Low Before After Addr Epi High Pass Pres Cx)as(Ce&ws&item&Old&New&Loc).
pose proof(YI _ _ _ _ Epi M)as Me.
destruct(Yg8T ep y Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact Me).
pose proof(Yps x ep en High(Ynk ep en Same))as Hentry.
assert(Move:forall a b:state 64 F,Yl b=Yl a ->Layout a ->Layout b).
{ intros a b;apply(YjF start a b bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After). }
assert(Cen:Layout en)by exact(Move ep en Same Ce).
assert(Body:forall result, ((exists rv,result=panSem.Return rv/\Yl y=Yl z) \/ (exists exn,result=Exception(strlit "EvmErr")exn/\exists h u,Yl h=Yl z/\ evaluate(YxA,h)=(None,u) /\Yl y=Yl u)) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->Layout z).
{ intros result Flow Eval.
destruct(Child ep en z result Epi Test At Arm Same Visit Men Gen Cen Hentry Flow Eval)as[Direct|(Fields&Create&Msg)];[exact Direct|].
pose proof(YtZ start pre x X Cut Buffer)as Bank.
destruct(YAR start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
assert(Saved:Yg7v bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)).
{ split;[exact(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields child rec parent prev kind message rest Chain Link Kind)as(L&O&R).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(YAO x ep en bs tx msg Replay(YzK ep en bs tx msg Same))as Ext.
pose proof(Yqa en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfa x ep en bs tx msg fence first Pres(Ya3 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf0L x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg7t bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf1g x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct(Yg7y bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(YerH x ep en log Same Pass)Seed(Yg7w bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Saved))as[(Entry&Back)|(ptr&Cur&Tag)];[|exact(Create ptr Cur Tag)].
refine(YgVk start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb en z result Men Gen Cen Before After Pl Bo Entry _ Eval _ _).
3:{ intros child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ w q Place Where Prefix Conflict.
pose proof(proj1(proj2 St))as Cur.
destruct(Back rec parent Cur(proj1 Link))as((kid&prev&rest&Chain) &Preserved).
assert(BeforeMsg:w2n bs<=w2n msg).
{ pose proof Prefix as(_&_&_&hp&os&fs&wm& (_&_&_&BT&TF&FM&_) &_);lia. }
assert(Bad:YgKr x parent msg).
{ exact(YgKs x ep en u parent previous bs tx msg fence first pl ws item Same Frame Old New Loc BeforeMsg Rlog Cu(fun b len A=>proj1(Preserved b len A))w q(proj1 Prefix)Conflict). }
exact(Msg Entry(ex_intro _ kid(ex_intro _ rec(ex_intro _ parent(ex_intro _ prev(ex_intro _ rest(conj Chain Bad))))))child rec parent previous kind message St Link Kind Above Fr Rlog u Frame Site Act Ch Mu Gu Lu Iu Bu Cu Pu Fu LogsU c Succ w q Place Where Prefix Conflict). }
2:{ intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child&prev&rest&Chain) &Preserved).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(Yg5R x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same(YerH x ep en log Same Pass)Preserved(All child rec _ Chain parent prev(or_introl eq_refl))). }
destruct Flow as[(v&E&_)|(v&E&_)];[left|right];exists v;exact E. }
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&H&Catch&U)].
- exact(Move z y Frame(Body _(or_introl(ex_intro _ rv(conj eq_refl Frame)))Return)).
- pose proof(Body _(or_intror(ex_intro _ exn(conj eq_refl(ex_intro _ h(ex_intro _ u(conj H(conj Catch U)))))))Throw)as Cz.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YI _ _ _ _ Throw Men)).
apply(Move u y U).
refine(YgVU start h u bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Mh _ Catch(Move z h H Cz)).
destruct Stack as(ev&rec&Fr&Lo&Gap&St).
exists ev,rec;refine(conj Fr(conj Lo(conj Gap _))).
apply(YiC y u ev rec);[|exact St].
change(Yx(Yl u)=Yx(Yl y));now rewrite U.
Qed.
End StorageFinish.
End Qbbb.
Module QXe.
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
Import QJN Qt4 Qbbb QcM Qb1 QZ Qge Qc1 Qaa Qao Qam QbR QaG QaP Qh3 Qab QN Qjy QzM Qad QLn QbWm.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YgVo {F}(x:state 64 F)bs tx msg fence first parent rec:Prop:=Ybi x parent msg/\holds(suspended_output parent rec)(memory x) /\ Ykp x bs tx msg fence first parent.
  Definition Ysr {F}(s en:state 64 F)child rec parent prev kind message rest:Prop:=YaI s child rec((parent,prev)::rest) /\Yjd s rec parent prev kind message/\ kind<>n2w 0/\YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\ w2n child+280<=w2n prev/\YH parent/\w2n prev+104<=w2n parent/\ YE en child/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ Yjd en rec parent prev kind message.
Lemma Y0n {F}(start x ep s:state 64 F):YbX start x ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl s=Yl ep ->YkO x s ->exists child rec parent prev kind message rest,Ysr x s child rec parent prev kind message rest.
Proof.
intros(child&rec&tail&root&stack&Ex&N&Ch&Launch&Pk&ActiveBuf&fp&Fm&Buf)Test Same Protection.
pose proof Protection as(Hi&Keys&_).
pose proof Ex as((Act&Cur& (ew&Empty) &Pl) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&_)).
unfold YE in Act,Act1;rewrite Act in Act1;injection Act1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
assert(Keys4:forall k,List.In k[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals s)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(Cs:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Ce:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(change(FLOOKUP(globals(Yl ep))(strlit "cur_cont")=Some(ValWord rec));rewrite<-Same;exact Cs).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_&End&_);lia).
assert(R:forall i,i<=104 ->Yj s rec i=Yj x rec i).
{ intros i L;unfold Yj;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia. }
assert(Nz:Yj x rec 16<>panSem.Word(n2w 0)).
{ unfold YlE in Test;cbn[eval]in Test.
destruct(eval ep(Ybb(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(Ym0 _ _ _ _(YdJ ep _ rec 16 Ce)L)as E.
change(Yj(Yl ep)rec 16=panSem.Word tag)in E;rewrite<-Same in E.
change(Yj s rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as<-;discriminate Test. }
destruct(Yg6h x root stack child rec tail N Ch Pk Nz)as(parent&prev&kind&message&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Bank).
exists child,rec,parent,prev,kind,message,rest.
refine(conj(conj Act(conj Cur Ch))(conj Link(conj Nk(conj Fc(conj Rlo(conj Ord(conj Gap(conj Fp(conj Gp _))))))))).
split;[unfold YE;rewrite Keys by(cbn;tauto);exact Act|split;[exact Cs|]].
unfold Yjd;rewrite !R by lia;rewrite Hi by exact Rlo;exact Link.
Qed.
Lemma YgVp {F}(s x en:state 64 F)child rec parent prev kind message rest:Yl x=Yl s ->Ysr x en child rec parent prev kind message rest ->Ysr s en child rec parent prev kind message rest.
Proof.
intros Frame((Ev&Cur&Chain) &Link&More).
pose proof(f_equal(@memory _ _)Frame:memory x=memory s)as Mem.
rewrite(f_equal(@globals _ _)Frame:globals x=globals s)in Ev,Cur.
split;[exact(conj Ev(conj Cur(YhJ x s _ _ _(eq_sym Mem)Chain)))|].
unfold Yjd,Yj in Link;rewrite Mem in Link;exact(conj Link More).
Qed.
Lemma YgVq(s x en:state 64 HostMemory.HostMemory)parent tx msg bs:Yl x=Yl s ->YH parent ->YkO x en ->YfV s en tx msg ->Yy7 s parent msg bs ->Yy7 en parent msg bs.
Proof.
intros Frame(Low&Roof&_) (High&_) (Root&_) (pm&addr&Slot&Field&Key&Where).
assert(Keep:forall p,w2n parent<=w2n p ->memory en p=memory s p).
{ intros p P;rewrite High;[exact(f_equal(fun z=>memory z p)Frame)|change(w2n Yy)with scratchStart;lia]. }
exists pm,addr;split;[|split;[|exact(conj Key Where)]].
- unfold Yj;rewrite Keep;[exact Slot|].
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia.
- destruct Where as[->|Top];[now rewrite Root|].
unfold Yj;rewrite Keep by lia;exact Field.
Qed.
End QXe.
Module Qbbc.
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
Import QbY4 Q95 QH4 QZ QbAY QbAV QU QDs QD2 Q8Z Ql8 Qaa Qao QfI Qql QUA QQ Q3E QRs QBW Qwk QgR QXV Qbv Q4Y QeK QN QbAN QPw Qba Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Theorem YgVr {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcC u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->evaluate(Ydl,u)=(None,t) ->forall a,Y7k parent a ->memory t a=memory u a.
Proof.
intros C In Pk Mu Fr Above Ch I Logs Floor Run.
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/Y7k parent a).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n parent+112 \/w2n parent+280<=w2n a).
{ intros a[->|[->|Hi]];try rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->w2n parent<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->YBX parent a/\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros i J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Log:Yje u parent P).
{ destruct(Logs u eq_refl hp old fresh warm L)as(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A[(i&J& ->)|Span];specialize(High _ A).
- cbn in J;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:Yvy u P).
{ pose proof(Yf7p u parent previous(Yfg u parent previous Pk))as Own0.
destruct Pk as(tab&kk&nn&oo&cc&sz&st&Htab&_).
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
assert(D0:QbAY.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf7h u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf7i u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfQD u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A.
exact(YfGJ u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yf7Y u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf7T u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:YnC en tab keys nodes ord cap size stride).
{ refine(YWn u en tab keys nodes ord cap size stride R(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a A;specialize(High _ A).
destruct Order as(Floor0&O&N&Kt&Tab).
split;[change(w2n Yy)with scratchStart;lia|unfold YGh,YtY;lia]. }
intros a W.
exact(Yf6c u t parent child hp P Mu Fr Above(proj1(proj1 I))Ch Ptr Limit(fun p H=>or_intror(High p H)) (or_introl eq_refl)Away Log Union Run a(or_intror W)).
Qed.
End Qbbc.
Module Qbbd.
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
Import QeR QbY4 QgT QZ QT QA9 QT8 QC0 Qye Qao Qaki QmB Qs8 QaG Qql QaU QaY QQ QUk QWP Qzs QadJ Qef Quz QSB Qto Qcp QJ QbEC Qmn QN QR9 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgVs ev a:YH ev ->Y7k ev a ->w2n ev<=w2n a/\(forall i,i<=232 ->i<>112 ->a<>(ev+n2w i)%w).
Proof.
intros Fr Where.
assert(Offset:w2n a=w2n ev+112 \/w2n ev+280<=w2n a).
{ destruct Where as[->|Hi];[left;apply frame_offset;[exact Fr|lia]|now right]. }
split;[lia|intros i I Ne Eq;apply(f_equal w2n)in Eq;rewrite(frame_offset ev i Fr ltac:(lia))in Eq;lia].
Qed.
Lemma YgVt {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YE s ev ->Yg1 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall a,Y7k ev a ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
intros a Watch;destruct(YgVs ev a Fr Watch)as(Above&Off).
assert(Free:YdBJ ev a)by(intros i I;apply Off;cbn in I;lia).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;lia|apply Free;cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBO s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YgVu {F}(s t:state 64 F)args ev rec r:mapped s ->YH ev ->Ya6 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,Y7k ev a ->memory t a=memory s a.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEa s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YgVt en z ev _ M Fr Ev Stack Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YgVt en z ev _ M Fr Ev Stack Width Body eq_refl).
Qed.
Lemma YgVv {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(Ypv,s)=(None,t) ->forall a,Y7k ev a ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRC s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros a Watch;destruct(YgVs ev a Fr Watch)as(Above&Off).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydeg s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Off;cbn in J;lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUs s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Yddx s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.
Theorem YgVw {F}(s t:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,Y7k ev a ->memory t a=memory s a.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
intros a W;rewrite<-(YgVv s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData a W).
destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZL 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZL 1],u)=(r,t))in Push];eapply(YgVu u t _ ev rec r Mu Fr(proj1 Iu));eassumption.
Qed.
End Qbbd.
Module Qbbe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QLn QbXH Qat QZ QA9 QT8 Q7x QC0 Qye Qao Qaki Qql Qbm QQ QUk Qzs Qi0 Quz QSB QbEC QaL QN QKH Qae QR9 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Records.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>Yam s bs pl rows n bo arr tx log builder msg fence first.
Definition record_room(s:state 64 F):Prop:=exists hp,Yn s hp/\w2n hp<=scratchStart/\ w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp.
End Records.
Section Low.
Context {F:Type}(tx msg:word 64).
Lemma YgVx(s t:state 64 F):record_room tx msg s ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->YfV s t tx msg/\record_room tx msg t.
Proof.
intros(hp&H&Max&Msg&Tx)D B K W.
assert(P:Yn t hp)by(unfold Yn;rewrite K;exact H).
split;[|exists hp;auto].
refine(YgMS s t tx msg hp hp H P(N.le_refl _)D B _).
intros p I;apply W.
exact(N.le_trans _ _ _(YgMR s tx msg hp H ltac:(lia)ltac:(lia)p I)Max).
Qed.
End Low.
Section Result.
Context {F:Type}(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let Tables:=fun s:state 64 F=>Yam s bs pl rows n bo arr tx log builder msg fence first.
Lemma YgVy(s:state 64 F):Tables s ->record_room tx msg s.
Proof.
intros(hp&o&f&w&H&_&Max&_&T&Fm&L&A&_).
exists hp;split;[exact H|split;[exact Max|split;lia]].
Qed.
Lemma YgVz(s t:state 64 F)ev rec:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(Ypv,s)=(None,t) ->YfV s t tx msg.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRC s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj2 Ix)))as(h&o&f&w&H&_&Max&_&T&Fm&L&A&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
refine(YgMS s t tx msg hp top Ptr Hst(proj1 Span)D B _).
intros a WordAt.
pose proof(YgMR s tx msg hp Ptr ltac:(lia)ltac:(lia)a WordAt)as Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydeg s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply YqX;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUs s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Yddx s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem YgW0(s t:state 64 F)p ev rec r: (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YfV s t tx msg/\record_room tx msg t.
Proof.
intros Q M Fr Ix Zero Run Flow.
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YgVz s u ev rec M Fr Ix Zero SetData)as GU.
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1(Yz6 p)u t ev rec 1 r(Ydea p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
destruct(YgVx tx msg u t(YgVy u(proj1(proj1(proj2 Iu))))D B ltac:(apply Keys;cbn;tauto)Low)as(K&R).
exact(conj(Yhg s u t tx msg GU K)R).
Qed.
End Result.
End Qbbe.
Module Qbbf.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QLn QbXH QbOW Qat Qi5 Qb1 QT Qa2 QU Ql8 Qaa Qao Qql QUA Qey QQ QbDq QRs QBW QaA Q85 Qcv Qaz5 QaL QN Qar Qap QaT QbAN Q84 QbAE QPw Qae QbA Qa0.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
  Lemma YgW1 {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns:YHg s bs tx msg fence first hp old fresh warm owns ->forall p,record_word s tx msg p ->YiD bs tx msg(old++fresh)p.
Proof.
intros(H&Al&Lim&BT&Th&Fm&Msg&Top&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)p[->|(spec&Kind& [->|(h&r&b&len&Ptr&Slot&Tr&Seg&Cell)])].
- right;right;left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- right;left;unfold YA;destruct Kind as[->| ->];cbn[record_offset];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- assert(Member:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn[tx_rows List.In];tauto).
destruct(Ybo _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
assert(I:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read.
rewrite Slot in Read;injection Read as Same.
pose proof(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(Ya8 s h hp r q(proj1 Tr)Ready Same)as Id;subst q.
right;right;right;exists r,b,len;auto.
Qed.
Lemma YgW2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage ret:mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->Yam s bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return ret),t) ->YfV s t tx msg.
Proof.
intros M Ch Fr Access Links Tables Run.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
destruct(YaD YF(Yh guestFn_rollback_child_access)s)as(k&Debit).
destruct(YfQJ s t bs tx msg fence first O child bound account storage ret k M Ch Fr Access Links Tables BsR TxR MsgR Run Debit)as(_&_&_&_&hp&o&f&Initial&Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Ptr:Yn t hp).
{ assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbP key _(YbL key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
unfold Yn;rewrite Keys;exact(proj1 Initial). }
refine(YgMS s t tx msg hp hp(proj1 Initial)Ptr(N.le_refl _)D B _).
intros p W;apply Cold;exact(YgW1 s bs tx msg fence first hp o f _ O Initial p W).
Qed.
Theorem YgW3 {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yer s parent previous bs pl rows n bo arr tx log builder msg fence first -> (forall hp old fresh warm,YYf s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfyT bs tx msg((old++fresh)++warm)parent fence in Yje s parent P/\Yvy s P) ->evaluate(Ydl,s)=(None,t) ->YfV s t tx msg.
Proof.
intros builder M Fr Gap Ch(Stack&Handles)Sites E.
destruct(YBT s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf66 s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf68 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=YfyT bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf6G s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YBX parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf6c s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
refine(YgMS s t tx msg hp top Ptr P(proj1 Span)D B _).
intros p W;apply All;left;left;left.
pose proof(YgW1 s bs tx msg fence first hp old fresh warm(YS bs pl rows n bo arr tx log builder fence first)Layout p W)as Cell.
destruct Cell as[X|[X|[X|(r&b&len&I&Seg&C)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;split;[apply in_or_app;now left|auto].
Qed.
End Qbbf.
Module Qbbg.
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
Import QbY4 Qbbd QLn Qbbe Qbbf Qat Qi5 Qb1 QHU QZ QT QA9 QVa QU Qxm QC0 Qaa Qao QaG QbI Qql Qn2 QQ Qi0 Quz QaA Q2Z QaL QN Qap QUV QcI QR9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Lemma YgW4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->evaluate(Yir,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YfV s t tx msg.
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXs s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
refine(Yhg s en(set_locals(locals s)last)tx msg(YgP s en tx msg eq_refl)_).
refine(Yhg en last(set_locals(locals s)last)tx msg _(YgP last(set_locals(locals s)last)tx msg eq_refl)).
exact(YgW2 en last bs pl rows n bo arr tx log builder msg fence first child bound account storage ret M Name Fr(YiU s en bound child account storage eq_refl Access)Links(YS9 s en _ _ _ _ _ _ _ _ _ _ _ _ L eq_refl eq_refl eq_refl)Body).
Qed.
Theorem YgW5 {F}(s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yj u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yke,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YfV u t tx msg/\record_room tx msg t/\ (forall p,Y7k parent p ->memory t p=memory u p).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Zero View Run Flow.
assert(Valid:Yy8 u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaD YF Yir u)as(k&W).
destruct(Yf5w s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydec a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf5e a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YNn a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfp u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u bound x Mem Dom Be Ra)(conj(Yid s u bound y Mem Dom Be Rb)Sep)))))). }
pose proof(YgW4 u a bs pl rows n bo arr tx log builder msg fence first child bound x y M Name Fc Ru(Yoq s u child msg Mem Links)Roll(proj1(proj1(proj2 Active))))as Ka.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
assert(Kc:YfV a c tx msg).
{ refine(proj1(YgVx tx msg a c(YgVy bs pl rows n bo arr tx log builder msg fence first a(proj1(proj1(proj2 Ia))))D B(Y9I a c None _(proj1 Ma)Account)_)).
intros p L;apply(YNn a c parent None(proj1 Ma)Act Account).
intros i I;apply YqX;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
destruct(YgW0 bs pl rows n bo arr tx log builder msg fence first c t YA1 parent previous r(or_introl eq_refl)Mc Fr Ic FC End Flow)as(Kt&Room).
refine(conj(Yhg u a t tx msg Ka(Yhg a c t tx msg Kc Kt))(conj Room _)).
intros p Watch;destruct(YgVs parent p Fr Watch)as(Above&Off).
rewrite(YgVw c t YA1 parent previous r bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC End Flow p Watch).
rewrite(YNn a c parent None(proj1 Ma)Act Account p).
- rewrite High;[now rewrite Mem|pose proof(proj1 Fr);lia].
- intros i I;apply Off;unfold accounting_slots in I;cbn in I;lia.
Qed.
End Qbbg.
Module Qbbh.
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
Import QbY4 Qbbd QLn Qbbe QbWW QA9 Qag Qa2 QU Qcl Qr6 Qye Ql8 Qaa Qao Qcd Qbz QaG QKU QQ Qzs Quz QJ QN QBl QSd Qco QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Context {F:Type}(base:state 64 F)(tx msg parent:word 64).
Let Good:=fun s=>YfV base s tx msg/\record_room tx msg s/\ (forall p,Y7k parent p ->memory s p=memory base p).
Lemma YgW6(s t:state 64 F):memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall p,w2n p+8<=scratchStart ->memory t p=memory s p) -> (forall p,Y7k parent p ->memory t p=memory s p) ->Good s ->Good t.
Proof.
intros D B K W High(Known&Room&Old).
destruct(YgVx tx msg s t Room D B(K _(or_intror(or_introl eq_refl)))W)as(Step&New).
refine(conj(Yhg base s t tx msg Known Step)(conj New _)).
intros p Wp;rewrite(High p Wp);exact(Old p Wp).
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ys8)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yjx)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgW7(s t:state 64 F):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->YxJ s scratchStart(w2n parent) ->evaluate(Ys8,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yddk s t scratchStart(w2n parent)(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply YgW6;[exact Dom|exact Be|exact Keys|intros;apply K;now left| |exact Gi].
intros p W;apply K;right;exact(proj1(YgVs parent p Fr W)).
Qed.
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgW8(s t:state 64 F)r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(Yjx,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
eapply YgW6;[exact Dom|exact Be|exact Keys|intros;apply HK;lia| |exact Gi].
intros p[->|Hi];apply HK;[rewrite Off by lia;lia|lia].
Qed.
Lemma YgW9 root(start s t:state 64 F)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yef s ->YH parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=Yke \/p=YlQ) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxJ u scratchStart(w2n parent))) ->evaluate(Yjz,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yjz in Run;apply(Yawy _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->YxJ u scratchStart(w2n parent))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yke u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlQ u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(YgW7 u t Fr(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Yni Ys8 ltac:(unfold Ym5;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem YgWA root(start s t:state 64 F)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yef s ->YH parent ->YE s parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=Yke \/p=YlQ) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxJ u scratchStart(w2n parent))) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yef,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YgW9 root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq Yjz Yjx,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yjz,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YE u parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgW8 u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbbh.
Module Qbbi.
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
Import QbY4 Qbbc Qbbd Qcl QaG QLn Qbbg QbRg Qzw QbRd Qbbh Qbbe Qbbf QbOW Q95 QbW Qat QZ QT QA9 QC0 Qcw Qye Ql8 QfI QbI Qql QQ QK4 QbRh QP5 Qzs QXV QrL QeK QN Qds QdY Q84.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgWB {F}(head s t:state 64 F)result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yg7s bs pl rows n bo arr tx log buf msg fence first s -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->YfV s t tx msg/\ (forall p,YE t p ->forall a,Y7k p a ->memory t a=memory s a).
Proof.
intros builder G M Gs Pl Bo(Joint&child&rec&parent&previous&kind&message&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog)Flow Run.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg83 s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YvS;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yer u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(Yjm s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ku:YfV s u tx msg).
{ pose proof(YgVy bs pl rows n bo arr tx log builder msg fence first s(proj1(proj1(proj1 Joint))))as Room.
refine(proj1(YgVx tx msg s u Room Dom Byte _ _)).
- apply Keys;unfold Yi7,YmO;cbn;tauto.
- intros;now rewrite Mem. }
assert(Post:YfV s last tx msg/\record_room tx msg last/\ (forall p,Y7k parent p ->memory last p=memory s p)).
2:{ destruct Post as(K&_&Hi).
split;[exact(Yhg s last t tx msg K(YgP last t tx msg(eq_sym End)))|].
intros q A a W;unfold YE in A.
rewrite<-(f_equal globals End:globals last=globals t),(proj1(Yb6B u last _(proj1 Mu)Dispatch)),Ev in A;injection A as<-.
rewrite<-(f_equal(@memory _ _)End:memory last=memory t);exact(Hi a W). }
refine(YgWA s tx msg parent finish_body s u last kind result Mu Ki Kind At Fr Ev ltac:(change(dimword 64)with 18446744073709551616;lia)_ Flow Dispatch).
intros p v o Which Site Arm Ok.
split.
2:{ intro Eq;subst o;exact(Yg82 head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- destruct(YgW5 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu Zero View Arm Ok)as(Kv&Rv&Hv).
refine(conj(Yhg s u v tx msg Ku Kv)(conj Rv _)).
intros a W;now rewrite(Hv a W),Mem.
- unfold YlQ in Arm.
destruct(Yqs Ydl YuQ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
pose proof(YgW3 u c child parent previous bs pl rows n bo arr tx log buf msg fence first Mu Fr Above Ch Iu Sites Succ)as Kc.
destruct(YfyU head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YBe;cbn;tauto);exact Zero).
destruct(YgW0 bs pl rows n bo arr tx log builder msg fence first c v YuQ parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Ic ZeroC Tail Ok)as(Kv&Rv).
refine(conj(Yhg s u v tx msg Ku(Yhg u c v tx msg Kc Kv))(conj Rv _)).
intros a W.
rewrite(YgVw c v YuQ parent previous o bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Ic ZeroC Tail Ok a W).
rewrite(YgVr u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ a W).
now rewrite Mem.
Qed.
End Qbbi.
Module Qbbj.
Import QbY5 QbWm QbRh.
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
Import QbRx Qzw QbRd QbbO Qt4 Qbbb Qat Qcw FrameIterationWork QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).
  End Pop.
End Qbbj.
Module Qbbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QXe QbWm QbY5 Qbbj Qr2 Qh3 Qrp Qb1 Qab QbR Qa3 QZ QfP Qg3 Qb8 Qbr FrameIterationWork QaR Qa5.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Fixpoint saved_pairs(rec:word 64)(tail:list(word 64*word 64)):list(word 64*word 64):=match tail with| []=>[] | (p,r)::rest=>(rec,p)::saved_pairs r rest end.
Definition Yyi(s:S)rec p:Prop:=exists ev top tail,YaI s ev top tail/\List.In(rec,p)(saved_pairs top tail).
Section Saved.
Context(bs tx msg fence first:word 64).
Definition YpL(s:S):Prop:=forall rec p,Yyi s rec p ->YgVo s bs tx msg fence first p rec/\Yy7 s p msg bs.
Lemma YgWC head n:YAa 1 head=Some n ->YpL(dec_clock(Yc8 head)).
Proof.
intros Meter rec p(ev&top&tail& (A&B&Ch) &Edge).
destruct(YdXn head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Ymq _ e r _ Ch _(spill_root(dec_clock(Yc8 head))e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.
Lemma YJ8 s t:Yl t=Yl s ->YpL s ->YpL t.
Proof.
intros Frame Keep rec p(ev&top&tail&Chain&Edge).
destruct Chain as(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as M.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
assert(C:YaI s ev top tail)by exact(conj A(conj B(YhJ t s _ _ _(eq_sym M)Ch))).
destruct(Keep rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj C Edge)))))as((L&Out&Res) &Target).
split.
- split;[exact(Yoq s t p msg M L)|split;[now rewrite M|exact(Ys3 s t _ _ _ _ _ _ Frame Res)]].
- unfold Yy7,Yj;rewrite M;exact Target.
Qed.
Definition YgWD(head:S) (Filter:S->S->Prop)cut(C G:S->Prop):Prop:=exists x y rec p,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\ cut<=clock y/\clock y<clock x/\C x/\G x/\C y/\G y/\ Ywl(dec_clock x)msg bs/\Ygg(dec_clock x)tx/\ YpL(dec_clock x) /\Filter(dec_clock x)y/\Yyi y rec p/\ ~(YgVo y bs tx msg fence first p rec/\Yy7 y p msg bs).
Lemma YgWE y:~YpL(dec_clock y) ->exists rec p,Yyi y rec p/\ ~(YgVo y bs tx msg fence first p rec/\Yy7 y p msg bs).
Proof.
intros Bad;apply NNPP;intro None;apply Bad;apply(YJ8 y(dec_clock y)eq_refl).
intros rec p E;apply NNPP;intro Lost;apply None;now exists rec,p.
Qed.
End Saved.
End Qbbk.
Module Qbbl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qbbk QbWm QJN Qb3 Qb1 QZ QaP QzM QfI QbF Qao Qaa QnD Qbv QbR Qa3 Qru.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgWF root stack ev top tail rec p:nested_frames root stack((ev,top)::tail) ->List.In(rec,p)(saved_pairs top tail) ->exists prev,List.In(p,prev)tail/\w2n prev+104<=w2n p/\w2n rec+104<=w2n p/\ (rec=top \/w2n ev+280<=w2n rec).
Proof.
revert ev top stack;induction tail as[|(q,r)rest IH];intros ev top stack Nest Edge;[contradiction|].
inversion Nest as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
destruct Edge as[E|More].
- injection E as<- <-;exists r;split;[now left|].
inversion Sub;subst. all:split;[assumption|split;[lia|now left]].
- destruct(IH q r stack0 Sub More)as(prev&InP&Fit&Bound&Pos).
destruct(YaM _ _ _ Sub)as((_&Floor&_) &_).
exists prev;split;[now right|];split;[exact Fit|split;[exact Bound|right;destruct Pos;subst;lia]].
Qed.
  Lemma YgWG(s t:S)ev p prev bs tx msg fence first:YpO s t ev ->YH p ->w2n ev+280<=w2n prev ->YcC s p prev ->Ycc s t bs tx msg fence first ->Ykp s bs tx msg fence first p ->Ykp t bs tx msg fence first p.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Pres R.
specialize(Above l L);change(w2n p+280<=2965299200)in Roof.
assert(High:forall b i,w2n prev<=w2n b ->w2n b+i<=w2n p+280 ->Yj t b i=Yj s b i).
{ intros b i H Bound;unfold Yj;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros l' a c Slot Ptr Cap Small Low.
rewrite(High p 88 ltac:(lia)ltac:(lia)),L in Slot;injection Slot as<-.
rewrite(High l 0 ltac:(lia)ltac:(lia))in Ptr;rewrite(High l 16 ltac:(lia)ltac:(lia))in Cap.
destruct(R l a c L Ptr Cap Small Low)as(Fit&owns&Rt&O).
exact(conj Fit(ex_intro _ owns(conj(Pres owns Rt)O))).
Qed.
Theorem YgWH(s t:S)ev top tail root stack bs tx msg fence first:YaI s ev top tail ->YaI t ev top tail ->nested_frames root stack((ev,top)::tail) ->Yzu s tail ->YpO s t ev ->Ycc s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) -> (forall p,List.In(top,p)(saved_pairs top tail) ->holds(suspended_output p top)(memory s) ->holds(suspended_output p top)(memory t)) ->YpL bs tx msg fence first s ->YpL bs tx msg fence first t.
Proof.
intros Cs(At&Bt&Ct)N Full Hi Pres Msg Output Old rec p(e&r&fs& (A&B&Ch) &Edge).
rewrite At in A;injection A as<-;rewrite Bt in B;injection B as<-.
pose proof(Ymq t ev top _ Ct _ Ch)as Eq;injection Eq as<-.
destruct(Old rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj Cs Edge)))))as((Links&Out&R) &pm&addr&Slot&Field&Key&Place).
destruct(YgWF root stack ev top tail rec p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymt _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(P:forall i,i<=216 ->Yj t p i=Yj s p i).
{ intros i Small;unfold Yj;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split.
+unfold Ybi,Y8 in Links|- *;unfold Yj in P,Msg.
rewrite !P by lia;rewrite !Msg by(cbn;tauto);exact Links.
+split;[|exact(YgWG s t ev p prev bs tx msg fence first Hi Fr Gap(Full p prev I)Pres R)].
destruct Pos as[->|Up];[exact(Output p Edge Out)|].
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)];apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- exists pm,addr;split;[now rewrite P by lia|split;[|exact(conj Key Place)]].
destruct Place as[->|High];[now rewrite Msg by now left|].
unfold Yj;rewrite Hi by lia;exact Field.
Qed.
End Qbbl.
Module Qbbm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QZ QaU QfX QaF QaA Qap Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QlN QKE QaY Qc2 Qbn.
Import asm.
Import lemmas.
Import QadO QTJ Qar4 QLv Qb4M.
Lemma YgWI {F}(s t:state 64 F)ev rec parent item sp r:mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->YL6 s ev rec parent ->evaluate(swap_call,s)=(r,t) ->YaZ r ->YL6 t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
exact(Yepq en u ev rec parent(n2w 0)item sp _ M Fr Fp Gap Above eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgWJ {F}(s t:state 64 F)ev rec parent item r:mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "item")item ->YL6 s ev rec parent ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->YL6 t ev rec parent.
Proof.
intros M Fr Fp Gap Above Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YdyN _ s x ev rec parent 1 _(push_charge_checked _)M Fr Fp Gap Above(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Charge Flow).
- pose proof(YdyN _ s x ev rec parent 1 _(push_charge_checked _)M Fr Fp Gap Above(proj1 Live)(proj1(proj2 Live))(proj2(proj2 Live))Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yh8 _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye1 x ev _ _ V);[apply(Ycm x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;exact Lx.
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YgWI x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Flow).
*pose proof(YgWI x u ev rec parent item sp _ Mx Fr Fp Gap Above It Height Test Lx Swap Logic.I)as Lu.
exact(YdyN swap_end u t ev rec parent 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Fp Gap Above(proj1 Lu)(proj1(proj2 Lu))(proj2(proj2 Lu))Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YgWK {F} b(s t:state 64 F)ev rec parent r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->YL6 s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YL6 t ev rec parent.
Proof.
intros Range O M Fr Fp Gap Above Live Run Good;pose proof(YdAl b Range)as L.
unfold QTJ.routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdAn(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdAn;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdAp b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdAq b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YgWJ en u ev rec parent _ result M Fr Fp Gap Above A Live Body G)as Lu.
exact(Ydyv u t ev rec parent End Lu).
Qed.
Lemma YgWL {F}(s t:state 64 F)ev rec parent b:eval s Yar=Some(ValWord b) ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent -> (forall z r,evaluate(dispatcher,YaY s b)=(r,z) ->Yah r ->YL6 z ev rec parent) ->evaluate(Yz,s)=(None,t) ->YL6 t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Transfer Call;set(en:=YaY s b)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t b k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ydyv u t ev rec parent(f_equal(@Yx _)End)).
exact(Ydyw entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End Qbbm.
Module Qbbn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QEy QvN QaF Qao QwR Qbm QQ Qbd QlN QN Qar4 QLv Qbbm Qb4M.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import SourceSemantics.
Lemma YgWM {F}(s t:state 64 F)ev rec parent left_arg right_arg i j sp r:YH parent ->w2n ev+280<=w2n parent ->w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YL6 s ev rec parent ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->YL6 t ev rec parent.
Proof.
intros Fp Above Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
exact(Yepq en u ev rec parent i j sp v M Fr Fp Gap Above eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YgWN {F} exchange(s t:state 64 F)ev rec parent:eval s Yar=Some(ValWord(n2w(YMk exchange))) ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->YL6 s ev rec parent ->evaluate(Yz,s)=(None,t) ->YL6 t ev rec parent.
Proof.
intros Fetch M Fr Fp Gap Above Live Call.
refine(YgWL s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
set(en:=YaY s(n2w(YMk exchange))).
intros z r Run Good;destruct(Ye1R exchange)as(Route&Look).
apply(YzH en z _ _ _(fun x=>YL6 x ev rec parent)r Route Look eq_refl M(fun x y=>Ydyv x y ev rec parent));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
destruct exchange; [refine(Ye16 ev rec(fun x=>YL6 x ev rec parent)_ _ _ _ entry u out M Fr Live Body Flow)|refine(Ye15 ev rec(fun x=>YL6 x ev rec parent)_ _ _ _ entry u out M Fr Live Body Flow)];first[exact(fun x(w:YL6 x ev rec parent)=>proj1 w) |exact(fun x y=>Ydyv x y ev rec parent) |exact(fun x y a b i j sp r=>YgWM x y ev rec parent a b i j sp r Fp Above Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx(St&Bk&Out)E Fw;exact(YdyN stmt x y ev rec parent fuel rr Checked Mx Fx Fp Gap Above St Bk Out E Fw).
Qed.
Import Qad QlQ Qb4N Qar4 QEy.
Theorem YgWO {F}(s t:state 64 F)ev rec parent hp b:YqV b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YL6 s ev rec parent ->evaluate(Yz,s)=(None,t) ->YL6 t ev rec parent.
Proof.
intros Check Fetch M Fr Fp Low Gap Above Hp Max Live Call.
apply Bool.orb_true_iff in Check as[Ext|Sw].
- apply Bool.orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(YgWN false s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
+exact(YgWN true s t ev rec parent Fetch M Fr Fp Gap Above Live Call).
- apply Bool.orb_true_iff in Sw as[Range|Test].
+apply Bool.andb_true_iff in Range as(A&B);apply N.leb_le in A,B.
refine(YgWL s t ev rec parent _ Fetch M Fr Fp Gap Above _ Call).
intros z r E G;exact(YgWK b(YaY s(n2w b))z ev rec parent r(conj A B)eq_refl M Fr Fp Gap Above Live E G).
+exact(Yept s t ev rec parent hp b Test Fetch M Fr Fp Low Gap Above Hp Max Live Call).
Qed.
End Qbbn.
Module Qbbo.
Import QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaI QJ Qa5 FrameIterationWork Qap QaA QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbU FrameIterationWork Qaj.
Import Parameters.
Import SourceSemantics.
Import QbED Qb9 Qaa Qfb Qao QZ Qae.
Import Qbbk Qbbl Qbbn Qar4 Qnf Qhv QlQ QIV Qas QCI Qa3 Qru.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgWP(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Y7 s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->YpL bs tx msg fence first s ->YfDZ s t k \/YpL bs tx msg fence first t.
Proof.
intros M(((B&X) &_) & (P&Rt&Prefix&_) &_)Arena Run Work Saved.
destruct(classic(YfDZ s t k))as[Bad|Clean];[now left|right].
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfDa s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)].
{ exact(False_rect _(Clean Other)). }
destruct(YWY start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&_).
destruct(YlL s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[exfalso;apply Clean;now left|].
pose proof(proj1 Next)as(Et&Ct&_).
pose proof Rt as(h&_&_&_&H&A&Max&_&_&_&Msg&Bound&_).
destruct(YqV(w2n b))eqn:Cb.
2:{ exfalso;apply Clean;right;exists pc,b;auto. }
set(en:=Ybg(YaX s)pc)in*.
destruct(YGE en u ev rec h b(or_introl(YfKQ b Cb))Fetch M Fr(YcS s ev rec Live)Gap(proj1 Live)H Max Call)as(_&Keys&Low).
assert(Old:forall a,w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory u);exact(Low a Small). }
refine(YgWH s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))(conj Et(conj Ct Sp))Nest Full _ _ _ _ Saved).
- pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a High;apply Keep;split;[right;exact High|].
intro Eq;subst a;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Be&_).
apply(YfRy s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|rewrite(f_equal globals End:globals t=globals u);apply Keys;cbn;tauto|exact D|exact Be|].
intros hp Hp a _ Small;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Old a Small).
- intros i I;unfold Yj;apply Old;assert(i<=160)by(cbn in I;lia).
rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- intros p Edge Out.
destruct(YgWF root stack ev rec tail rec p Nest Edge)as(prev&I&Fit&_).
destruct(Ymt _ _ _ _ _ Nest p prev I)as(Above&Fp).
pose proof(YgWO en u ev rec p h(w2n b)Cb Fetch M Fr Fp(YcS s ev rec Live)Gap ltac:(lia)H Max(conj(proj1 Live)(conj(proj1(proj2 Live))Out))Call)as Su.
exact(proj2(proj2(Ydyv u t ev rec p(f_equal(@Yx _)End)Su))).
Qed.
End Qbbo.
Module Qbbp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnD QOG Qnf Qb3 Qbbk Qbbl QZ Qd3 Qgi Qhv QlQ Qfb QaF Qaa Qao QfI QbR QaG QaP QQ QbF Qbd Qb9 Qcp QrL QnA QN Q8S QgD QiA Qru.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Lemma YgWQ(s t:S)ev rec tail root stack bs tx msg fence first:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yzu s tail ->Ya6 t ev rec ->Yd9 s t ev rec ->Ycc s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) -> (forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->YpL bs tx msg fence first s ->YpL bs tx msg fence first t.
Proof.
intros C N Full(Et&Ct&_)Obs Pres Msg Words Saved.
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqp s t ev rec _ _(proj2(proj2 C)) (proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(High:YpO s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YgWH s t ev rec tail root stack bs tx msg fence first C(conj Et(conj Ct Sp))N Full High Pres Msg _ Saved).
intros p Edge Out.
destruct(YgWF root stack ev rec tail rec p N Edge)as(prev&I&Fit&_).
destruct(Ymt _ _ _ _ _ N p prev I)as(Above&_&Top&_).
change scratchEnd with 2965299200 in Top.
refine(holds_local _ _ _ _ Out).
intros a[(i&Off& ->)|(i&Off& ->)].
- apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in Off;lia);lia.
- destruct Off as[<-|Off].
+apply Obs;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Words;cbn in Off;lia.
Qed.
Lemma YA9 ev rec i:YH ev ->w2n rec+104<=w2n ev ->(i=72 \/i=80) ->YNz ev(rec+n2w i)%w/\Ye3 ev rec(rec+n2w i)%w.
Proof.
intros(_&Roof&_)Gap Choice;change(w2n ev+280<=2965299200)in Roof.
assert(R:forall j,j<=80 ->w2n(rec+n2w j)%w=w2n rec+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(E:forall j,j<=192 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite R,E in Eq by lia;lia.
- rewrite R by lia;lia.
- intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite R,E in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !R in Eq by lia;lia.
Qed.
Lemma YgWR(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s -> (Ysw s op \/Ysj s op) ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->YpL bs tx msg fence first s ->YpL bs tx msg fence first t.
Proof.
intros M(((B&X) &_) & (P&Rt&Prefix&_) &_)Short Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
assert(Bank:YdL s t ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(Yfdw s t ev rec op E Fetch M Fr Gap Live Run).
- unfold YE in Active;rewrite Ev in Active;injection Active as<-.
exact(Yg1p s t ev rec op M Fr Gap Live Test Fetch Run). }
assert(Foot:(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Short as[E|S0].
- exact(proj2(YeqY s t ev rec op E Fetch M Fr Low Gap(proj1 Live)Run)).
- exact(proj2(YeqR s t ev rec op S0 Fetch M Fr Low Gap(proj1 Live)Run)). }
destruct Foot as(Keys&W).
refine(YgWQ s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
intros owns R;exact(Yjg s t bs tx msg fence first owns R D Byte Keys W).
- destruct Rt as(h&_&_&_&_&_&Max&_&_&_&Msg&Bound&_).
change(w2n h<=scratchStart)in Max.
intros i I;unfold Yj;apply W;assert(i<=160)by(cbn in I;lia).
rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(YA9 ev rec i Fr Gap I)as(A&B).
exact(proj2(Yfdy s t ev rec op Short Fetch M Fr Gap(proj1 Live)Run)_ A B).
Qed.
Import FrameIterationWork Qcn QbU Qam Qab QJ Qap Qa5 Qas QaA Qbbo QbRx QcM QbSc QS3 Qlk.
Definition YrY(s t:S)k(R:S->word 8->Prop):Prop:=YbE s t k \/exists pc(op:word 8)u,let en:=Ybg(YaX s)pc in eval s(Ybb(strlit "ev")0)=Some pc/\eval en Yar=Some(ValWord(w2w op)) /\ reached YR s Yz en/\evaluate(Yz,en)=(None,u) /\ Yl t=Yl u/\R en op.
Definition YgWS(en:S)(op:word 8):Prop:=List.In(w2n op)YfSX/\~Ysw en op/\~Ysj en op.
Theorem YgWT(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Y7 s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->YpL bs tx msg fence first s -> ~YpL bs tx msg fence first(dec_clock t) ->YrY s t k YgWS.
Proof.
intros M Sep Bank Arena Run Work Saved Bad.
assert(Stop:~YpL bs tx msg fence first t)by(intro Keep;exact(Bad(YJ8 bs tx msg fence first t(dec_clock t)eq_refl Keep))).
destruct(classic(YbE s t k))as[Finish|Go];[now left|right].
destruct(YgWP start s t bs pl rows n bo arr tx log buf address msg fence first lo k M Sep Arena Run Work Saved)as[[Clean|(pc&op&Pc&Fetch&Other)]|Keep];try contradiction.
destruct(YlL s t k(proj1 M)Run Work)as[Finish|(q&u&byte&j&P0&B0&Call&Grade&End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj(Yka _ _ _ _ k pc(proj1 M)(reached_root _ _)Run Work Go Pc) (conj Call(conj End(conj(YgBE op Other)_)))))).
assert(Reject:~(Ysw en op \/Ysj en op)).
{ intro Early;apply Stop;apply(YJ8 bs tx msg fence first u t End).
exact(YgWR start en u bs pl rows n bo arr tx log buf address msg fence first lo op M(YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep)Early Fetch Call(YJ8 bs tx msg fence first s en eq_refl Saved)). }
exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E))).
Qed.
End Qbbp.
Module Qbbq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import QcM Qve Qc1 QZ Qgi Qhv Qaa QbR QaG QfP QbF Qb8 Qg3 Qa3 QiA Qru.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YgWU(before:S):Prop:=exists child rec parent prev message rest,YaI before child rec((parent,prev)::rest) /\ Yjd before rec parent prev(n2w 2)message/\ Yj before child 112<>panSem.Word message.
  Definition creation_pairs(s:S) (frames:list(word 64*word 64)):Prop:=forall p r,List.In(p,r)frames ->Yj s r 16=panSem.Word(n2w 2) ->Yj s p 112=Yj s r 40.
Definition Yx8(s:S):Prop:=forall ev rec tail,YaI s ev rec tail ->creation_pairs s((ev,rec)::tail).
Lemma YgWV s:Yx8 s ->~YgWU s.
Proof.
intros Keep(e&r&p&prev&m&tail&C& (_&_&Tag&Msg) &Bad).
apply Bad;exact(eq_trans(Keep e r _ C e r(or_introl eq_refl)Tag)Msg).
Qed.
Lemma YgWW head n:YAa 1 head=Some n ->Yx8(dec_clock(Yc8 head)).
Proof.
intros Meter ev top tail(A&B&Ch).
destruct(YdXn head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Ymq _ e r _ Ch _(spill_root(dec_clock(Yc8 head))e r Tag))as Eq.
injection Eq as ->;intros p q[Z|[]]T;injection Z as<- <-.
change(Yj head r 16=panSem.Word(n2w 2))in T;rewrite Tag in T;discriminate.
Qed.
Lemma YgWX(s:S)ev rec tail:YaI s ev rec tail ->creation_pairs s((ev,rec)::tail) ->Yx8 s.
Proof.
intros(A&B&Chain)Good e r fs(E&R&Other).
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Chain _ Other)as Eq;injection Eq as<-;exact Good.
Qed.
Lemma YgWY root stack frames:nested_frames root stack frames ->forall p r,List.In(p,r)frames ->w2n r+104<=w2n p.
Proof.
intro N;induction N;intros p r[Eq|I];try(injection Eq as<- <-;assumption).
- contradiction.
- exact(IHN p r I).
Qed.
Lemma YgWZ(s t:S)ev rec tail root stack:nested_frames root stack((ev,rec)::tail) ->Yd9 s t ev rec ->Yj t ev 112=Yj s ev 112 ->creation_pairs s((ev,rec)::tail) ->creation_pairs t((ev,rec)::tail).
Proof.
intros N Obs Msg Old.
pose proof(proj1(YqF _ _ _ _ _ N))as Links.
intros p r I Tag.
assert(Keep:forall i,List.In i YayC ->Yj t r i=Yj s r i)by(intros i W;exact(Obs _(Links(p,r)I i W))).
rewrite Keep in Tag by(cbn;tauto);rewrite Keep by(cbn;tauto).
refine(eq_trans _(Old p r I Tag)).
destruct I as[Eq|InTail];[injection Eq as<- <-;exact Msg|].
destruct(Ymt _ _ _ _ _ N p r InTail)as(Above&_&Roof&_).
pose proof(YgWY _ _ _ N p r(or_intror InTail)).
pose proof(YgWY _ _ _ N ev rec(or_introl eq_refl)).
change scratchEnd with 2965299200 in Roof.
unfold Yj;apply Obs;split.
- right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgWa(s t:S)ev rec tail root stack:spill_chain s ev rec((ev,rec)::tail) ->nested_frames root stack((ev,rec)::tail) ->YE t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yd9 s t ev rec ->Yj t ev 112=Yj s ev 112 ->creation_pairs s((ev,rec)::tail) ->Yx8 t.
Proof.
intros Chain N A R Obs Msg Old.
pose proof(proj1(YqF _ _ _ _ _ N))as Links.
apply(YgWX t ev rec tail(conj A(conj R(Yqp s t ev rec _ _ Chain Links Obs)))).
exact(YgWZ s t ev rec tail root stack N Obs Msg Old).
Qed.
Lemma creation_pop(s t:S)child top parent prev tail root stack:YaI s child top((parent,prev)::tail) ->nested_frames root stack((parent,prev)::tail) ->YE t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yd9 s t parent prev ->Yj t parent 112=Yj s parent 112 ->Yx8 s ->Yx8 t.
Proof.
intros C N A R Obs Msg Old.
refine(YgWa s t parent prev tail root stack _ N A R Obs Msg _).
- destruct C as(_&_&Sp);inversion Sp as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub.
- intros p r I;exact(Old child top _ C p r(or_intror I)).
Qed.
  Lemma YgWb(s t:S)ev rec tail root stack child top:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YaI t child top((ev,rec)::tail) ->Yd9 s t ev rec ->Yj t ev 112=Yj s ev 112 -> (Yj t top 16=panSem.Word(n2w 2) ->Yj t child 112=Yj t top 40) ->Yx8 s ->Yx8 t.
Proof.
intros C N Ct Obs Msg New Old.
apply(YgWX t child top _ Ct).
intros p r[Eq|I];[injection Eq as<- <-;exact New|].
exact(YgWZ s t ev rec tail root stack N Obs Msg(Old ev rec tail C)p r I).
Qed.
Lemma YgWc(start s t:S)child top parent prev tail:YbX start s ->YaI s child top((parent,prev)::tail) ->YE t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yd9 s t parent prev ->Yj t parent 112=Yj s parent 112 ->Yx8 s ->Yx8 t.
Proof.
intros(ev&r&fs&root&stack&Ex&N&Spill&_)Chain.
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YE in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(Ymq _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
exact(creation_pop s t child top parent prev tail root stack0 Chain Sub).
Qed.
End Qbbq.
Module Qbbr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QOG Qnf Qbbk Qbbl QZ Qgi QlQ Qfb QaF Qao QaG QaP QQ QbF Qbd Qb9 QN Q8S QgD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import FrameIterationWork Qcn QbU Qam Qab QJ Qap Qa5 QaA Qbbp Qbav Qbaw Qbay Qbbq QbRx QbSc Qlk.
Import Qa3 Qh3.
Lemma creation_frame(s t:S):Yl t=Yl s ->Yx8 s ->Yx8 t.
Proof.
intros Frame Keep ev rec tail(A&B&Ch).
pose proof(f_equal(@memory _ _)Frame:memory t=memory s)as Mem.
rewrite(f_equal globals Frame:globals t=globals s)in A,B.
pose proof(YhJ t s _ _ _(eq_sym Mem)Ch)as Sp.
unfold creation_pairs,Yj;rewrite Mem;exact(Keep ev rec tail(conj A(conj B Sp))).
Qed.
Definition YgWd(s t:S):Prop:=exists pc(op:word 8)u,let en:=Ybg(YaX s)pc in eval s(Ybb(strlit "ev")0)=Some pc/\eval en Yar=Some(ValWord(w2w op)) /\ reached YR s Yz en/\evaluate(Yz,en)=(None,u) /\ Yl t=Yl u/\YgWS en op.
Lemma YgWe(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo k:mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->Yx8 s ->~Yx8(dec_clock t) ->YbE s t k \/YgWd s t.
Proof.
intros M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) & (Own&Rt&_) &_)Run W Old Bad.
destruct(classic(YbE s t k))as[Finish|Go];[now left|right].
destruct(YlL s t k(proj1 M)Run W)as[Finish|(pc&u&op&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
set(en:=Ybg(YaX s)pc)in*.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
assert(Block:YdL en u ev rec ->Yj u ev 112=Yj s ev 112 ->False).
{ intros(((A&R&_) &_) &Obs)Msg;apply Bad.
apply(creation_frame u(dec_clock t)End).
exact(YgWa s u ev rec tail root stack Spill Nest A R Obs Msg(Old ev rec tail(conj Ev(conj Cur Spill)))). }
exists pc,op,u;refine(conj Pc(conj Fetch(conj(Yka _ _ _ _ k pc(proj1 M)(reached_root _ _)Run W Go Pc) (conj Call(conj End _))))).
split.
- destruct(YqV(w2n op))eqn:Test;[exfalso|exact(YgBE op Test)].
destruct Rt as(hp&_&_&_&H&_&Max&_).
apply(Block(Ye1V en u ev rec hp(w2n op)Test Fetch M Fr Low Gap H Max Live Call)).
exact(proj1(proj2(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op)Test Fetch M Nest H Max(conj Xs(logFields_refl s ev))Call))).
- enough(Reject:~(Ysw en op \/Ysj en op))by(exact(conj(fun E=>Reject(or_introl E))(fun E=>Reject(or_intror E)))).
intro Short;refine(Block _(proj1(proj2(YgUg en u ev rec op Short Fetch M Fr Gap(proj1 Xs)Call)))).
destruct Short as[E|(other&Active&Test)].
+exact(Yfdw en u ev rec op E Fetch M Fr Gap Live Call).
+change(YE s other)in Active;unfold YE in Active;rewrite Ev in Active;injection Active as<-.
exact(Yg1p en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End Qbbr.
Module Qbbs.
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
Import QLn Qbbr Qbbq QbWm Qb3 Qbbk Qbbp QbY5 Qr2 QZ Qgi QvH Qaa QfI QbR QaG QbF Qcp Qab Qbi QN Qar QaT Qae QkR Qfj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YDp bs tx msg fence first(s:S):Prop:=Ywl s msg bs/\Ygg s tx/\ YpL bs tx msg fence first s/\Yx8 s.
Lemma YgWf bs tx msg fence first(s t:S):Yl t=Yl s ->YDp bs tx msg fence first s ->YDp bs tx msg fence first t.
Proof.
intros Frame(Loc&Marks&Saved&Links).
refine(conj _(conj(proj2(YgP s t tx msg Frame)Marks) (conj(YJ8 bs tx msg fence first s t Frame Saved)(creation_frame s t Frame Links)))).
intros ev Act;unfold YE in Act;rewrite(f_equal globals Frame:globals t=globals s)in Act.
unfold Yy7,Yj;rewrite(f_equal(@memory _ _)Frame:memory t=memory s);exact(Loc ev Act).
Qed.
  Lemma YgWg(s t:S)tx hp:Yn t hp ->w2n tx+72<=w2n hp ->w2n hp<=scratchStart ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ygg s tx ->Ygg t tx.
Proof.
intros Hp Bound Hi Key Dom Be Words(A&B).
assert(Pass:forall spec,record_offset spec<=56 ->Ygq s tx spec ->Ygq t tx spec).
{ intros spec Small(h&r&H&Slot&Tr).
assert(He:Yn s hp)by(unfold Yn;rewrite<-Key;exact Hp).
pose proof(Yde s hp h He H)as Eq;subst h.
exists hp,r;split;[exact Hp|split].
- unfold Yj;rewrite Words;[exact Slot|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- refine(YeM s t hp r Tr Dom Be _).
intros b len a Seg Cell;apply Words.
destruct(proj1 Tr)as(Base&_&Str&Rep).
destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End).
unfold YA in Cell;lia. }
split;[apply Pass;[cbn;lia|exact A]|apply Pass;[cbn;lia|exact B]].
Qed.
Lemma YgWh(s t:S)ev rec tail root stack bs tx msg fence first:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yzu s tail ->Ya6 t ev rec ->Yd9 s t ev rec ->Ycc s t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i) -> (forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->Yj t ev 112=Yj s ev 112 ->(Ygg s tx ->Ygg t tx) ->YDp bs tx msg fence first s ->YDp bs tx msg fence first t.
Proof.
intros C N Full St Obs Pres Msg Extra Slot Mark(Loc&Marks&Saved&Links).
pose proof St as(A&B&_).
refine(conj _(conj(Mark Marks)(conj(YgWQ s t ev rec tail root stack bs tx msg fence first C N Full St Obs Pres Msg Extra Saved) (YgWa s t ev rec tail root stack(proj2(proj2 C))N A B Obs Slot(Links ev rec tail C))))).
intros e E;unfold YE in E,A;rewrite A in E;injection E as<-.
destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&K&Place).
exists pm,addr;refine(conj(eq_trans Slot Ptr)(conj _(conj K Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
refine(eq_trans(Obs _ _)Field);split;[right;exact High|].
destruct(YaM _ _ _ N)as((_&Gap&_) &_).
intro Eq;rewrite Eq,Yo in High by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qbbs.
Module Qbbt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QOG Qd3 QfJ Qaa Qao QbZ QkI.
Import Parameters.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YkJ(s:S)ev rec i:YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec -> (i=112) ->let a:=(ev+n2w i)%w in YmL ev rec a/\Ye3 ev rec a/\YNz ev a/\ w2n rec<=w2n a/\cellP s ev rec a(memory s a).
Proof.
intros(_&Roof&_)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia.
Qed.
End Qbbt.
Module Qbbu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnD QeR Qtn QgT QfK QZ QT Qea QDw Qwf Qaa Qao Qcd QmB Qs8 Qbz QaG QaU Qbm QQ Qbd Qfd QmE QadJ QdO Qef Qac QlD Qcp Qaq QJ QbD Qaj Qmn QN QHV Qe0 Qak.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YgWi {F}(s t:state 64 F)ev rec r:mapped s ->YH ev ->YE s ev ->w2n rec+104<=w2n ev ->Yg1 s ev ->Yu8 s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall off,off<=96 ->Yj t rec off=Yj s rec off.
Proof.
intros M Fr Ev Gap(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&High&Hptr&Bottom&Floor&Ordered&Top) (b&c&cursor&B' &C' &T&Ceiling&Side)Width Run Flow off Small.
rewrite B in B';injection B' as<-;rewrite Cap in C';injection C' as<-.
rewrite Hptr in T;injection T as<-.
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply Yo;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo&Hi&Al);assert(Fr:YH ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:YdBJ ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run a).
*unfold Ymu;destruct Side;[right|left];lia.
*apply Free;cbn;auto.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBO s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Definition saved_observation(ev rec a:word 64):=(exists off,off<=96/\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma YgWj ev rec a:w2n rec+104<=w2n ev ->saved_observation ev rec a ->YaxQ ev a.
Proof.
intros Gap[(off&L& ->)|Hi];[left;rewrite Yo by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma YgWk {F} stmt(s:state 64 F)ev rec a value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->saved_observation ev rec a ->forall site f args,YcP f=true ->YN site f args ->YcQ stmt s(fun x=>Y3e x ev rec/\memory x a=value)site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At(Words&Old)Enter Body Good.
split;[exact(Ydye stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply YUD;[exact(YgWj ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Yw9 _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YCR p en ev _ _ a(proj1 Mx)Ex(YzP _ _ Globals) (Yw9 _ _ Calls)Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(YhB p en a(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QHV.YGf L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YDF en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YFC en z ev sp rv Ex Read Body)as(_&_&K);exact(K a(Away 16 ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YQF en z tag ex(proj1 Mx)Body)).
- apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;destruct Watch as[(off&Small& ->)|High].
+exact(YgWi en z ev rec o Mx Fr Ex Gap St Bank Width Body Good off Small).
+exact(YdDR en z ev o Mx Fr Ex St Width Body Good a High).
Qed.
Theorem YgWl {F}stmt(s t:state 64 F)ev rec fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y3e s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->forall a,saved_observation ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>Y3e x ev rec/\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Old);split;[split;[exact(YiC x y ev rec Eq Stack)|split;[exact(Ydev x y ev rec Eq Bank)|exact(ProofBatch0067.QDw.YdyU x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(Yu9 stmt s P Transfer _(YpQ stmt s P Transfer YcP(YgWk stmt s ev rec a(memory s a)M Fr Gap Watch)M fuel)M stmt Check s r t(reached_root _ _) (conj Live eq_refl)Run Flow)).
Qed.
End Qbbu.
Module Qbbv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR QaD Qbbt QbYd Qbbu QfK QHU QZ QT Qa2 Qsp QlQ QbZ Qcq Qaa Qao QaM QaH Qcd Qam Qbj QGa Q6L QbDu Qbm Qqf QQ Qfd Qi0 Quz Qac Qbn Qab Qaj Qa60 Qps QN QKH QkI Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalRefund.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
  Definition YwK(s t:S):Prop:=YdL s t ev rec/\ Yj t ev 112=Yj s ev 112/\ (forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) /\ memaddrs t=memaddrs s/\be t=be s/\ (forall k,List.In k Yy1 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ (forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
Lemma Yxp s t u:YwK s t ->YwK t u ->YwK s u.
Proof.
intros((_&O) &A&B&D&E&G&L)((X&O') &A' &B' &D' &E' &G' &L').
exact(conj(conj X(fun a H=>eq_trans(O' a H)(O a H)))(conj(eq_trans A' A) (conj(fun i H=>eq_trans(B' i H)(B i H))(conj(eq_trans D' D)(conj(eq_trans E' E) (conj(fun k H=>eq_trans(G' k H)(G k H))(fun a H=>eq_trans(L' a H)(L a H)))))))).
Qed.
Lemma YKZ s t:Yl t=Yl s ->YaB s ev rec ->YwK s t.
Proof.
intros F Live.
pose proof(f_equal(@memory _ _)F:memory t=memory s)as Mem.
refine(conj(Ysc s s t ev rec(f_equal(@Yx _)F)(conj Live(fun _ _=>eq_refl))) (conj _(conj _(conj(f_equal memaddrs F)(conj(f_equal be F)(conj _ _)))))).
- unfold Yj;now rewrite Mem.
- unfold Yj;now rewrite Mem.
- now rewrite(f_equal globals F:globals t=globals s).
- now rewrite Mem.
Qed.
Lemma YgWm stmt s t fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YaB s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->YwK s t.
Proof.
intros Check M Live Run Flow.
destruct(YkJ s ev rec 112 Fr Gap Live eq_refl)as(Cls&_&_&_&_&Apart&_).
destruct(Yt1 stmt s t ev rec fuel r Check M Fr(proj1 Live)Run Flow)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(YOh s t s ev rec stmt fuel r Check M Fr Gap(conj Live(fun _ _=>eq_refl))Run Flow) (conj(Yf8X stmt s t ev rec fuel r _ Check M Fr Gap Live Apart Cls Run Flow) (conj _(conj D(conj B(conj _ W)))))).
- intros i I;refine(YgWl stmt s t ev rec fuel r Check M Fr Gap Live Run Flow _ _).
left;exists i;split;[lia|reflexivity].
- intros k I;apply K;apply in_or_app;now right.
Qed.
Lemma YgWn(s t:S):globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall x,(forall i,List.In i Ykb ->x<>(ev+n2w i)%w) ->memory t x=memory s x) ->YaB s ev rec ->YwK s t.
Proof.
intros G D B Keep Live.
refine(conj(Yfwd s t s ev rec Fr Gap G Keep(conj Live(fun _ _=>eq_refl))) (conj _(conj _(conj D(conj B(conj _ _)))))).
- unfold Yj;apply Keep;intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia.
- intros i I;unfold Yj;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
cbn[Ykb List.In]in J;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- now rewrite G.
- intros a H;apply Keep;intros i I;apply YqX;[exact Fr|cbn[Ykb List.In]in I;lia|lia].
Qed.
Lemma YgWo(s t:S)dst val:Ywc Ykb dst val=true ->YaB s ev rec ->evaluate(panLang.Store dst val,s)=(None,t) ->YwK s t.
Proof.
intros Safe Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s dst)as[[[ptr]| |]|]eqn:A,(eval s val)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YBr _ _ _ s ev ptr v Safe Ev A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YgWn s t(proj2(Ybl _ _ _ _ Run))D B(fun addr NotWritten=>proj2(proj2(YbS _ _ _ _ _ _ A V Run))addr(NotWritten i In))Q).
Qed.
Lemma YgWp(s t:S):mapped s ->YaB s ev rec ->evaluate(Yqy,s)=(None,t) ->YwK s t.
Proof.
intros M Q Run;pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbP k _(YbL k 3)(Yqy)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YgWn s t Gl D B);[|exact Q].
rewrite evaluate_eqn in Run;cbn[Yqy evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXs s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycm s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay4 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybs entry ev 64)(Ybs entry ev 72)(Ybs entry ev 192)Call)as(_&_&_&Other).
intros addr Free;apply Other;apply Free;cbn[Ykb List.In];auto 8.
Qed.
Lemma YgWq(s t:S)flag:mapped s ->YaB s ev rec ->YgQM s t ev flag ->YwK s t.
Proof.
intros M Live(_&x&last&cm&depth&Site&Run&End&G&K&_).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Wx:YwK s x).
{ apply(YgWn s x G);[now rewrite(proj2 Mx),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _ Site)| |exact Live].
intros addr Safe;apply K;intros i I;apply Safe;cbn[Ykb List.In]in*;tauto. }
rewrite reject_refund_shape in Run.
destruct(YaE(Yvj 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE(Yvj 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&Final).
destruct(YaE Yqy _ _ _ _ eq_refl Final)as(w&Cond&Push).
pose proof(YgWo x u(YfK(strlit "ev")64)(Op asm.Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl(proj1(proj1 Wx))A)as Wu.
pose proof(YgWo u v(YfK(strlit "ev")72)(Op asm.Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl(proj1(proj1 Wu))B)as Wv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A Mx))as Mv.
pose proof(YgWp v w Mv(proj1(proj1 Wv))Cond)as Ww.
pose proof(YgWm YJ0 w last 2 _ reject_push_effect(YI _ _ _ _ Cond Mv) (proj1(proj1 Ww))Push Logic.I)as Wl.
exact(Yxp _ _ _(Yxp _ _ _(Yxp _ _ _ Wx Wu)Wv) (Yxp _ _ _ Ww(Yxp _ _ _ Wl(YKZ last t End(proj1(proj1 Wl)))))).
Qed.
Lemma YgWr(en mid post fin y:S)flag value:mapped en ->YaB en ev rec ->YgQM en mid ev flag ->Yl post=Yl mid ->mapped post ->evaluate(QGa.after_started,post)=(Some(panSem.Return value),fin) ->Yl y=Yl fin ->YwK en y.
Proof.
intros M Live Depth Fp Mp Tail Fy.
pose proof(YgWq en mid flag M Live Depth)as A.
pose proof(YKZ mid post Fp(proj1(proj1 A)))as B.
pose proof(YgWm _ post fin 1 _ started_tail_checked Mp(proj1(proj1 B))Tail Logic.I)as C.
exact(Yxp _ _ _(Yxp _ _ _ A B)(Yxp _ _ _ C(YKZ fin y Fy(proj1(proj1 C))))).
Qed.
End LocalRefund.
End Qbbv.
Module Qbbw.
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
Import Qbbv Qbbs Qnf Qbbp QZ Qag Qea QfX Qd3 Qhj Qgi QtQ Qhv Qfb QaF Qaa QbL QfI QbR QaG QQ QbF Qab QrL Qps QnA QN QiA Qf0 Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YgWs(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:YfY start bs pl rows n bo arr tx log buf address msg fence first lo t ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YE t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yd9 s t ev rec ->Yj t ev 112=Yj s ev 112 -> (forall i,i=72 \/i=80 ->Yj t rec i=Yj s rec i) ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yy1 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->YDp bs tx msg fence first s ->YDp bs tx msg fence first t.
Proof.
intros(((B&Xs) &_) & (owns&Rt&_) &_)A C Et Ct Obs Ptr Extra Dom Be Glob Low Old.
destruct B as(e&r&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
unfold YE in Ev,Et;rewrite Et in Ev;injection Ev as<-.
rewrite Ct in Cur;injection Cur as<-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l&X) &_).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct Rt as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:YaI s ev rec tail).
{ exact(conj A(conj C(Yqp t s ev rec _ _ Spill(proj1(YqF _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:Yzu s tail).
{ refine(Yf88 t s root stack ev rec tail hp N Full Hp(eq_sym Dom)_ _ _).
- intros low(h&PH&Bound);exists h;rewrite<-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p r a _ _ Bound;symmetry;apply Low;lia. }
refine(YgWh s t ev rec tail root stack bs tx msg fence first Chain N Prev(proj1 Live)Obs _ _ Extra Ptr(YgWg s t tx hp Hp ltac:(lia)Hi Key Dom Be Low)Old).
- intros region R;exact(Yjg s t _ _ _ _ _ region R Dom Be Glob Low).
- intros i I;unfold Yj;apply Low;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
  Lemma YgWt(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Yl z=Yl s ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwF,z)=(None,u) ->Yl t=Yl u ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo t ->exists ev rec,YE s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YwK ev rec s t.
Proof.
intros M Z Err Call T Post.
pose proof Post as(((B&_) &_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur& (ew&Empty) &_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS t ev rec Live)as Lo.
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact M).
destruct(Yh5 z u exn(proj1 Mz)Err Call)as(err&ls&last&v&_&Arg&Body&End).
set(en:=set_locals ls(dec_clock z))in*.
assert(E:Yl en=Yl s)by exact Z.
assert(Fin:Yl t=Yl last)by exact(eq_trans T End).
pose proof(f_equal globals Fin:globals t=globals last)as FT.
pose proof(f_equal globals E:globals en=globals s)as FE.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty"] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Mz)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);rewrite<-FT;exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);now rewrite<-FT).
assert(Em:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);now rewrite<-FT).
destruct(Yup en last ev rec err v Mz Em A Fr C Lo Gap Arg Body)as(Keys&Words).
destruct(YoS en last ev rec err v[]eq_refl Mz Em A C Fr Gap Arg Body)as(_&Away).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Byte&_).
assert(Dom:memaddrs t=memaddrs s)by(now rewrite(f_equal(@memaddrs _ _)Fin:memaddrs t=memaddrs last),D,(f_equal(@memaddrs _ _)E:memaddrs en=memaddrs s)).
assert(Be:be t=be s)by(now rewrite(f_equal(@be _ _)Fin:be t=be last),Byte,(f_equal(@be _ _)E:be en=be s)).
assert(Glob:forall k,List.In k Yy1 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite FT,<-FE;exact(Keys k I). }
assert(Low:forall a,w2n a<scratchStart ->memory t a=memory s a).
{ intros a H;rewrite(f_equal(@memory _ _)Fin:memory t=memory last),<- (f_equal(@memory _ _)E:memory en=memory s);now apply Words. }
assert(High:forall a,Ye3 ev rec a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal(@memory _ _)Fin:memory t=memory last),<- (f_equal(@memory _ _)E:memory en=memory s);now apply Away. }
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Obs:Yd9 s t ev rec).
{ intros a(Watch&Done);apply High;split;[|exact Done].
intros i I;apply YUD;[exact(Ydyg ev rec a Gap Watch)| |].
- change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;lia. }
unfold YE in A;rewrite FE in A,C.
exists ev,rec;refine(conj A(conj C(conj(conj Live Obs)(conj _(conj _(conj Dom(conj Be(conj Glob _)))))))).
3:{ intros a B;apply Low;lia. }
2:{ intros i I;exact(High _(proj2(YA9 ev rec i Fr Gap I))). }
- unfold Yj;apply High;split.
+intros i I Eq;apply Ydy in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgWu(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo:YfY start bs pl rows n bo arr tx log buf address msg fence first lo t ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YwK ev rec s t ->YDp bs tx msg fence first s ->YDp bs tx msg fence first t.
Proof.
intros Post A C((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low).
exact(YgWs start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C Et Ct Obs Ptr Extra Dom Be Glob Low).
Qed.
Lemma YgWv(start s t z u:S)exn bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Yl z=Yl s ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwF,z)=(None,u) ->Yl t=Yl u ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo t ->YDp bs tx msg fence first s ->YDp bs tx msg fence first t.
Proof.
intros M Z Err Call T Post.
destruct(YgWt start s t z u exn bs pl rows n bo arr tx log buf address msg fence first lo M Z Err Call T Post)as(ev&rec&A&C&W).
exact(YgWu start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C W).
Qed.
End Qbbw.
Module Qbbx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qex QZ QU QHj QjG QlC QN.
Open Scope N_scope.
Definition YgWw {F}(en:state 64 F)ev pm:Prop:=exists sender recipient,Ya en(strlit "caller")sender/\Ya en(strlit "to")recipient/\ (recipient=(ev+n2w 240)%w \/Yj en pm 32=panSem.Word recipient).
Lemma YgWx {F}(s:state 64 F)op ev pm vs p ls rt: (op=244 \/op=250) ->Ya s(strlit "msg")pm -> (op=250 ->Ya s(strlit "to")(ev+n2w 240)%w) ->extra.OPT_MMAP(eval s)(fst(Ylj(Ypn op)))=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->YgWw(set_locals ls(dec_clock s))ev pm.
Proof.
intros Op PM To Eval L.
assert(Fourth:List.nth_error(fst(Ylj(Ypn op)))4=Some(if op=?244 then panLang.Load One(increment(strlit "msg")(n2w 32))else Var Local(strlit "to")))by(destruct Op as[->| ->];reflexivity).
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdDd in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as<- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(Qex.mmap_nth _ _ _ _ _ Eval Fourth)as(rv& [= <-] &Value).
destruct Op as[->| ->].
- right;change(eval s(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some(ValWord recipient))in Value.
cbn[eval]in Value;rewrite(Ybh _ _ _ _ PM)in Value.
cbn[ValWord mem_load mem_load_f]in Value.
destruct(classical_dec _)in Value;destruct(is_wf_shape _ _)in Value;try discriminate Value.
injection Value as H;exact H.
- left;specialize(To eq_refl);change(Ya s(strlit "to")recipient)in Value.
unfold Ya in*;rewrite To in Value;now injection Value.
Qed.
End Qbbx.
Module Qbby.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOP QZ Q6U QT QU Qlf Qaa Qao QaG QfE QaN QQ QjG QRJ Qbn Qos QlC QN Qc2 QiN QCE Qn1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgWy {F} ev name tgt(u:state 64 F)n:forall p tail s bound,paid_chain n p=Some tail ->caller_path YgO tgt u p s ->mapped s ->YH ev ->YE s ev -> (bound=true ->Ya s name(ev+n2w 240)%w) ->exists z,caller_path YgO tgt u tail z/\mapped z/\YE z ev/\ (forall a,Yfxz ev a ->memory z a=memory s a) /\ (scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>destruct(YsD f)as[cost|]eqn:Price;[|discriminate Cut];assert(Off:YgO(DecCall key sh f args q)=false)by(cbn[YgO];destruct(bool_decide(f=strlit "generic_call"))eqn:Bad;[|reflexivity];apply bool_decide_spec in Bad;rewrite Bad in Price;discriminate Price);destruct(Yb51 _ _ _ _ _ _ _ _ _ Off Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);set(y:=set_var key val(set_locals(locals s)mid))in*;assert(Bind:Yyp s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);destruct(Yfy0 s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);pose proof(YdDr name s y ev bound key f args M Ev Bind Prev)as Track;destruct(IH q tail y(YdDq name bound key f)Cut Next(YI _ _ _ _ Run M)Fr Ey Track)as(z&PathZ&Mz&Ez&KeepZ&KeyZ);exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _)))); [intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]end.
Qed.
Definition YgWz op:=match Ypn op with Dec _ _ _ q=>q|p=>p end.
Lemma YgX0 op:(op=244 \/op=250) ->paid_chain 7(Yh(Yax op))=Some(Ypn op) /\ Ypn op=Dec(strlit "msg")One(YgT 112)(YgWz op) /\ spine_keeps(strlit "msg")YgO(YgWz op)=true/\ (op=250 ->scanned_to(strlit "to")7(Yh(Yax op))false=true/\ spine_keeps(strlit "to")YgO(YgWz op)=true).
Proof. intros[->| ->];vm_compute;repeat split;intros;try reflexivity;discriminate. Qed.
Lemma YgX1 ev:YH ev ->Yfxz ev(ev+n2w 112)%w.
Proof.
intros(_&Fit&_);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yo in E by lia;lia.
- left;rewrite Yo by lia;lia.
Qed.
Lemma YgX2 {F}(h u:state 64 F)ev op tgt: (op=244 \/op=250) ->mapped h ->YH ev ->YE h ev ->caller_path YgO tgt u(Yh(Yax op))h ->exists pm,Yj h ev 112=panSem.Word pm/\Ya u(strlit "msg")pm/\ (op=250 ->Ya u(strlit "to")(ev+n2w 240)%w).
Proof.
intros Op M Fr Ev Path.
destruct(YgX0 op Op)as(Cut&Sh&KeepMsg&Scan).
destruct(YgWy ev(strlit "to")tgt u 7 _ _ h false Cut Path M Fr Ev ltac:(discriminate))as(z&Here&Mz&Ez&Keep&Mask).
rewrite Sh in Here.
destruct(YWr _ _ _ _ _ _ _ _ Here eq_refl)as(v&Read&Rest).
destruct(Yj h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yj z ev 112=panSem.Word pm)by(unfold Yj;rewrite Keep by exact(YgX1 ev Fr);exact Ptr).
rewrite(Ye1 z ev 112 pm Ez(Ycm z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as<-.
exists pm;split;[reflexivity|split].
- unfold Ya;rewrite(YejA _ _ _ _ _ _ Rest KeepMsg);apply YfPl.
- intro Static;destruct(Scan Static)as(Test&Kept).
unfold Ya;rewrite(YejA _ _ _ _ _ _ Rest Kept).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Mask Test).
Qed.
End Qbby.
Module Qbbz.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbbx Qbby Qcz QBO QjN QZ QT QU Qao QaG QHj QfE QGa QaN QQ QjG Qax Qac QaA Qqr QJ Qab Qaj QlC Qa4 QN.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Theorem YgX3 {F} op(p:prog 64)(s t:state 64 F)ret:p=Yh(Yax op) ->(op=244 \/op=250) ->fst(Ylj p)=fst(Ylj(Ypn op)) ->prefix_target YgO[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj p))after_started) ->mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists pre en mid flag post fin,evaluate(Ydz p,s)=(None,pre) /\Yx pre=Yx en/\ reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\ (forall ev,YH ev ->YE s ev ->exists pm,Yj s ev 112=panSem.Word pm/\YgWw en ev pm) /\ Ymy en/\ (flag=ValWord(n2w 1) ->Yl t=Yl mid) /\ Yl post=Yl mid/\mapped post/\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Decl Kind Actual Cut M Run.
destruct(Yg9 _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(Ykm _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Ymy(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(Ymf _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdDf op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(Ymf _ _ _ _ Site),(proj1 M)in Fn;apply Yaog in Fn;subst b.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(End:Yl t=Yl fin).
{ destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[|split;[exact Q|split]]]]]].
- intros ev Fr Active.
rewrite Decl in Path.
destruct(YgX2 s site ev op _ Kind M Fr Active Path)as(pm&Slot&Key&To).
exists pm;split;[exact Slot|].
rewrite Actual in Args;rewrite(Ymf _ _ _ _ Site),(proj1 M)in Look.
exact(YgWx site op ev pm vs _ ls rt Kind Key To Args Look).
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.
End Qbbz.
Module Qbc0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbbv QbYi QZ Ql5 Qsp QBY QbZ Qaa Qao Qam Qbj Q6L QbDu Qqf QQ QfH Quz Qac QN Qld QbDz Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Raised.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YgX4(s t:S)err:mapped s ->YaB s ev rec ->evaluate(YRO,s)=(Some(Exception evm_tag err),t) ->YwK ev rec s t.
Proof.
intros M Live Run;rewrite reject_refund_shape in Run.
destruct(YGH(Yvj 64 "gas")_ s t err(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGH(Yvj 72 "reservoir")_ u t err(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGH Yqy _ v t err(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(YgWo ev rec Fr Gap s u(YfK(strlit "ev")64)(Op asm.Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Live A)as Wu.
pose proof(YgWo ev rec Fr Gap u v(YfK(strlit "ev")72)(Op asm.Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl(proj1(proj1 Wu))B)as Wv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YgWp ev rec Fr Gap v w Mv(proj1(proj1 Wv))Cond)as Ww.
pose proof(YgWm ev rec Fr Gap YJ0 w t 2 _ reject_push_effect(YI _ _ _ _ Cond Mv) (proj1(proj1 Ww))Push eq_refl)as Wl.
exact(Yxp ev rec _ _ _(Yxp ev rec _ _ _ Wu Wv)(Yxp ev rec _ _ _ Ww Wl)).
Qed.
Lemma YgX5(s t:S)err:mapped s ->Y7 s ->YaB s ev rec ->evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->YwK ev rec s t.
Proof.
intros M Ga Live Run.
pose proof Live as((Ev&Cur& (empty&Empty) &_) &_).
destruct(YfQZ s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Wu:YwK ev rec s u).
{ apply(YgWn ev rec Fr Gap s u Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _ At)| |exact Live].
intros addr Safe;apply Mem;intros i I;apply Safe;cbn[Ykb List.In]in*;tauto. }
enough(W:YwK ev rec u last).
{ exact(Yxp ev rec _ _ _ Wu(Yxp ev rec _ _ _ W(YKZ ev rec last t End(proj1(proj1 W))))). }
destruct Cases as[->| ->];[exact(YgX4 u last err Mu(proj1(proj1 Wu))Branch)|].
assert(Gu:Y7 u)by(unfold Y7,YaH in*;rewrite Gl;exact Ga).
pose proof(proj1(proj1 Wu))as Sx.
assert(Ar:child_arena u rec).
{ destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) & (b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YgQV u last rec err Mu Gu Ar Branch)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Branch)as(Dom&_&Be&_).
refine(conj(Yfwp u last u ev rec err Mu Fr Gap Gu Ar(conj Sx(fun _ _=>eq_refl))Branch) (conj _(conj _(conj Dom(conj Be(conj _ _)))))).
- unfold Yj;apply Words;right;pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;unfold Yj;apply Words;right;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros a H;apply Words;left;lia.
Qed.
End Raised.
End Qbc0.
Module Qbc1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbbz Qbbx Qbc0 Qas QaF QDT Qbbq Qbbw Qbbs Qbbv QbXD Qnf QbWm QbYd Qb1 QZ QT QbZ Qao Qbj QaG QfE QGa QbDy QaN QQ QjG Qbd Qac Qh3 Qqr QJ Qab Qaj QlC QN Qld.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgX6 bs tx msg fence first(s:S):Prop:=YDp bs tx msg fence first s/\ exists ev rec,YH ev/\w2n rec+104<=w2n ev/\YaB s ev rec.
Lemma YgX7 bs tx msg fence first(s t:S):Yx s=Yx t ->memaddrs t=memaddrs s ->be t=be s ->YgX6 bs tx msg fence first s ->YgX6 bs tx msg fence first t.
Proof.
intros Eq D B(Old&e&r&Fr&Gap&Stack).
split.
- pose proof(f_equal fst(eq_sym Eq):memory t=memory s)as Mem.
pose proof(f_equal snd(eq_sym Eq):globals t=globals s)as Gl.
destruct Old as(Loc&Marks&Saved&Links).
refine(conj _(conj(Y7T s t tx(eq_sym Eq)D B Marks)(conj _ _))).
+intros ev A;unfold YE in A;rewrite Gl in A.
unfold Yy7,Yj;rewrite Mem;exact(Loc ev A).
+intros rec p(ev&top&tail& (A&C&Ch) &Edge).
rewrite Gl in A,C.
pose proof(YhJ t s _ _ _(eq_sym Mem)Ch)as Sp.
destruct(Saved rec p(ex_intro _ ev(ex_intro _ top(ex_intro _ tail(conj(conj A(conj C Sp))Edge)))))as((L&Out&Res) &Target).
split;[|unfold Yy7,Yj;rewrite Mem;exact Target].
split;[exact(Yoq s t p msg Mem L)|split;[now rewrite Mem|]].
intros l data cap;unfold Yj;rewrite Mem;intros Slot Ptr Size Fit Low.
destruct(Res l data cap Slot Ptr Size Fit Low)as(Above&owns&Rt&O).
exact(conj Above(ex_intro _ owns(conj(YSW s t _ _ _ _ _ _ Rt(eq_sym Eq)D B)O))).
+intros ev top tail(A&C&Ch);rewrite Gl in A,C.
unfold creation_pairs,Yj;rewrite Mem.
exact(Links ev top tail(conj A(conj C(YhJ t s _ _ _(eq_sym Mem)Ch)))).
- exists e,r;exact(conj Fr(conj Gap(Yey s t e r(eq_sym Eq)Stack))).
Qed.
  Definition YgX8 bs tx msg fence first(h y:S)op:Prop:=let body:=Yh(Yax op)in exists pre en mid flag,evaluate(Ydz body,h)=(None,pre) /\ Yx pre=Yx en/\reached body h Ybm en/\ evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\ (forall ev,YH ev ->YE h ev ->exists pm,Yj h ev 112=panSem.Word pm/\YgWw en ev pm) /\ Ymy en/\ (~YgX6 bs tx msg fence first pre \/ (flag=ValWord(n2w 1) /\Yl y=Yl mid/\YgX6 bs tx msg fence first en/\ ~YDp bs tx msg fence first mid)).
Lemma YgX9(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) ->Yl y=Yl t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y -> ~YDp bs tx msg fence first y ->YgX8 bs tx msg fence first h y op.
Proof.
intros M Op Run Exit Post Bad.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Ylj body)=fst(Ylj(Ypn op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgO[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj body))QGa.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YgX3 op body h t value eq_refl Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&Call&Recipient&Qg&One&Fp&Mp&Tail&End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Recipient(conj Qg _)))))).
destruct(classic(YgX6 bs tx msg fence first pre))as[Ready|Missing];[right|now left].
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(YgX7 bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- pose proof(eq_trans Exit(One H))as F.
exact(conj H(conj F(conj New(fun Ok=>Bad(YgWf bs tx msg fence first mid y F Ok))))).
- exfalso;apply Bad.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C& (empty&Empty) &_).
pose proof(YgQN en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
destruct(YgWr ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))as((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low).
exact(YgWs start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C Et Ct Obs Ptr Extra Dom Be Glob Low Old).
Qed.
Definition YgXA bs tx msg fence first(h t:S)op exn:Prop:=let body:=Yh(Yax op)in let err:=Some(Exception(strlit "EvmErr")exn)in(evaluate(Ydz body,h)=(err,t) /\~YgX6 bs tx msg fence first t) \/exists pre en mid,evaluate(Ydz body,h)=(None,pre) /\ Yx pre=Yx en/\reached body h Ybm en/\ Ymy en/\evaluate(Ybm,en)=(err,mid) /\ Yl t=Yl mid/\~YgX6 bs tx msg fence first pre.
Lemma YgXB(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) -> (forall en,reached(Yh(Yax op))h Ybm en ->Y7 en) ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwF,z)=(None,u) ->Yl y=Yl u ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y -> ~YDp bs tx msg fence first y ->YgXA bs tx msg fence first h t op exn.
Proof.
intros M Op Run Arena Z Err Catch Fin Post Bad.
pose proof(YI _ _ _ _ Run M)as Mt.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Ylj body)=fst(Ylj(Ypn op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgO[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj body))QGa.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YfQY op body h t exn Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&R&Qg&Call&End)].
- left;split;[exact Early|].
intros(Old&_);apply Bad.
exact(YgWv start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post Old).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
intro Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(YgX7 bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C&_).
pose proof(YgX5 ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YKZ ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YgWt start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(e&r&Et&Ct&Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev&Cur&_).
unfold YE in Et,Ev;rewrite Ev in Et;injection Et as<-;rewrite Cur in Ct;injection Ct as<-.
apply Bad;exact(YgWu start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post A C(Yxp ev rec _ _ _ W(Yxp ev rec _ _ _ Wt Wy))Old).
Qed.
End Qbc1.
Module Qbc2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbO QT QU QbFB QaF FrameIterationWork QbU Qam QfE QbF8 QQ Qbd QaA Qb9 QJ Qab QgM QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YyT(s y:S)(Q:N->S->S->option(result 64)->Prop):Prop:=exists pc(b:word 8)h t r,let en:=Ybg(YaX s)pc in let op:=w2n b in let body:=Yh(Yax op)in eval s(Ybb(strlit "ev")0)=Some pc/\ eval en Yar=Some(ValWord(w2w b)) /\ ~Ye5 en b/\ ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) /\ reached YR s Yz en/\reached Yz en body h/\ Yl h=Yl s/\evaluate(body,h)=(r,t) /\Q op h t r/\ ((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/ (exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YwF,z)=(None,u) /\Yl y=Yl u)).
Lemma YgXC(x y:S):mapped x ->YVL x y ->YyT x y(fun _ _ _ _=>True).
Proof.
intros M(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End).
set(s:=Ybg(YaX x)pc)in*.
set(op:=w2n b)in*.
change(mapped s)in M.
assert(K:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by tauto.
destruct(YaD YF Yz s)as(j&W).
pose proof(Yix _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgS s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXi _ s _ z op rv C Cen Hop DL Run)|exact(YfXQ _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exists pc,b,h,t,(Some(panSem.Return v)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr(conj I _))))))))).
left;exists v;split;[reflexivity|now rewrite End].
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXj _ s _ z op exn C Cen Hop DL Run)|exact(YfXR _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
exists pc,b,h,t,(Some(Exception(strlit "EvmErr")exn)).
refine(conj Pc(conj Fetch(conj Price(conj K(conj Site(conj At(conj En(conj Hr(conj I _))))))))).
right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.
Import Qbbs Qbbw Qnf.
Import Qbc1 Qld Qas QY.
Definition YgXD bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=let P:=YDp bs tx msg fence first in P h/\~P t/\ ((op=244 \/op=250) -> (exists value,r=Some(panSem.Return value) /\YgX8 bs tx msg fence first h y op) \/ (exists exn,r=Some(Exception(strlit "EvmErr")exn) /\YgXA bs tx msg fence first h t op exn)).
Lemma YgXE(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped x ->YVL x y ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR x Ybm en ->Y7 en) ->let P:=YDp bs tx msg fence first in P x ->~P y ->YyT x y(YgXD bs tx msg fence first y).
Proof.
intros M Launch Post Arena P Good Bad.
destruct(YgXC x y M Launch)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr&_&Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
split;[exact(YgWf bs tx msg fence first x h En Good)|].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
assert(Lost:~P t).
{ intro Ok;apply Bad.
destruct Suffix as[(v&_&Fin)|(exn&z&u&_&Z&Err&Catch&Fin)].
- exact(YgWf bs tx msg fence first t y Fin Ok).
- exact(YgWv start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo(YI _ _ _ _ Hr Mh)Z Err Catch Fin Post Ok). }
split;[exact Lost|intro Op].
destruct Suffix as[(v& -> &Fin)|(exn&z&u& -> &Z&Err&Catch&Fin)].
- left;exists v;split;[reflexivity|].
exact(YgX9 start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr Fin Post Bad).
- right;exists exn;split;[reflexivity|].
exact(YgXB start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo Mh Op Hr(fun en R=>Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Z Err Catch Fin Post Bad).
Qed.
End Qbc2.
Module Qbc3.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qao QaG QaN QQ QRJ Qos QN QCE Qn1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbOP.
Fixpoint chain_clear(mark:prog 64->bool) (n:nat)(p:prog 64):bool:=match n,p with|O,_=>true|S k,DecCall _ _ _ _ q=>negb(mark p)&&chain_clear mark k q|_,_=>false end.
Lemma YgXF {F} mark ev name tgt(u:state 64 F)n:forall p tail s bound,paid_chain n p=Some tail ->chain_clear mark n p=true ->caller_path mark tgt u p s ->mapped s ->YH ev ->YE s ev -> (bound=true ->Ya s name(ev+n2w 240)%w) ->exists z,caller_path mark tgt u tail z/\mapped z/\YE z ev/\ (forall a,Yfxz ev a ->memory z a=memory s a) /\ (scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Clean Path M Fr Ev Prev.
- injection Cut as<-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
cbn[chain_clear]in Clean;apply andb_true_iff in Clean as[Off Clean];apply negb_true_iff in Off.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>destruct(YsD f)as[cost|]eqn:Price;[|discriminate Cut];destruct(Yb51 _ _ _ _ _ _ _ _ _ Off Path)as(pc&ls&rt&val&mid& (vs&Args&Look&_) &Run&Next);set(y:=set_var key val(set_locals(locals s)mid))in*;assert(Bind:Yyp s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);destruct(Yfy0 s y key f args ev cost Price M Fr Ev Bind)as(Ey&Keep);pose proof(YdDr name s y ev bound key f args M Ev Bind Prev)as Track;destruct(IH q tail y(YdDq name bound key f)Cut Clean Next(YI _ _ _ _ Run M)Fr Ey Track)as(z&PathZ&Mz&Ez&KeepZ&KeyZ);exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _)))); [intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]end.
Qed.
End Qbc3.
