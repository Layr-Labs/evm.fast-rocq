From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0006 ProofBatch0002 ProofBatch0011 ProofBatch0046 ProofBatch0047 ProofBatch0010 ProofBatch0005 ProofBatch0001 ProofBatch0060 ProofBatch0021 ProofBatch0067 ProofBatch0029 ProofBatch0059 ProofBatch0039 ProofBatch0007 ProofBatch0040 ProofBatch0012 ProofBatch0013 ProofBatch0023 ProofBatch0068 ProofBatch0024 ProofBatch0069 ProofBatch0051 ProofBatch0028 ProofBatch0037 ProofBatch0026 ProofBatch0036 ProofBatch0035 ProofBatch0025 ProofBatch0054 ProofBatch0044 ProofBatch0045 ProofBatch0055 ProofBatch0038 ProofBatch0034 ProofBatch0052 ProofBatch0041 ProofBatch0053 ProofBatch0049 ProofBatch0009 ProofBatch0057 ProofBatch0018 ProofBatch0056 ProofBatch0032 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0065 ProofBatch0063 ProofBatch0058 ProofBatch0062 ProofBatch0061 ProofBatch0004.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
Module QavB.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QES Qag.
Local Opaque guestAst.
Import QCz QG QcH Qau Qac Qatk Qato QdO QauR QiL.
Theorem YeCu {F}(start s t:state 64 F)hp tab segments records zones key ptr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_bal_ensure_account)s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists stop more rs zs,aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\rs ptr/\ (forall b len,segments b len ->more b len) /\Ye3j s t segments/\YpJ hp segments records zones more rs zs/\YcW t stop tab more rs zs.
Proof.
intros M Base Enter(H&Name&Floor&Bounds&Index&Lists)Al High Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Ye8s s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&_).
pose proof(Ye8o s tab hp Ms Layout)as Low.
destruct(Ye9s start s t hp tab key ptr segments records zones M Base Enter H Al High ltac:(unfold sourceBase in Low;lia)Name Key Index Lists Bounds Query Fit Run)as(stop&more&rs&zs&Ptr&Align&Grow&Ext&Sized&Next&Post&Member&Progress&Kept).
exists stop,more,rs,zs;split;[exact Align|split;[exact Grow|split;[exact Member|split;[exact Ext|split;[exact Kept|split;[exact Progress|]]]]]].
split;[exact Ptr|split;[|exact(conj Floor(conj Sized(conj Next Post)))]].
rewrite(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_bal_ensure_account,s)(proj1 Ms)eq_refl _ _ Run);exact Name.
Qed.
End QavB.
Module QavC.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import QG QcH Qau Qac QdO QavB Ql7 Qfv Qda Qbg QiL.
Lemma bound_account_scalar {F}(s t mid:state 64 F)q key vs b ls rt val rv:extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_&&_)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Theorem YeCv {F}(start s t:state 64 F)q hp tab segments records zones key rv:let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->evaluate(root,s)=(Some(panSem.Return rv),t) ->exists caller last ptr stop more rs zs,reached QG.entry_call start q caller/\evaluate(q,caller)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya caller(strlit "ad")ptr/\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\ aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\rs ptr/\YpJ hp segments records zones more rs zs/\YcW caller stop tab more rs zs.
Proof.
intros root M Base Enter Dir Al Hi Key Query Fit Run.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs&b&ls&rt&val&mid&last&Args&Look&At&Call&Post&Tail&Exit&Tick).
destruct(bound_account_scalar s t mid q(strlit "ad")vs b ls rt val rv Args Look Call Run)as(ptr& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:YcW entry hp tab segments records zones)by(exact(YuX s entry hp tab segments records zones eq_refl Dir)).
destruct(YeCu start entry mid hp tab segments records zones key ptr M Base At D Al Hi eq_refl Query Fit Call)as(stop&more&rs&zs&Align&Grow&Member&Ext&Kept&Progress&After).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
exists caller,last,ptr,stop,more,rs,zs;split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YaS|split]]]].
- intros x N;unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj Grow(conj Member(conj Progress(YuX mid caller stop tab more rs zs eq_refl After))))).
Qed.
End QavC.
Module QavD.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qbe Qr7 QaA QaQ QJ Qbj Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qas5 QCf QdO Qatg Qda Qdd Ql7 Q2p Qauu Qap Qbj QaA QuI QeL.
Lemma YeCw {F}(s t:state 64 F)hp tab segments records zones k ad idx rv:mapped s ->YcW s hp tab segments records zones ->records ad ->eval s(RField 1(loc "m"))=Some(ValWord ad) ->Ya s(strlit "which")(n2w(Yvu k)) ->Ya s(strlit "esz")(n2w(YtM k)) ->Ya s(strlit "idx")idx ->evaluate(YeCK false,s)=(Some(panSem.Return rv),t) ->YcW t hp tab segments records zones.
Proof.
intros M Dir A Read Off Width Id Run.
destruct(YdO _ _ _ _ _(YnG(YeCB false)eq_refl)Run)as(u&Step&End).
destruct(Ydh s u None(strlit "bal_list_remove_idx")(YeCA false)Step)as(b&ls&sh&v&fin& (vs&Args&Look&Tick) &Call&Frame&Local).
change(extra.OPT_MMAP(eval s)[panLang.Load One(Op Add[RField 1(loc "m");loc "which"]);loc "esz";loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "esz")=Some(ValWord(n2w(YtM k))))in Width;change(eval s(loc "idx")=Some(ValWord idx))in Id;rewrite Width,Id in Args.
destruct(eval s(panLang.Load One _))as[out|]eqn:E in Args;[|discriminate];injection Args as<-.
destruct(YgT _ _ _ E)as(l& ->).
destruct(Yb5n s _ l E)as(a&Addr&_&Cell);destruct(YB5 s _ _ _ Addr)as(p&delta&P&D&Eq).
rewrite Read in P;injection P as<-;change(eval s(loc "which")=Some(ValWord(n2w(Yvu k))))in Off;rewrite Off in D;injection D as<-;injection Eq as ->.
assert(Decl:FLOOKUP Yi(strlit "bal_list_remove_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_list_remove_idx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
pose proof(Ye9w entry fin hp tab segments records zones ad k l v(YuX s entry hp tab segments records zones eq_refl Dir)A Cell M eq_refl eq_refl Call)as Final.
change(evaluate(panLang.Return(Const(n2w 0)),u)=(Some(panSem.Return rv),t))in End;rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
exact(YuX fin(empty_locals u)hp tab segments records zones Frame Final).
Qed.
End QavD.
Module QavE.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import Qvg.
Local Opaque guestAst.
Import Qas5 QCf QdO Qatg Qac Qda Qdd Qfv Ql7 Q2p Qap QavD Qvg QFU Qab Qato.
Theorem YeCx {F}(s t:state 64 F)hp tab segments records zones k key idx rv:mapped s ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yvu k)) ->Ya s(strlit "esz")(n2w(YtM k)) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->YcW t hp tab segments records zones.
Proof.
intros M Dir Key Off Width Id Run;pose proof Dir as(H&Name&Floor&Bounds&Index&Lists).
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root(YeCM false)s)Run)as(vs&b&ls&rt&val&z&last&Args&Look&GetAt&Call&At&Tail&Exit&Tick).
cbn[YeCF YeCG extra.OPT_MMAP loc eval]in Args;rewrite Name,Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(get:=en)in*end.
pose proof(Ysl get z _(proj1 M)Call)as Fr.
destruct(YHP _ _ _ Call)as[->|(st&v&Site&LoadedValue& ->)].
- lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold entry;cbn[YeCE set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeCL evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeCI false))in Tail;cbn[YeCI YeCE YeCH evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(panLang.Return(Const(n2w 0)),entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeCK false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;injection Tail as _<-.
apply(YuX s t hp tab segments records zones);[rewrite Exit;exact Fr|exact Dir].
- destruct(YgT _ _ _ LoadedValue)as(ad& ->).
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Row:FLOOKUP(locals entry)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 1);ValWord ad]))by(unfold entry;cbn[YeCE set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[YeCL evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(YeCI false))in Tail;cbn[YeCI YeCE YeCH evaluate_body eval]in Tail;rewrite Row in Tail.
change(match evaluate(Skip,entry)with|(Some _ as res,u)=>(res,u)|(None,u)=>evaluate(YeCK false,u)end=(Some(panSem.Return rv),last))in Tail.
rewrite(evaluate_eqn Skip)in Tail;change(evaluate(YeCK false,entry)=(Some(panSem.Return rv),last))in Tail.
destruct(Ye8s s hp tab 20 24 segments(fun _ p=>records p)Index)as(Layout&Values).
pose proof(YJ0 get z tab key ad records(proj1 M)eq_refl eq_refl Values Call)as A.
assert(Local:forall x,x<>strlit "m" ->FLOOKUP(locals entry)x=FLOOKUP(locals s)x)by(intros x N;unfold entry;cbn[YeCE set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
apply(YuX last t hp tab segments records zones Exit).
refine(YeCw entry last hp tab segments records zones k ad idx rv(path_mapped _ _ _ _ M At) (YuX s entry hp tab segments records zones Fr Dir)A _ _ _ _ Tail).
+cbn[eval loc];rewrite Row;reflexivity.
+unfold Ya;rewrite Local by discriminate;exact Off.
+unfold Ya;rewrite Local by discriminate;exact Width.
+unfold Ya;rewrite Local by discriminate;exact Id.
Qed.
End QavE.
Module QavF.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qax QQ Qad Qbe Qr7 QaQ QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Ql7 QavC Qac QcH Qda Qep Qdd.
Definition account_row_pair kind k:=(kind=BalanceRow/\k=BalanceList) \/(kind=CodeRow/\k=CodeList).
Import QiL.
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:account_row_pair kind k ->Ya s(strlit "ad")ptr ->evaluate(Y0J kind,s)=(Some(panSem.Return rv),t) ->exists l,eval s(Ye8d kind)=Some(ValWord l) /\Yl s ptr(Yvu k)=Word l.
Proof.
intros Pair Ad Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&mid&last&Args&Rest).
change(extra.OPT_MMAP(eval s)[Ye8d kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Ye8d kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(YgT _ _ _ E)as(l& ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(YMg s _ _ l E)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-;exact Cell.
Qed.
Theorem YeCy {F}kind k(start s t:state 64 F)hp tab segments records zones key idx rv:account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh(Ye8c kind))s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Yh(Ye8c kind),s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\YpJ hp segments records zones more rs zs/\YcW t stop tab more rs zs.
Proof.
intros Pair M Base At Dir Al High Key Query Fit I V Run.
assert(Body:Yh(Ye8c kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Y0J kind))by(destruct Pair as[(-> &_)|(-> &_)];reflexivity).
rewrite Body in At,Run.
destruct(YeCv start s t(Y0J kind)hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l&Arg&Cell).
assert(Id:Ya caller(strlit "idx")idx)by(unfold Ya;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> &_)|(-> &_)].
- destruct V as(w&Val&Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c&len&C&L);exists c,len;unfold Ya;rewrite !Locals by discriminate;auto. }
destruct(Ye9u kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity) (path_mapped _ _ _ _ M Here)(proj2 Grow)Arg Id Values Tail)as(stop&more&fresh&Room&Second&End).
exists stop,more,rs,fresh;split;[lia|split;[eapply Ye9f;[exact(proj1 Grow)|exact First|exact Second]|]];exact(YuX last t stop tab more rs fresh Exit End).
Qed.
End QavF.
Module QavG.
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
Import QN QT QU Qa1 Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qau QCf QdO Qatg Ql7 QavC Qac QcH Qep Qdd Qbg Qas5 QaM QiL.
Theorem YeCz {F}(start s t:state 64 F)hp tab segments records zones key idx val rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_nonce_change)s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\YpJ hp segments records zones more rs zs/\YcW t stop tab more rs zs.
Proof.
intros M Base At Dir Al High Key Query Fit I V Run.
destruct(YeCv start s t _ hp tab segments records zones key rv M Base At Dir Al High Key Query Fit Run)as(caller&last&ptr&mid&seg&rs&zs&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&Read&Rest& ->);destruct(YgT _ _ _ Read)as(l& ->).
destruct(YMg caller _ _ l Read)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in*end.
assert(Same:Yj scan=Yj caller)by reflexivity.
assert(D:YcW scan mid tab seg rs zs)by(exact(YuX caller scan mid tab seg rs zs Same Next)).
assert(Id:Ya scan(strlit "idx")idx/\Ya scan(strlit "new_nonce")val).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(Ye9v scan u mid tab seg rs zs ptr l idx val rv D Member Cell(path_mapped _ _ _ _ M Here)(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest)as(stop&more&fresh&Room&Second&End).
exists stop,more,rs,fresh;split;[lia|split;[eapply Ye9f;[exact(proj1 Grow)|exact First|exact Second]|]].
apply(YuX u t stop tab more rs fresh);[rewrite Exit;reflexivity|exact End].
Qed.
End QavG.
Module QavH.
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
Import Qda QN QT QJ Qaf QcT Qav QbU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition account_change_args off width:list(exp 64):=[loc "addr";Const(n2w off);Const(n2w width);loc "idx"].
Definition account_change_call off width:=Call(Some(None,None))(strlit "bal_remove_change")(account_change_args off width).
Import Qav4 Qatg.
Definition YeD0(p:prog 64):N:=match p with|DecCall _ One f _(DecCall _ One g[panLang.Load _ _;Const w;_]_)=>if bool_decide(f=strlit "bal_ensure_account" /\g=strlit "lst_upsert_idx")then if bool_decide(w=n2w 40)then 1 else if bool_decide(w=n2w 24)then 2 else 0 else 0|DecCall _ One f _(Dec n _(panLang.Load _ _) (Dec _ _ _(Dec _ _ _ _)))=>if bool_decide(f=strlit "bal_ensure_account" /\n=strlit "l")then 3 else 0|_=>if YeCf p then 4 else 0 end.
Definition YeD1(body p:prog 64):=negb(YeD0 p=?0) &&(YeD0 p=?YeD0 body).
Definition YeD2(name:funname)(body:prog 64):=forallb(Yrq(YeD1 body)(fun f=>bool_decide(f=name)))(functions guestAst) &&forallb(YaD(Yiw(YeD1 body)(fun _=>false))(fun _=>true))(functions guestAst) &&excludes_site(Yiw(YeD1 body)(fun _=>false))(fun _=>true)YaY&&negb(YeD1 body YaY) &&YeD1 body body.
Example vector_origin_checks:YeD2(strlit "add_balance_change")(Yh guestFn_add_balance_change)=true/\ YeD2(strlit "add_nonce_change")(Yh guestFn_add_nonce_change)=true/\ YeD2(strlit "add_code_change")(Yh guestFn_add_code_change)=true/\ YeD2(strlit "bal_remove_change")(Yh guestFn_bal_remove_change)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YeD3 {F}name body(before en:state 64 F):YeD2 name body=true ->code before=Yi ->reached YaY before body en ->exists vs ls rt,lookup_code Yi name vs=Some(body,(ls,rt)) /\locals en=ls.
Proof.
intros Check C At;unfold YeD2 in Check;repeat rewrite Bool.andb_true_iff in Check;destruct Check as((((D&Parents) &Safe) &Off) &Yes);apply negb_true_iff in Off.
destruct(Ygm(YeD1 body)(fun _=>false)(fun f=>bool_decide(f=name))D Parents YaY before en body C Safe Off At Yes)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;exists vals,ls,rt;rewrite(YN _ _ C _ _ Visit)in Look;auto.
Qed.
End QavH.
Module QavI.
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
Import QN QT QJ QU QbU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qatg QavH QbX.
Import list.
Ltac vector_lookup_types Look Locals Decl:=revert Locals;unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool eqn:OK in Look;[|discriminate Look];apply Bool.andb_true_iff in OK as[_ Rel];apply bool_decide_spec in Rel;repeat match type of Rel with list.LIST_REL _(_::_)_=>inversion Rel;subst;clear Rel;match goal with H:list.LIST_REL _ _ _|-_=>rename H into Rel end end;inversion Rel;subst;clear Rel;injection Look as<-;let Loc:=fresh in intro Loc;unfold Ya;rewrite Loc;cbn[snd]in*;repeat match goal with H:One=shape_of ?x|- _=>destruct(YfI x(eq_sym H))as[? ->];clear H end.
Lemma YeD4 {F}(before en:state 64 F):code before=Yi ->reached YaY before(Yh guestFn_add_balance_change)en ->exists key idx,Ya en(strlit "addr")key/\Ya en(strlit "idx")idx/\row_values BalanceRow en.
Proof.
intros C At;destruct(YeD3 _ _ before en(proj1 vector_origin_checks)C At)as(vs&ls&rt&Look&Locals).
assert(Decl:FLOOKUP Yi(strlit "add_balance_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "post_balance",Comb[One;One;One;One])],(Yh guestFn_add_balance_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma YeD5 {F}(before en:state 64 F):code before=Yi ->reached YaY before(Yh guestFn_add_nonce_change)en ->exists key idx val,Ya en(strlit "addr")key/\Ya en(strlit "idx")idx/\Ya en(strlit "new_nonce")val.
Proof.
intros C At;destruct(YeD3 _ _ before en(proj1(proj2 vector_origin_checks))C At)as(vs&ls&rt&Look&Locals).
assert(Decl:FLOOKUP Yi(strlit "add_nonce_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "new_nonce",One)],(Yh guestFn_add_nonce_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma YeD6 {F}(before en:state 64 F):code before=Yi ->reached YaY before(Yh guestFn_add_code_change)en ->exists key idx,Ya en(strlit "addr")key/\Ya en(strlit "idx")idx/\row_values CodeRow en.
Proof.
intros C At;destruct(YeD3 _ _ before en(proj1(proj2(proj2 vector_origin_checks)))C At)as(vs&ls&rt&Look&Locals).
assert(Decl:FLOOKUP Yi(strlit "add_code_change")=Some([(strlit "addr",One);(strlit "idx",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_add_code_change,One)))by(vm_compute;reflexivity).
unfold row_values;vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
Lemma YeD7 {F}(before en:state 64 F):code before=Yi ->reached YaY before(Yh guestFn_bal_remove_change)en ->exists key idx,Ya en(strlit "addr")key/\Ya en(strlit "idx")idx.
Proof.
intros C At;destruct(YeD3 _ _ before en(proj2(proj2(proj2 vector_origin_checks)))C At)as(vs&ls&rt&Look&Locals).
assert(Decl:FLOOKUP Yi(strlit "bal_remove_change")=Some([(strlit "addr",One);(strlit "which",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_bal_remove_change,One)))by(vm_compute;reflexivity).
vector_lookup_types Look Locals Decl;repeat eexists;try reflexivity;auto.
Qed.
End QavI.
Module QavJ.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QY.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qac QcH QavE QavF QavG QiL QavI Qaf QbU QatG Qav4.
Theorem YeD8 {F}(start before s t:state 64 F)cmd hp tab segments records zones rv:List.In cmd YZB ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY before ->reached YaY before cmd s ->YcW s hp tab segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall key,Ya s(strlit "addr")key ->(forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) /\w2n key+20<=dimword 64) ->evaluate(cmd,s)=(Some(panSem.Return rv),t) ->exists stop more rs zs,w2n hp<=w2n stop<=w2n Yy/\YpJ hp segments records zones more rs zs/\YcW t stop tab more rs zs.
Proof.
intros Choices M Base Start At Dir Al High Query Run.
pose proof(YN _ _(proj1 M)_ _ Start)as C;pose proof(reached_trans _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeD4 before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeCy BalanceRow BalanceList start s t hp tab segments records zones key idx rv(or_introl(conj eq_refl eq_refl))M Base Enter Dir Al High K Q Fit I V Run).
- destruct(YeD5 before s C At)as(key&idx&v&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeCz start s t hp tab segments records zones key idx v rv M Base Enter Dir Al High K Q Fit I V Run).
- destruct(YeD6 before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YeCy CodeRow CodeList start s t hp tab segments records zones key idx rv(or_intror(conj eq_refl eq_refl))M Base Enter Dir Al High K Q Fit I V Run).
- destruct(YeD7 before s C At)as(key&idx&K&I).
destruct(YeCi before s C At)as(off&width&Shape&O&W).
exists hp,segments,records,zones;split;[lia|split;[apply Y7t|]].
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(YeCx s t hp tab segments records zones BalanceList key idx rv)|apply(YeCx s t hp tab segments records zones NonceList key idx rv)|apply(YeCx s t hp tab segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End QavJ.
Module QXQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat QbV Qa9 Qau Qae Qa0 Qdq QaT Qbm Qcx QQ QG QJ Qaf QY Qab Qac QU Qad QT QN Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QatG QaQ QbH Qe3 Qag Qex QhB Qaq Qci Qcw Qce QG Qan Qfd Qcv QvW Qy0 Qav Qa6 Qasg QatS QbU QGx Qaue QcC Qb5 QUC Qas Qav8 Qkv QavA QeX QavJ Qauq Qgq QiL QdO QavI Qauw Qav2 Qav7 Q2p Qatr Qats QKI QTm.
Theorem YeD9 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y57 pins ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya6 u bs pl rows n bo arr tx log builder ->Yrl u bs pl rows n bo arr tx log builder buf segments records zones ->Yvp u tx pins ->YcW u hp directory segments records zones ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones bs 80 ->YcP segments records zones tx 72 ->YcP segments records zones cell 8 -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) ->exists stop more rs zs,w2n hp<=w2n stop/\YpJ hp segments records zones more rs zs/\ YcW z stop directory more rs zs/\Ymp z stop bs pl rows n bo arr tx log builder more rs zs/\ Ya6 z bs pl rows n bo arr tx log builder/\ Yrl z bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory z a=memory u a) /\YKN u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M Base Root Floor Before Off Names Look Bsite At Run Group Index Pin Dir Snapshot BlockOwned TxOwned CellOwned Operand.
pose proof(reached_trans _ _ _ _ _ _ Root Bsite)as ToB;pose proof(path_mapped _ _ _ _ M ToB)as Mb;pose proof(YN _ _(proj1 Mb)_ _ At)as C.
assert(Vec:List.In f Ye5m)by(change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"add_storage_write";"bal_remove_change";"remove_storage_write"]));cbn[map List.In]in*;tauto).
assert(Full:List.In f QGx.YLL)by(cbn[QGx.YLL map List.In]in*;tauto).
pose proof(Ye7b f vs cmd ls rt Full Vec Look)as Vbody.
assert(Safe:check_marks[]cmd=true/\Yg8 cmd=true/\excludes_site Ynb Yno cmd=true/\ keeps_key(strlit "bs")YdE cmd=true/\keeps_key(strlit "ts")YBV cmd=true).
{ destruct Vec as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change) |lookup_merge_table_body Look(Yh guestFn_add_nonce_change) |lookup_merge_table_body Look(Yh guestFn_add_code_change) |lookup_merge_table_body Look(Yh guestFn_add_storage_write) |lookup_merge_table_body Look(Yh guestFn_bal_remove_change) |lookup_merge_table_body Look(Yh guestFn_remove_storage_write)];repeat split;reflexivity. }
destruct Safe as(Marks&Pure&NoInit&Block&Tx).
pose proof Group as(front&old&fresh&H&A&Hi&BL&TL&_&_&B&T&_&Gr&_).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-;pose proof(proj1 Dir)as H.
destruct(Yie cmd u z(w2n hp)rv C Marks Pure NoInit(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow).
assert(Range:YgZ u).
{ exists hp;split;[exact H|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi A)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(cmd,u) (reached_trans _ _ _ _ _ _ ToB At)Pure _ _ Run Logic.I(N.le_0_l _)Range)as(h&P&_&_&Align).
rewrite Ptr in P;injection P as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Index hp old fresh H B T Gr)as(r&Name&Width&Order&Ready&Apart&Scratch&SeparatedRanges).
set(frame:=Ye84(YeCo bs tx cell pins(old++fresh)r)(memory u)).
assert(SafeWord:owned_below frame hp).
{ intros a[Inside|[Pinned|(q&len&Seg&Cell)]].
- destruct Inside as[[_ Bound]|[[_ Bound]|(peer&base&len&R&Seg&_&Bound)]];try lia.
pose proof(Ydw u hp peer base len(proj1(proj1 Gr peer R))Seg);lia.
- apply(proj2(Ye4u u bs pl rows n bo arr tx log builder hp cell pins Group H ltac:(change(w2n YG)with 2701132496 in Floor;lia)Before ltac:(lia)Off(fun off tab I=>proj2(proj1(Pin off tab I)))a Pinned)).
- pose proof(Ydw u hp r q len Ready Seg);unfold YD in Cell;lia. }
assert(Keep:forall a,cells frame a ->memory z a=memory u a).
{ assert(Key:exists key,Ya u(strlit "addr")key).
{ destruct Vbody as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeD4 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD5 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&_&K&_&_);eauto.
- destruct(YeD6 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_&_);eauto.
- destruct(YeD7 en u(YN _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ Bsite At))as(key&_&K&_);eauto. }
destruct Key as(key&K);destruct(Operand key K)as(Fit&Words).
assert(Bound:96<=w2n hp<=w2n Yy)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(YeCt u hp directory segments records zones bs pl rows n bo arr tx log builder cell pins old fresh r key Dir Snapshot BlockOwned TxOwned CellOwned SeparatedRanges A Bound TL Off Pin K Fit Words B T Gr)as EntryDir.
assert(Setup:forall x,reached cmd u(Yh guestFn_bal_ensure_account)x ->Ye8z x frame)by(intros x Here;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_introl eq_refl))).
assert(Removal:forall x,reached cmd u(YeCM false)x ->Ye8x x frame)by(intros x Here;apply Ye90;exact(YeCT cmd u x _ frame Vbody C EntryDir Here(or_intror eq_refl))).
refine(YeCb start b u z frame f vs cmd ls rt rv hp M Base ToB Names Look At H Hi Setup _ Run).
intros x Here;exact(YeCn cmd start en u x frame Vbody(proj1 M)Root(reached_trans _ _ _ _ _ _ Bsite At)Removal Here). }
assert(Words:forall a,active_record_cells bs tx(old++fresh)a ->memory z a=memory u a)by(intros;apply Keep;left;assumption).
destruct(YeD8 start en u z cmd hp directory segments records zones rv Vbody M Base Root(reached_trans _ _ _ _ _ _ Bsite At)Dir A Hi ltac:(intros key K;destruct(Operand key K)as(Fit&Q);split;[exact(YeAO u hp bs pl rows n bo arr tx log builder segments records zones key 20 Snapshot Q)|exact Fit])Run)as(top&more&rs&zs&Large&Progress&Final).
pose proof(proj1 Final)as PFinal;unfold Yn in Ptr,PFinal;rewrite Ptr in PFinal;injection PFinal as<-.
assert(Kept:Ymp z stop bs pl rows n bo arr tx log builder more rs zs/\YKN u z bs pl rows n bo arr tx log builder).
{ refine(YeBz u z hp stop bs pl rows n bo arr tx log builder segments records zones more rs zs Snapshot Progress(proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
- split;[exact Dom|intros a Own;apply Words;left;exact Own].
- split;[exact Dom|intros a Own;apply Words;right;left;exact Own].
- intros xs ys X Y All peer base len a Inside Seg Own.
destruct(Yrs u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-).
apply Words;right;right;exists peer,base,len;auto. }
exists stop,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Progress|split;[exact Final|split;[exact(proj1 Kept)|]]]].
split.
- refine(Ye4b u z bs pl rows n bo arr tx log builder hp stop Group H Ptr Align Grow _ _ Dom Byte _).
+exact(Yao _ _(proj1 block_pointer_after_init)(cmd,u)C Block _ _ Run).
+exact(Yao _ _(proj1 message_transaction_pointer)(cmd,u)C Tx _ _ Run).
+intros xs ys X Y All;destruct(Yrs u hp hp bs tx _ _ old fresh xs ys _ _ B T Gr X Y All)as(<- & <-);exact Words.
- split;[|split;[intros a Own;apply Keep;right;left;exact Own|exact(proj2 Kept)]].
intros h xs ys Ph B' T' Gr';unfold Yn in Ph;rewrite Ptr in Ph;injection Ph as<-.
destruct(YeBe u z bs tx hp stop _ old fresh xs ys ltac:(lia)TL(proj1 Grow)B T Gr Dom Byte Words B' T' Gr')as(<- & <-).
exists r;split.
+assert(Key:keeps_key(Yag false)YeCq cmd=true).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];reflexivity. }
rewrite(Yao _ _ vector_index_closed(cmd,u)C Key _ _ Run);exact Name.
+split;[exact Width|split;[exact Order|split;[|split;[exact Apart|split;[exact Scratch|]]]]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu u z hp stop _ _ _(table_lanes r)_ Content(proj1 Grow)W eq_refl Dom Byte _).
intros base len a Seg Cell;apply Keep;right;right;exists base,len;auto.
*exact(YeBy u hp r segments records zones more rs zs Ready SeparatedRanges Progress).
Qed.
Theorem YeDA {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f(vs:list(panSem.v 64))cmd ls rt rv:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->map fst pins=[24;32;48] ->List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Ya6 u bs pl rows n bo arr tx log builder ->Yrl u bs pl rows n bo arr tx log builder buf segments records zones ->Yvp u tx pins ->YcW u hp directory segments records zones ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones bs 80 ->YcP segments records zones tx 72 ->YcP segments records zones cell 8 -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) ->exists stop more rs zs,w2n hp<=w2n stop/\YpJ hp segments records zones more rs zs/\ YcW z stop directory more rs zs/\Ymp z stop bs pl rows n bo arr tx log builder more rs zs/\ Ya6 z bs pl rows n bo arr tx log builder/\ Yrl z bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory z a=memory u a) /\YKN u z bs pl rows n bo arr tx log builder.
Proof.
intros builder M B Root Low Before Off.
exact(YeD9 start en b u z bs pl rows n bo arr tx log buf cell pins hp directory segments records zones f vs cmd ls rt rv M B Root Low Before(Ye4t pins Off)).
Qed.
End QXQ.
Module QavK.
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
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition YeDB p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->P(Yj s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->P(Yj t).
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YvZ p ->reached index_body start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t).
Hypothesis Miss:YeDB(Yq7 storage).
Lemma YeDC p q:YvZ p ->falls_through p=true ->YeDB q ->YeDB(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(YaG _ _ _ _ _ Fall Run)as(mid&Put&Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L&G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma YeDD retshape args g e:YeDB(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq7 storage))).
Proof.
intros s t rv At K Live Run;destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(YN _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(Ysl _ mid val(YN _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yj pre=Yj s)by(exact Frame);rewrite Exit.
destruct(Ye5d _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit&Body)].
- now rewrite H,Fr.
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.
Theorem YeDE {F}storage(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):mapped start -> (forall p s t,YvZ p ->reached(builder_index_body storage)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t)) ->YeDB storage start buf P(Yq7 storage) ->forall t rv,FLOOKUP(globals start)Ybm=Some(ValWord buf) ->P(Yj start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->P(Yj t).
Proof.
intros M Key Miss t rv B Live Run.
assert(At:reached(builder_index_body storage)start(builder_index_body storage)start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(YDA _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
all:rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
all:change(FLOOKUP(globals start)Ybm=Some x)in Read;rewrite B in Read;injection Read as<-.
all:rewrite Final;change(P(Yj last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>lazymatch type of Miss with YeDB ?mode _ _ _ _=>assert(Prefix:YeDB mode start buf P q); [|exact(Prefix en last rv Visit(YaS _ _ _)Live Tail)]end end.
all:repeat first[solve[eapply YeDD;[exact M|exact Miss]]|eapply YeDC;[exact Key|unfold YvZ;auto 6|reflexivity|]].
Qed.
Theorem YeDF {F}(start:state 64 F)(buf:word 64)(P:state 64 F->Prop):mapped start -> (forall p s t,YvZ p ->reached(builder_index_body false)start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(None,t) ->P(Yj s) ->locals t=locals s/\P(Yj t)) ->YeDB false start buf P(Yq7 false) ->forall t rv,FLOOKUP(globals start)Ybm=Some(ValWord buf) ->P(Yj start) ->evaluate(builder_index_body false,start)=(Some(panSem.Return rv),t) ->P(Yj t).
Proof. exact(YeDE false start buf P). Qed.
End QavK.
Module QavL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDG Qat Qa9 Qau Qae Qc2 QbO Qa0 Qdq QaT Qbm Qcx QQ QJ Qab QU QT QpZ QQ8 QUC.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qas8 Q3o ProtectedGlobal QatO QM4 QaQ.
Lemma YeDG {F}(s t:state 64 F)p buf bs pl rows n bo arr tx log builder cell pins:YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->Ycy3 builder buf ->w2n buf+64<=w2n tx ->w2n cell+8<=w2n bs ->Y57 pins ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->evaluate(p,s)=(None,t) ->locals t=locals s/\Ya6 t bs pl rows n bo arr tx log builder/\ (forall a,YFf tx cell pins a ->memory t a=memory s a).
Proof.
intros Piece M K Low Lo Hi Prior Off G Pins Run.
pose proof G as(hp&xs&ys&H&A&Max&BL&TL&_).
destruct(YKo s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(active_key_region bs pl rows n log bo arr builder tx buf Lo Hi)as(base0&size0&Cover&Bl&Bh).
assert(Region:YdP(YbE bs pl rows n log bo arr builder tx)tx base0 size0)by(left;exact Cover).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[exact Loc|split].
- refine(Ye4b s t bs pl rows n bo arr tx log builder hp hp G H _ A ltac:(lia) (Same _) (Same _)Dom Byte _).
+unfold Yn;rewrite Same;exact H.
+intros old fresh B T Gr a[Bound|[Bound|(r&base&len&R&Seg&Cell)]];apply Around.
*unfold YD in Bound;lia.
*unfold YD in Bound;lia.
*destruct(proj1 Gr r R)as(_&Apart);pose proof(Apart _ _ _ _ Region Seg)as Away.
unfold YU in Away;unfold YD in Cell;lia.
- assert(Scratch:exists b len,YdP(YbE bs pl rows n log bo arr builder tx)tx b len/\w2n b<=w2n buf/\w2n buf+64<=w2n b+len)by(exists base0,size0;split;[exact Region|lia]).
intros a Owned;apply Around;exact(proj2(Ye7v s bs pl rows n bo arr tx log builder buf hp cell pins G H Scratch Hi ltac:(lia)Off(fun off tab I=>proj2(proj1(Pins off tab I)))a Owned)).
Qed.
End QavL.
Module QavM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QJ Qab QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QWr QW7 QWX QHT Qc7 QavK QavL QatX QatU Qat Qas.
Import alignment.
Import Parameters.
Definition YeDH {F}(en:state 64 F)bs pl rows n bo arr tx log builder:= (forall u,reached index_body en(Yq7 false)u ->exists item finish aw i addr value,Ya u(strlit "addr")addr/\YeAt item u bs pl rows n bo arr tx log builder aw/\ Ya item(strlit "t")aw/\Ya item(strlit "ordinal")i/\ evaluate(Yh guestFn_htab_item,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish)).
End QavM.
Module QavN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas QDG Qat Qa9 Qau Qae Qaa Qc2 QbO Qa0 Qdq QaT Qbm QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Qas8 Q3o ProtectedGlobal QM4 QaQ.
Import Qauq QauS QuW Qgq QdO QrT QTm.
Lemma YeDI {F}(s t:state 64 F)p hp directory segments records zones buf bs pl rows n bo arr tx log:let builder:=BuilderKeyBuffer buf in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx+72<=w2n hp ->YcW s hp directory segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->Yyy segments buf 64 ->YeAC records zones buf 64 ->evaluate(p,s)=(None,t) ->YcW t hp directory segments records zones/\ Ymp t hp bs pl rows n bo arr tx log builder segments records zones/\YKN s t bs pl rows n bo arr tx log builder.
Proof.
intros builder Piece M Key Low High TxFit Dir Snap Covered(RecordsAway&ListsAway)Run.
destruct(YKo s t buf p Piece(proj1 M)Key ltac:(pose proof(w2n_lt hp);lia)Run)as(Loc&Around).
assert(Same:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Ptr:Yn t hp)by(unfold Yn;rewrite Same;exact(proj1 Dir)).
destruct(Ye9x s t hp hp directory segments segments records zones(fun b len=>b=buf/\len=64)Dir M Dom Byte Ptr(N.le_refl _) (or_introl eq_refl) (Same _)ltac:(intros a Bound Out;apply Around;exact(Out buf 64(conj eq_refl eq_refl)))ltac:(intros b len(-> & ->);exact Covered)ltac:(intros ad b len R(-> & ->);exact(RecordsAway ad R))ltac:(intros ad k b len z cap A Z(-> & ->);exact(ListsAway ad k b len A Z)))as(Final&Grow).
split;[exact Final|].
refine(YeBz s t hp hp bs pl rows n bo arr tx log builder segments records zones segments records zones Snap Grow(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
- split;[exact Dom|intros a Bound;unfold YD in Bound;apply Around;lia].
- split;[exact Dom|intros a Bound;unfold YD in Bound;apply Around;lia].
- intros old fresh B Y Gr r b len a In Seg Bound.
assert(Reservation:YdP(YbE bs pl rows n log bo arr builder tx)tx buf 64).
{ left;unfold YbE,builder;cbn[builder_base YqB].
right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(proj2(proj1 Gr r In)buf 64 b len Reservation Seg)as Away.
unfold YU in Away;unfold YD in Bound;apply Around;lia.
Qed.
End QavN.
Module QavO.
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
Import QDG Qat Qa9 Qau Qae Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm Qcx QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QcH QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI Qrz QM4 QcC Qauk Qgq QdO QiL Ql7 Qkv QWe Qaus QTm.
Theorem YeDJ {F}(s t:state 64 F)hp directory segments records zones bs pl rows n bo arr tx log builder addr ret keybuf:mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YcW s hp directory segments records zones ->Yrl s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxz s bs pl rows n bo arr tx log builder addr 20 ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\ YcW t top directory more records zones/\Ymp t top bs pl rows n bo arr tx log builder more records zones/\ Yrl t bs pl rows n bo arr tx log builder keybuf more records zones/\YKN s t bs pl rows n bo arr tx log builder.
Proof.
intros M G Dir Index Snapshot Addr Fit Query Run.
pose proof G as(front&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-.
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yl en bs(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Q:Yxz en bs pl rows n bo arr tx log builder addr 20)by(change(Yxz(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Query).
assert(De:YcW en hp directory segments records zones)by(exact(YuX s en hp directory segments records zones Entry Dir)).
assert(Snap:Ymp en hp bs pl rows n bo arr tx log builder segments records zones)by(change(Ymp(Yj en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Entry;exact Snapshot).
destruct(Snap)as(os&fs&B&Y&Group&Sep).
assert(Cover:forall h xs ys,List.Forall2(YaU en bs)(block_rows++[YaL])xs ->List.Forall2(YaU en tx)tx_rows ys ->Yeq en h(YdP(YbE bs pl rows n log bo arr builder tx)tx)(xs++ys) ->forall x,YcI addr(record_key_size row)x ->exists b len, (YdP(YbE bs pl rows n log bo arr builder tx)tx b len \/exists q,List.In q(xs++ys) /\Yo q<>Yo item/\YV q b len) /\YD b len x).
{ intros h xs ys B' T' Gr' x Key.
destruct(Q h xs ys B' T' Gr' x Key)as(q&b&len&InQ&Seg&Cell).
assert(Gr0:Yeq en hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh))by(change(Yeq(Yj en)hp(YdP(YbE bs pl rows n log bo arr builder tx)tx) (old++fresh));rewrite Entry;exact Gr).
assert(B0:List.Forall2(YaU en bs)(block_rows++[YaL])old)by(change(List.Forall2(YaU(Yj en)bs)(block_rows++[YaL])old);rewrite Entry;exact Block).
assert(T0:List.Forall2(YaU en tx)tx_rows fresh)by(change(List.Forall2(YaU(Yj en)tx)tx_rows fresh);rewrite Entry;exact Tx).
destruct(Yrs en hp h bs tx _ _ old fresh xs ys _ _ B0 T0 Gr0 B' T' Gr')as(<- & <-).
exists b,len;split;[right;exists q;split;[apply in_or_app;right;exact InQ|split;[|exact Seg]]|exact Cell].
intros Eq;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo item)Unique).
apply in_or_app;right;rewrite<-Eq;apply in_map;apply in_or_app;right;exact InQ.
}
destruct(YeBp en fin hp directory segments records zones bs pl rows n bo arr tx log builder true row(Yo item)addr(n2w 1)rv De Ge Member Se Me T K V Fit Cover ltac:(intros xs ys B' Y' Gr';destruct(Yrs en hp hp bs tx _ _ os fs xs ys _ _ B Y Group B' Y' Gr')as(<- & <-);exact Sep)Body)as(top&more&Grow&Progress&Final&Tables&Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact(YuX fin t top directory more records zones Exit Final)|split]]].
- change(Ymp(Yj t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
- split.
2:{ intros r Present;change(YNF(Yj t)bs pl rows n bo arr tx log builder r);rewrite Exit.
apply Retains.
- change(YNF(Yj en)bs pl rows n bo arr tx log builder r);rewrite Entry;exact Present.
- assert(InR:List.In r fresh)by(exact(YeAE s hp bs pl rows n bo arr tx log builder old fresh r Present Block Tx Gr)).
intro E;rewrite Cut,<-app_assoc,map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo item)Unique).
apply in_or_app;right;rewrite<-E;apply in_map;apply in_or_app;right;exact InR. }
refine(YeC2 fin t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(YeC6 en fin bs pl rows n bo arr tx log builder true row(Yo item)addr(n2w 1)rv keybuf segments more records zones Ge Member Se Me T K V Fit Cover _(proj1 Progress)Body).
exact(YeC2 s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index).
Qed.
End QavO.
Module Qxc.
Import Qai.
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
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac QhI Qan Qcw Qag QbY Qab Qat QfS QbV Qa9 Qau.
Import alignment.
Import QbO Qcx Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import Qauq Qgq QdO QiL Qld QeB Qas.
Example witness_accounts_key:forallb(Qag.entry_ok(strlit "bal_accounts")Yr6)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")Yr6 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QTm.
Theorem YeDK input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->YcW en hp directory segments records zones ->Ymp en hp bs pl rows n bo arr tx log builder segments records zones -> (forall b len,YeW en hp directory segments records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->exists top,w2n hp<=w2n top/\YcW last top directory segments records zones/\ Ymp last top bs pl rows n bo arr tx log builder segments records zones/\YKN en last bs pl rows n bo arr tx log builder.
Proof.
intros D start At Nib Nlo U P G Floor Dir Snap Geo Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj1 Me)as C.
pose proof G as(h&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
unfold Yn in Hp;rewrite(proj1 Dir)in Hp;injection Hp as<-.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkW en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj(proj1 Dir)(conj(N.le_refl _)Hi)))Run)as(top&Ptr&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists top;split;[lia|split].
- refine(YqC en last hp top directory segments segments records zones Dir Me Dom Byte Ptr(proj1 Grow) (or_introl eq_refl) (Yao _ _(proj1 witness_accounts_key)(after_block_read,en)C(proj2 witness_accounts_key)_ _ Run)_).
intros b len Piece a Cell;destruct(Geo b len Piece)as(NibFit&Old).
pose proof(Yon en hp directory segments records zones Dir b len Piece)as(_&_&End).
unfold YD in Cell;apply Keep;lia.
- refine(YeBz en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones Snap(Y7t _ _ _ _) (proj1 Grow)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _).
+split;[exact Dom|intros a Cell;unfold YD in Cell;apply Keep;lia].
+split;[exact Dom|intros a Cell;unfold YD in Cell;apply Keep;lia].
+intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready&Apart).
destruct(Ydw en hp r b len Ready Seg)as(Lo&End).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbE;right;right;right;right;right;auto|exact Seg]. }
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold YD in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base&_);unfold sourceBase in Base;lia.
Qed.
End Qxc.
Module QGw.
Import Qai.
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
Import QQ QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QhI Qan Qcw Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import Qcx QhX QmK QhB Qaq Qci Qex Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import Qaud QI0 Qb5.
Example witness_preserves_index:forallb(Qag.entry_ok(Yag false)Yr6)(functions guestAst)=true/\keeps_key(Yag false)Yr6 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeDL input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log builder ->YF0 en bs pl rows n bo arr tx log builder buf ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YF0 last bs pl rows n bo arr tx log builder buf.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y6N en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
apply(YeBd en last bs pl rows n bo arr tx log builder hp next buf G Hp H Align Span);try assumption.
- apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
Qed.
End QGw.
Module Qw5.
Import Qas Qai.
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
Import QQ QaX QG Qae Qad Qaq.
Import SourceSemantics.
Import Qah Qbm QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QhI Qan Qcw Qag QbY Qab Qbi Qat QfS QbV Qa0 QdY Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE Qcx QhX Qdq QmK QhB Qaq Qci Qex Qcw QhW Qh9 Qc1 Qc7.
Import alignment.
Import QcC Qb5 Qkv QGw.
Lemma YeDM {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:Ya6 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false) ->Yrl en bs pl rows n bo arr tx log builder buf segments records zones ->Yrl last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaU last bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaU last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate). }
assert(Full:Yeq last next owns(old++fresh)).
{ apply(YyO en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready&Apart).
destruct(Ydw en hp r b len Ready Sg)as(Lo&End).
assert(ApartPrefix:YU(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold YbE;right;right;right;right;right;auto|exact Sg]. }
unfold YU in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR&_);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yn in P;rewrite H in P;injection P as<-.
destruct(Yrs last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r&Global&Width&Order&Ready&Apart&Scratch&Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Ydw en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
Theorem YeDN input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log builder ->Yrl en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yrl last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&Hp&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkW en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yie after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgZ en).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y6N en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
apply(YeDM en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
Qed.
End Qw5.
Module QavP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm Qcx QQ QG QJ Qaf QY Qab Qac QU QT Qag QpZ QUC.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QUC QWW Qkt Qc7 Qai Qan Qc1 Qah QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QavO Qxc QeH Ql7 QdO Qgq QiL QeB Qkv Qw5 QWe QTm.
Theorem YeDO input ctxt s0 k entry s t bs pl rows n bo arr tx log builder addr nib(cell:word64)pins lower rv hp directory segments records zones floor keybuf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start index_body entry ->reached index_body entry block_lookup_tail s ->FLOOKUP(globals entry)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->Y57 pins ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->YcW s hp directory segments records zones ->Yrl s bs pl rows n bo arr tx log builder keybuf segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->Ya s(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxz s bs pl rows n bo arr tx log builder addr 20 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(block_lookup_tail,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\ YcW t top directory more records zones/\Ymp t top bs pl rows n bo arr tx log builder more records zones/\ Yrl t bs pl rows n bo arr tx log builder keybuf more records zones/\YKN s t bs pl rows n bo arr tx log builder.
Proof.
intros D start Root At Nib Nlo Floor Prior Off G Pin Dir Index Snap HeapFloor DirectoryNib DirectorySponge Addr Fit Query U P Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cs.
destruct(YqK block_lookup_tail s s t addr rv(reached_root _ _)Cs Addr Run)as[Fr|(en&fin&before&last&val&Visit&Eq&Arg&Mark&Back&_&Reach&Read&Exit)].
- exists hp,segments;split;[lia|split;[apply Y7t|]].
split.
+exact(YuX s t hp directory segments records zones Fr Dir).
+split.
*change(Ymp(Yj t)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Fr;exact Snap.
*split.
-- exact(YeC2 s t bs pl rows n bo arr tx log builder keybuf segments records zones Fr Index).
-- exact(YeAK s t bs pl rows n bo arr tx log builder Fr).
- assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit)))as Me.
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Eq;exact G).
assert(Q:Yxz en bs pl rows n bo arr tx log builder addr 20)by(change(Yxz(Yj en)bs pl rows n bo arr tx log builder addr 20);rewrite Eq;exact Query).
destruct(YeAm en fin bs pl rows n bo arr tx log builder addr cell pins val Me Ge Low Prior Off ltac:(change(Yvp(Yj en)tx pins);rewrite Eq;exact Pin)Arg Fit Q Mark)as(New&Keep).
assert(Gb:Ya6 before bs pl rows n bo arr tx log builder)by(change(Ya6(Yj before)bs pl rows n bo arr tx log builder);rewrite Back;exact New).
destruct(YeDJ en fin hp directory segments records zones bs pl rows n bo arr tx log builder addr val keybuf Me Ge(YuX s en hp directory segments records zones Eq Dir) (YeC2 s en bs pl rows n bo arr tx log builder keybuf segments records zones Eq Index)ltac:(change(Ymp(Yj en)hp bs pl rows n bo arr tx log builder segments records zones);rewrite Eq;exact Snap)Arg Fit Q Mark)as(mid&more&Grow&Progress&Mid&Snapshot&MidIndex&MarkWrite).
assert(MidDir:YcW before mid directory more records zones)by(exact(YuX fin before mid directory more records zones Back Mid)).
assert(MidSnap:Ymp before mid bs pl rows n bo arr tx log builder more records zones)by(change(Ymp(Yj before)mid bs pl rows n bo arr tx log builder more records zones);rewrite Back;exact Snapshot).
pose proof(reached_trans _ _ _ _ _ _ At Reach)as A;pose proof(reached_trans _ _ _ _ _ _ Root A)as Full.
destruct index_witness_checked as(_&_&_&Closed&Key).
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib))by(rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ce Key A));exact Nib).
assert(Time:lower<=clock last)by(pose proof(YaP _ _ _ _ Reach)as T;rewrite Run,Read in T;cbn[snd]in T;lia).
assert(Geo:forall b len,YeW before mid directory more records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb before mid directory more records zones floor(proj2(proj2(proj2(proj2(proj2 MidDir)))))HeapFloor b len Piece);lia. }
destruct(YeDK input ctxt s0 k before last lower mid directory more records zones bs pl rows n bo arr tx log builder nib rv D Full Nb ltac:(lia)U P Gb ltac:(lia)MidDir MidSnap Geo Read Time)as(top&End&Final&Tables&WitnessWrite).
exists top,more;split;[lia|split;[exact Progress|split]].
+exact(YuX last t top directory more records zones Exit Final).
+split.
*change(Ymp(Yj t)top bs pl rows n bo arr tx log builder more records zones);rewrite Exit;exact Tables.
*split.
-- refine(YeC2 last t bs pl rows n bo arr tx log builder keybuf more records zones Exit _).
refine(YeDN input ctxt s0 k before last lower bs pl rows n bo arr tx log builder nib rv keybuf more records zones D Full Nb ltac:(lia)U P Gb _ ltac:(lia)Read Time).
exact(YeC2 fin before bs pl rows n bo arr tx log builder keybuf more records zones Back MidIndex).
-- intros r Present;apply(YeAK last t bs pl rows n bo arr tx log builder Exit).
apply WitnessWrite,(YeAK fin before bs pl rows n bo arr tx log builder Back),MarkWrite.
exact(YeAK s en bs pl rows n bo arr tx log builder Eq r Present).
Qed.
End QavP.
Module QavQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm Qcx QQ QG QJ Qaf QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QUC QWW Qkt Qc7 Qai Qan Qc1 Qah QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qaw QWr QW7 QWX Qev QzS QHT Qc7 QavK QavL QI0 QatX QatU Qat Qas.
Import alignment.
Import Parameters.
Import QavM QavN QavP Qkv QWe Ql7 QdO Qgq QiL QeX QeH QTm Q3o.
Theorem YeDP input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor(I:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start index_body s ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y57 pins ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->Yrl s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeDH s bs pl rows n bo arr tx log builder ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->I(Yj s) -> (forall p x y,YvZ p ->mapped x ->Ya x(strlit "kb")buf ->Ya6 x bs pl rows n bo arr tx log builder ->evaluate(p,x)=(None,y) ->I(Yj x) ->I(Yj y)) -> (forall x y addr val,reached index_body s block_lookup_tail x ->Ya6 x bs pl rows n bo arr tx log builder ->Ya x(strlit "addr")addr ->w2n addr+20<=dimword 64 ->Yxz x bs pl rows n bo arr tx log builder addr 20 ->evaluate(block_lookup_tail,x)=(Some(panSem.Return val),y) ->I(Yj x) ->I(Yj y)) -> (forall x y val,reached index_body s(YhT false)x ->Ya x(strlit "kb")buf ->Ya6 x bs pl rows n bo arr tx log builder ->YF0 x bs pl rows n bo arr tx log builder buf ->evaluate(YhT false,x)=(Some(panSem.Return val),y) ->I(Yj x) ->I(Yj y)) ->I(Yj t) /\exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\ Ya6 t bs pl rows n bo arr tx log builder/\ Yrl t bs pl rows n bo arr tx log builder buf more records zones/\ YcW t top directory more records zones/\ Ymp t top bs pl rows n bo arr tx log builder more records zones/\ (forall a,YFf tx cell pins a ->memory t a=memory s a) /\YKN s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut InitialI KeyI ReadI AllocI.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
set(Pred:=fun x:state 64 HostMemory.HostMemory=>I x/\exists h more,w2n hp<=w2n h/\ YpJ hp segments records zones more records zones/\ Ya6 x bs pl rows n bo arr tx log builder/\ Yrl x bs pl rows n bo arr tx log builder buf more records zones/\ Yvp x tx pins/\YcW x h directory more records zones/\ Ymp x h bs pl rows n bo arr tx log builder more records zones/\ YcP more records zones buf 64/\ (forall a,YFf tx cell pins a ->memory x a=memory s a) /\YKN s x bs pl rows n bo arr tx log builder).
assert(Initial:Pred(Yj s)).
{ split;[exact InitialI|exists hp,segments];split;[lia|split;[apply Y7t|]].
split;[exact G|split;[exact Index|split;[exact Pin|split;[|split;[exact Snap|split;[exact BufOwned|split;[intros;reflexivity|intros r Present;exact Present]]]]]]].
exact(YuX s(Yj s)hp directory segments records zones(FrameId s)Dir). }
assert(Result:Pred(Yj t)).
{ refine(YeDF s buf Pred Ms _ _ t rv KB Initial Run).
- intros p x y Piece At Key Do(Ix0&h&more&Larger&Grow&Gu&Ix&Pu&DirX&SnapX&Owned&Previous&Retained).
pose proof(path_mapped _ _ _ _ Ms At)as Mx.
destruct(YeDG x y p buf bs pl rows n bo arr tx log builder cell pins Piece Mx Key Low eq_refl Hi Before Off Gu Pu Do)as(Loc&G1&Keep).
pose proof(YeC3 x y p buf bs pl rows n bo arr tx log more records zones Piece Mx Key Low Hi Gu Ix Do)as I1.
pose proof Gu as(front&_&_&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 DirX)in Ptr;injection Ptr as<-.
destruct(YeDI x y p h directory more records zones buf bs pl rows n bo arr tx log Piece Mx Key Low Hi TxFit(YuX(Yj x)x h directory more records zones(eq_sym(FrameId x))DirX)SnapX(proj1 Owned)(proj2 Owned)Do)as(DirY&SnapY&Retains).
split;[exact Loc|split;[exact(KeyI p x y Piece Mx Key Gu Do Ix0)|exists h,more]].
split;[exact Larger|split;[exact Grow|split;[exact G1|split;[exact I1|split]]]].
+exact(Ye4q x y tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Do))Keep).
+split;[exact(YuX y(Yj y)h directory more records zones(FrameId y)DirY)|split;[exact SnapY|split;[exact Owned|]]].
split;[intros a Own;exact(eq_trans(Keep a Own)(Previous a Own))|].
intros r Present;exact(Retains r(Retained r Present)).
- intros u z v At Key(Iu0&current&parts&Earlier&SoFar&Gu&Iu&Pu&DirU&SnapU&BufU&Previous&Retained)Do.
destruct(Source u At)as(item&finish&aw&i&addr&value&Addr&Row&Tab&Ord&Item).
destruct(YeAu item finish u bs pl rows n bo arr tx log builder aw i addr value Gu Row Tab Ord Item)as(Fit&Words).
destruct(Ye5b false index_body s u z addr buf v(proj1 Ms)At Addr Key Do)as(getter&mid&pre&last&got&Get&Entry&Arg&Read&A&After&Buf&Alloc&Exit&Cl&Time).
assert(Time0:lower<=clock mid)by(pose proof(YaP _ _ _ _ Get)as E;rewrite Run,Read in E;cbn[snd]in E;lia).
destruct(YeAq input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got D Root Get Nib NL Floor Before Off ltac:(change(Ya6(Yj getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu)ltac:(change(Yvp(Yj getter)tx pins);rewrite Entry;exact Pu)Arg Fit ltac:(change(Yxz(Yj getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words)U P Read Time0)as(New&Keep).
assert(Gp:Ya6 pre bs pl rows n bo arr tx log builder)by(change(Ya6(Yj pre)bs pl rows n bo arr tx log builder);rewrite After;exact New).
assert(Pp:Yvp pre tx pins).
{ change(Yvp(Yj pre)tx pins);rewrite After;change(Yvp mid tx pins).
apply(Ye4q getter mid tx cell pins);[change(Yvp(Yj getter)tx pins);rewrite Entry;exact Pu|exact(proj1(evaluate_invariants _ _ _ _ Read))|exact Keep]. }
assert(Gg:Ya6 getter bs pl rows n bo arr tx log builder)by(change(Ya6(Yj getter)bs pl rows n bo arr tx log builder);rewrite Entry;exact Gu).
assert(Pg:Yvp getter tx pins)by(change(Yvp(Yj getter)tx pins);rewrite Entry;exact Pu).
assert(Q:Yxz getter bs pl rows n bo arr tx log builder addr 20)by(change(Yxz(Yj getter)bs pl rows n bo arr tx log builder addr 20);rewrite Entry;exact Words).
destruct(YeDO input ctxt s0 k s getter mid bs pl rows n bo arr tx log builder addr nib cell pins lower got current directory parts records zones floor buf D Root Get Nib NL Floor Before Off Gg Pg(YuX(Yj u)getter current directory parts records zones ltac:(rewrite FrameId;exact Entry)DirU) (YeC2 u getter bs pl rows n bo arr tx log builder buf parts records zones Entry Iu)ltac:(change(Ymp(Yj getter)current bs pl rows n bo arr tx log builder parts records zones);rewrite Entry;exact SnapU)FloorHeap NibHeap SpongeHeap Arg Fit Q U P Read Time0)as(h&more&Later&Growth&DirM&SnapM&IxM&ReadWrite).
assert(IndexAt:Yrl pre bs pl rows n bo arr tx log builder buf more records zones)by(exact(YeC2 mid pre bs pl rows n bo arr tx log builder buf more records zones After IxM)).
assert(Ip:YF0 pre bs pl rows n bo arr tx log builder buf)by(exact(Y8O pre bs pl rows n bo arr tx log builder buf more records zones IndexAt)).
pose proof(reached_trans _ _ _ _ _ _ Root A)as ToAlloc.
assert(LowBs:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;unfold sourceBase;lia).
assert(Site:Ye87 pre bs pl rows n bo arr tx log builder cell pins).
{ apply(Ye8A pre bs pl rows n bo arr tx log builder cell pins(YN _ _(proj1 M)_ _ ToAlloc)ltac:(change(w2n YG)with 2701132496 in Floor;lia)Before Off Gp Pp).
apply(Ye8J pre bs pl rows n bo arr tx log builder buf(path_mapped _ _ _ _ M ToAlloc)Buf ltac:(pose proof(w2n_lt tx);lia)Gp).
exact(Ye8K pre bs pl rows n bo arr tx log builder buf Ip). }
destruct(Ye88 start pre last bs pl rows n bo arr tx log builder buf cell pins v M(Yaa _ _ _ D)ToAlloc Floor Before Low eq_refl Hi Buf Off Gp Pp Site Alloc)as(End&Frame).
pose proof Gu as(front&_&_&Ph&_&_&_&TxFit&_).
unfold Yn in Ph;rewrite(proj1 DirU)in Ph;injection Ph as<-.
assert(Protected:YcP more records zones buf 64)by(exact(Y1i current parts records zones more records zones buf 64 BufU ltac:(lia)Growth)).
destruct(YeC0 start pre last h directory more records zones bs pl rows n bo arr tx log buf v M(Yaa _ _ _ D)ToAlloc LowBs Low Hi Align Buf Gp IndexAt(YuX mid pre h directory more records zones After DirM)ltac:(change(Ymp(Yj pre)h bs pl rows n bo arr tx log builder more records zones);rewrite After;exact SnapM) (proj1 Protected)(proj2 Protected)Alloc)as(top&final&Larger&Extend&DirLast&Tables&Idx&AllocWrite).
assert(Kept:forall a,YFf tx cell pins a ->memory z a=memory u a).
{ intros a Own;change(memory(Yj z)a=memory(Yj u)a);rewrite Exit,<-Entry;change(memory last a=memory getter a).
rewrite(Frame a Own);change(memory(Yj pre)a=memory getter a);rewrite After;exact(Keep a Own). }
assert(Im:I(Yj mid)).
{ apply(ReadI getter mid addr got Get Gg Arg Fit Q Read);now rewrite Entry. }
split;[rewrite Exit;apply(AllocI pre last v A Buf Gp Ip Alloc);now rewrite After|].
exists top,final;split;[lia|split].
+exact(Ye9f hp h segments records zones more records zones final records zones ltac:(lia) (Ye9f hp current segments records zones parts records zones more records zones Earlier SoFar Growth)Extend).
+split;[change(Ya6(Yj z)bs pl rows n bo arr tx log builder);rewrite Exit;exact End|split].
*exact(YeC2 last(Yj z)bs pl rows n bo arr tx log builder buf final records zones ltac:(rewrite FrameId;exact Exit)Idx).
*split;[exact(Ye4q u z tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Do))Kept)|split].
-- exact(YuX last(Yj z)top directory final records zones ltac:(rewrite FrameId;exact Exit)DirLast).
-- split.
++change(Ymp(Yj z)top bs pl rows n bo arr tx log builder final records zones);rewrite Exit;exact Tables.
++split.
**exact(Y1i h more records zones final records zones buf 64 Protected ltac:(lia)Extend).
**split;[intros a Own;exact(eq_trans(Kept a Own)(Previous a Own))|].
intros r Present;apply(YeAK last z bs pl rows n bo arr tx log builder Exit).
apply AllocWrite,(YeAK mid pre bs pl rows n bo arr tx log builder After),ReadWrite.
exact(YeAK u getter bs pl rows n bo arr tx log builder Entry r(Retained r Present)). }
destruct Result as(It0&top&more&Grow&Progress&Gt&It&Pt&DirT&Tables&Owned&Kept&Retains).
split;[exact It0|exists top,more];split;[exact Grow|split;[exact Progress|split;[exact Gt|split;[exact It|split;[|exact(conj Tables(conj Kept Retains))]]]]].
exact(YuX(Yj t)t top directory more records zones(eq_sym(FrameId t))DirT).
Qed.
Theorem YeDQ input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start index_body s ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->Y57 pins ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->Yrl s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeDH s bs pl rows n bo arr tx log builder ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\ Ya6 t bs pl rows n bo arr tx log builder/\ Yrl t bs pl rows n bo arr tx log builder buf more records zones/\ YcW t top directory more records zones/\ Ymp t top bs pl rows n bo arr tx log builder more records zones/\ (forall a,YFf tx cell pins a ->memory t a=memory s a) /\YKN s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut.
exact(proj2(YeDP input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor(fun _=>True)D Root KB Nib NL Floor Before Low Align Hi Off G Pin Index Dir Snap BufOwned FloorHeap NibHeap SpongeHeap Source U P Run Cut I ltac:(intros;exact I)ltac:(intros;exact I)ltac:(intros;exact I))).
Qed.
Theorem YeDR input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start index_body s ->FLOOKUP(globals s)Ybm=Some(ValWord buf) ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n tx ->map fst pins=[24;32;48] ->Ya6 s bs pl rows n bo arr tx log builder ->Yvp s tx pins ->Yrl s bs pl rows n bo arr tx log builder buf segments records zones ->YcW s hp directory segments records zones ->Ymp s hp bs pl rows n bo arr tx log builder segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->YeDH s bs pl rows n bo arr tx log builder ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(index_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\ Ya6 t bs pl rows n bo arr tx log builder/\ Yrl t bs pl rows n bo arr tx log builder buf more records zones/\ YcW t top directory more records zones/\ Ymp t top bs pl rows n bo arr tx log builder more records zones/\ (forall a,YFf tx cell pins a ->memory t a=memory s a) /\YKN s t bs pl rows n bo arr tx log builder.
Proof.
intros D start builder Root KB Nib NL Floor Before Low Align Hi Off.
exact(YeDQ input ctxt s0 k s t bs pl rows n bo arr tx log buf nib cell pins lower rv hp directory segments records zones floor D Root KB Nib NL Floor Before Low Align Hi(Ye4t pins Off)).
Qed.
End QavQ.
Module QYr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm Qcx QZ QQ QG QJ Qaf QY Qab QU QT QN Qag QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7 Qai Qan Qc1 Qah QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QW7 QWX Qc7 QWr QYk QU5 QUP QVj QkH Qjp Qev Qef QbU Qcv QED Qai Qag QeN QavM QTG Qas.
Import alignment.
Import QavQ Qkv QdO Qgq QeX QeH QiL QTm.
Theorem YeDS input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u z val hp directory segments records zones floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaY,en)=(None,fin) ->lower<=clock fin ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x index_body u -> (forall aw,Ya x(strlit "aw")aw ->Yl x(w_ts w)16=Word aw) ->evaluate(index_body,u)=(Some(panSem.Return val),z) ->Ya6 u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp u(w_ts w)pins ->Yrl u(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf segments records zones ->YcW u hp directory segments records zones ->Ymp u hp(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)segments records zones ->YcP segments records zones buf 64 ->YxE directory records zones floor ->w2n nib+64<=floor ->w2n YG<=floor ->exists top more,w2n hp<=w2n top/\YpJ hp segments records zones more records zones/\ Ya6 z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) /\ Yrl z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf more records zones/\ YcW z top directory more records zones/\ Ymp z top(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)more records zones/\ (forall a,YFf(w_ts w)cell pins a ->memory z a=memory u a) /\ YKN u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf).
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Site.
pose proof(reached_trans _ _ _ _ _ _ B Site)as Hit;pose proof(reached_trans _ _ _ _ _ _ At Hit)as Full.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ Root)as Ce;pose proof(YN _ _ Ce _ _ At)as Cm.
assert(Key:FLOOKUP(globals u)Ybm=Some(ValWord buf)).
{ rewrite(YeB7 body u _ Ce Full),<-(YeB7 body en _ Ce At);exact KB. }
assert(Ni:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ Cm(eq_refl:keeps_key YaF YsS YaY=true)Hit));exact Nib. }
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(Id&First&Last).
destruct W as(frontier&aa&dd&ee&_&_&_&_&_&_&_&_&_&KeyEnd&LogEnd&OutEnd&_).
rewrite<-Id in First.
refine(YeDR input ctxt s0 k u z(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf nib cell pins lower val hp directory segments records zones floor D(reached_trans _ _ _ _ _ _ Root Full)Key Ni NL Floor Before ltac:(lia)Align Hi Off G Pin Index Dir Snap Owned HeapFloor NibFloor SpongeFloor _ U P Run _).
- intros pre HH;pose proof G as(h&xs&ys&_&_&_&_&Fit&_).
assert(M:mapped start)by(split;[exact Cs|exact(YQ guestAst _ s0 D)]).
exact(YeBc start x u pre(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf)buf M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B It)))Visit Aw Key eq_refl Hi ltac:(pose proof(w2n_lt h);lia)HH).
- pose proof(YaP _ _ _ _ Hit)as T;rewrite Merge,Run in T;cbn[snd]in T;lia.
Qed.
End QYr.
Module QavR.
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
Import QDG Qat Qa9 Qau Qc2 QbO Qa0 Qbi Qdq QaT Qbm QJ Qab QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QcH QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qas7 QKI QoC Qek Q86.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q7B Qab QcC.
Lemma YeDT {F}(x item finish:state 64 F)hp row ordinal addr value:YaB x hp row ->Yaw row=20 ->Yj item=Yj x ->Ya item(strlit "t")(Yo row) ->Ya item(strlit "ordinal")ordinal ->evaluate(item_body,item)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) ->w2n addr+20<=dimword 64/\forall a,YcI addr 20 a ->exists b len,YV row b len/\YD b len a.
Proof.
intros R Width Entry T I Run.
assert(Dom:memaddrs item=memaddrs x)by(change(memaddrs(Yj item)=memaddrs(Yj x));now rewrite Entry).
pose proof(Ye4X x hp row R item Dom ltac:(intros b len a Seg Cell;change(memory(Yj item)a=memory(Yj x)a);now rewrite Entry))as Classified.
destruct(Yblf item finish(Yo row)ordinal _ _ T I Classified Run)as[Bad|(key&v&Match&Fit&Words)];[discriminate Bad|].
injection Match as A V;subst key;rewrite Width in Fit,Words;exact(conj Fit Words).
Qed.
Lemma YeDU {F}(s:state 64 F)hp bs pl rows n bo arr tx log builder old fresh row key:List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) ->List.In row fresh -> (forall a,YcI key 20 a ->exists b len,YV row b len/\YD b len a) ->Yxz s bs pl rows n bo arr tx log builder key 20.
Proof.
intros B T G Member Cover h xs ys X Y All a Q.
destruct(Yrs s hp h bs tx _ _ old fresh xs ys _ _ B T G X Y All)as(<- & <-).
destruct(Cover a Q)as(b&len&Seg&Cell);exists row,b,len;auto.
Qed.
End QavR.
Module QavS.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import Qav.
Section Gate.
Context(gate mark:prog 64->bool) (allowed:funname->bool).
Fixpoint excludes_before_gate p:=if gate p then true else negb(mark p) &&match p with|Seq x y|If _ x y=>excludes_before_gate x&&excludes_before_gate y|While _ x|Dec _ _ _ x=>excludes_before_gate x|DecCall _ _ f _ x=>allowed f&&excludes_before_gate x|Call(Some(_,Some(_,(_,x))))f _=>allowed f&&excludes_before_gate x|Call _ f _=>allowed f|_=>true end.
Lemma YeDV p:excludes_site mark allowed p=true ->excludes_before_gate p=true.
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[excludes_site excludes_before_gate];destruct(gate _)eqn:G;try reflexivity;intros Check;try exact Check;repeat match goal with|H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[? ?]end;repeat(apply andb_true_iff;split);try assumption;try(now apply IH).
match goal with k:option _|- _=>destruct k as[[dst[[tag[key body]]|]]|]end;try assumption;repeat match goal with|H:(_&&_)%bool=true|- _=>apply andb_true_iff in H as[? ?]end;repeat(apply andb_true_iff;split);try assumption;apply IH;assumption.
Qed.
Hypothesis closed:forallb(YaD mark allowed)(functions guestAst)=true.
Lemma YeDW {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->gate p=false ->excludes_before_gate p=true ->excludes_before_gate q=true.
Proof.
intros C Step;destruct Step;cbn[excludes_before_gate];intros Before;rewrite Before;intros Q;try exact Q;apply andb_true_iff in Q as[_ Q];try exact Q.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply YeDV;eapply YeI;[exact closed|exact C|eassumption|].
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply YeDV;eapply YeI;[exact closed|exact C|eassumption|];apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem YeDX {F} root(start:state 64 F)q u:code start=Yi ->excludes_before_gate root=true ->reached root start q u ->mark q=true ->exists p s,gate p=true/\reached root start p s/\reached p s q u.
Proof.
intros C Root Run M;assert(Path:excludes_before_gate q=true \/exists p s,gate p=true/\reached root start p s/\reached p s q u).
{ clear M;induction Run as[|p s x y Visit IH Edge];[left;exact Root|].
destruct IH as[Old|(pc&st&G&A&B)].
- destruct(gate p)eqn:G.
+right;exists p,s;repeat split;try assumption;exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge).
+left;exact(YeDW p s x y(YN _ _ C _ _ Visit)Edge G Old).
- right;exists pc,st;exact(conj G(conj A(reached_child _ _ _ _ _ _ B Edge))). }
destruct Path as[Check|Path];[|exact Path].
destruct(gate q)eqn:G.
- exists q,u;exact(conj G(conj Run(reached_root _ _))).
- destruct q;cbn[excludes_before_gate]in Check;rewrite G,M in Check;discriminate Check.
Qed.
End Gate.
End QavS.
Module QavT.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qav.
Import string.
Import Qef QJQ QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import QeN QaDz.
Import extra.
Import list.
Import asm.
Import QauY QanZ Q86 QbX QY QavS QJQ QTG QaW Qeh Qd7 Qaua.
Definition YeDY(p:prog 64):=match p with|panLang.Call _ f(Var Local k::_)=>bool_decide(k=strlit "addr") &&existsb(fun g=>bool_decide(f=g))(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]) |_=>false end.
Definition YeDZ:=Eval vm_compute in call_closure 5000[] [strlit "htab_item"].
Definition YeDa f:=existsb(fun k=>bool_decide(k=f))YeDZ.
Example account_scan_vector_gate:forallb(YaD YeDY YeDa)(functions guestAst)=true/\ excludes_before_gate YeB8 YeDY YeDa YbX=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YeDb:=Eval vm_compute in call_closure 5000[] (map strlit["idx_start_account";"u256_eq";"memeq";"get_code";"add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]).
Definition YeDc f:=existsb(fun k=>bool_decide(k=f))YeDb.
Example account_scan_vector_addr:forallb(YaD YeDY YeDc)(functions guestAst)=true/\ local_path_check(strlit "addr")YeDc YeBD=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YeDd {F}(initial x st:state 64 F)p:code initial=Yi ->reached QG.entry_call initial YbX x ->reached YbX x p st ->YeB8 p=true ->p=YeBD.
Proof.
intros C Start Visit Mark;assert(A:invokes_name(strlit "idx_start_account")p=true).
{ destruct p;cbn[YeB8]in Mark;try discriminate Mark.
apply bool_decide_spec in Mark;subst;reflexivity. }
assert(In:List.In p(YUT(strlit "idx_start_account"))).
{ unfold YUT.
exact(Yc7(invokes_name(strlit "idx_start_account"))QG.entry_call initial st p C(reached_trans _ _ _ _ _ _ Start Visit)A). }
destruct account_index_caller_checked as(_&Only&_).
rewrite Only in In;destruct In as[<-|[]];reflexivity.
Qed.
Theorem YeDe {F}(initial x st:state 64 F)p addr:code initial=Yi ->reached QG.entry_call initial YbX x ->reached YbX x p st ->YeDY p=true ->Ya st(strlit "addr")addr ->exists en finish aw i value,Ya x(strlit "aw")aw/\Ya en(strlit "t")aw/\Ya en(strlit "ordinal")i/\ evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\ Yj en=Yj x.
Proof.
intros C Start Visit Mark Key;pose proof(YN _ _ C _ _ Start)as Cx.
destruct(YeDX YeB8 YeDY YeDa(proj1 account_scan_vector_gate)YbX x p st Cx(proj2 account_scan_vector_gate)Visit Mark)as(pc&ix&G&A&B).
pose proof(YeDd initial x ix pc C Start A G)as ->.
assert(K:Ya ix(strlit "addr")addr).
{ unfold Ya in*.
rewrite(YblA YeDY YeDc(strlit "addr")YeBD ix(proj1 account_scan_vector_addr)(YN _ _ Cx _ _ A)(proj2 account_scan_vector_addr)p st B Mark)in Key;exact Key. }
destruct(YeBU YbX initial x ix addr iteration_index_scope C Start A K)as(x' &en&finish&aw&i&value&Back&Aw&T&I&Item&Origin&_).
pose proof(YeBa x x' Cx Back)as ->;exists en,finish,aw,i,value;auto.
Qed.
End QavT.
Module QOQ.
Import Base.
Import words.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Qaf.
Import Ast.
Import Qav.
Import string.
Import Qef Qaq QcT QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import QeN QaDz.
Import extra.
Import list.
Import asm.
Import QauY QanZ Q86 QbX QY QavS QaW Qd7 Qaua QavT QavH QavI.
Definition Yqi:list(funname*prog 64):= [(strlit "add_balance_change",Yh guestFn_add_balance_change); (strlit "add_nonce_change",Yh guestFn_add_nonce_change); (strlit "add_code_change",Yh guestFn_add_code_change); (strlit "bal_remove_change",Yh guestFn_bal_remove_change)].
Definition YeDf f body:=YeD2 f body&&excludes_site(Yiw(YeD1 body)(fun _=>false))(fun _=>true)YbX&&negb(YeD1 body YbX) &&forallb YeDY(YUT f).
Example scan_vector_origins:forallb(fun item=>YeDf(fst item)(snd item))Yqi=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeDg f(vs:list(panSem.v 64))body ls rt arg:List.In(f,body)Yqi ->lookup_code Yi f(arg::vs)=Some(body,(ls,rt)) ->FLOOKUP ls(strlit "addr")=Some arg.
Proof.
intros Choices Look.
unfold Yqi in Choices;cbn[List.In]in Choices.
destruct Choices as[E|[E|[E|[E|[]]]]];inversion E;subst f body;clear E;unfold lookup_code in Look.
all:match goal with H:context[FLOOKUP Yi ?f] |- _=>let value:=eval vm_compute in(FLOOKUP Yi f)in let Decl:=fresh in assert(Decl:FLOOKUP Yi f=value)by(vm_compute;reflexivity);rewrite Decl in Look end.
all:unfold lookup_code in Look;try(destruct(_&&_)%bool in Look;[|discriminate Look]);inversion Look;subst ls.
all:rewrite FLOOKUP_FUPDATE_LIST;destruct vs as[|a[|b[|c[|d rest]]]];reflexivity.
Qed.
Local Opaque guestAst Yi YbX QG.entry_call.
Lemma YeDh {F}(caller:state 64 F)site f args body ls rt(vals:list(panSem.v 64))addr:YeDY site=true ->YJ site f args ->List.In(f,body)Yqi ->extra.OPT_MMAP(eval caller)args=Some vals ->lookup_code Yi f vals=Some(body,(ls,rt)) ->FLOOKUP ls(strlit "addr")=Some(ValWord addr) ->Ya caller(strlit "addr")addr.
Proof.
intros Sites Here Target A Look Key.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[<- <-];cbn[YeDY]in Sites;try discriminate Sites.
lazymatch type of A with|extra.OPT_MMAP _ ?es=_=>destruct es as[|first rest];[discriminate Sites|]end.
destruct first;cbn[YeDY]in Sites;try discriminate Sites.
match goal with kind:varkind|-_=>destruct kind;cbn in Sites;try discriminate Sites end.
apply andb_true_iff in Sites as[VarName _];apply bool_decide_spec in VarName;subst.
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[v|]eqn:Binding in A;[|discriminate A].
destruct(extra.OPT_MMAP(eval caller)rest)as[tail|]in A;[|discriminate A];injection A as<-.
rewrite(YeDg _ _ _ _ _ _ Target Look)in Key;injection Key as ->;exact Binding.
Qed.
Theorem YeDi {F}(initial x u:state 64 F)f body addr:code initial=Yi ->reached QG.entry_call initial YbX x ->List.In(f,body)Yqi ->reached YbX x body u ->Ya u(strlit "addr")addr ->exists en finish aw i value,Ya x(strlit "aw")aw/\Ya en(strlit "t")aw/\Ya en(strlit "ordinal")i/\ evaluate(item_body,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord addr;value])),finish) /\ Yj en=Yj x.
Proof.
intros C Start Target At Key.
pose proof scan_vector_origins as Checked;rewrite forallb_forall in Checked;specialize(Checked(f,body)Target).
cbn[fst snd]in Checked;unfold YeDf,YeD2 in Checked;repeat rewrite Bool.andb_true_iff in Checked.
destruct Checked as(((Origin&Scope) &Off) &Sites).
destruct Origin as((((D&Parents) &_) &_) &Head).
apply negb_true_iff in Off.
pose proof(YN _ _ C _ _ Start)as Cx.
destruct(Ygm(YeD1 body)(fun _=>false)(fun g=>bool_decide(g=f))D Parents YbX x u body Cx Scope Off At Head)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&A&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
rewrite(YN _ _ Cx _ _ Visit)in Look.
assert(Mark:invokes_name f site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
assert(In:List.In site(YUT f)).
{ unfold YUT;exact(Yc7(invokes_name f)QG.entry_call initial caller site C(reached_trans _ _ _ _ _ _ Start Visit)Mark). }
rewrite forallb_forall in Sites;specialize(Sites site In).
assert(W:Ya caller(strlit "addr")addr)by(exact(YeDh caller site f args body ls rt vals addr Sites Here Target A Look Key)).
exact(YeDe initial x caller site addr C Start Visit Sites W).
Qed.
Import QWX.
End QOQ.
Module QYs.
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
Import QDG Qat Qa9 Qc2 QbO Qa0 Qbi Qdq QbE QaT Qbm Qcx QZ QG QJ Qab QU QT QN QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QoC Qek Q86.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import Q7B Qab QavR QOQ QeN.
Theorem YeDj {F}(initial x u:state 64 F)f body addr bs pl rows n bo arr tx log builder:code initial=Yi ->reached QG.entry_call initial YbX x ->List.In(f,body)Yqi ->reached YbX x body u ->Ya u(strlit "addr")addr -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Ya6 x bs pl rows n bo arr tx log builder -> (forall h before after r,List.Forall2(YaU x bs)(block_rows++[YaL])before ->List.Forall2(YaU x tx)tx_rows after ->Yeq x h(YdP(YbE bs pl rows n log bo arr builder tx)tx)(before++after) ->List.In r after ->Yl x tx 16=Word(Yo r) ->Yaw r=20 ->exists hp old fresh,List.Forall2(YaU u bs)(block_rows++[YaL])old/\ List.Forall2(YaU u tx)tx_rows fresh/\ Yeq u hp(YdP(YbE bs pl rows n log bo arr builder tx)tx)(old++fresh) /\List.In r fresh) ->w2n addr+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder addr 20.
Proof.
intros C Start Target At Key Captured Group Retained.
destruct(YeDi initial x u f body addr C Start Target At Key)as(en&finish&aw&i&value&Aw&Table&Ordinal&Item&Origin).
destruct Group as(hp&old&fresh&Ptr&Align&High&BlockFit&TxFit&Bs&Ts&Bl&Tx&Unique&Groups&Bounds).
set(spec:=Build_record_table 16 20 24 32).
assert(Spec:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybv x tx tx_rows fresh spec Tx Spec)as(pre&r&post&Cut& ((_&Slot) &Size&_)).
change(Yl x tx 16=Word(Yo r))in Slot;change(Yaw r=20)in Size.
assert(Name:aw=Yo r)by(pose proof(Captured aw Aw)as Eq;rewrite Slot in Eq;congruence).
assert(InFresh:List.In r fresh)by(rewrite Cut;apply in_or_app;right;left;reflexivity).
assert(In:List.In r(old++fresh))by(apply in_or_app;right;exact InFresh).
destruct(YeDT x en finish hp r i addr value(proj1(proj1 Groups r In))Size Origin ltac:(now rewrite<-Name)Ordinal Item)as(Fit&Words).
destruct(Retained hp old fresh r Bl Tx Groups InFresh Slot Size)as(top&os&fs&B&Y&All&Member).
split;[exact Fit|exact(YeDU u top bs pl rows n bo arr tx log builder os fs r addr B Y All Member Words)].
Qed.
End QYs.
Module Qe2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QJ Qab QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QeO QED.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QKI QM4.
Import SourceSemantics.
Import QWS QWW Qkt Qc7.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QW7 QWX Qc7 QWr Qef QED QTG QeN Qas QYj QBZ QXB QYk.
Import alignment.
Import QXQ QYr QTm QYs QWe Qaz Ql7 QdO Qgq QiL QeX QeH Qkv Qab.
Definition YU5 segments records zones bs tx buf cell:=YcP segments records zones bs 80/\ YcP segments records zones tx 72/\ YcP segments records zones cell 8/\ YcP segments records zones buf 64/\ YcP segments records zones(YE bs)52.
Lemma YeDk hp segments records zones more rs zs bs tx buf cell:YpJ hp segments records zones more rs zs ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n cell+8<=w2n hp ->w2n buf+64<=w2n hp ->w2n(YE bs)+52<=w2n hp ->YU5 segments records zones bs tx buf cell ->YU5 more rs zs bs tx buf cell.
Proof.
intros Grow Bs Tx Cell Buf Code(B&T&C&S&K).
unfold YU5 in*;repeat first[solve[eapply Y1i;eassumption]|apply conj].
Qed.
Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymp s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrl s bs pl rows n bo arr tx log builder buf segments records zones/\ YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell.
Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yj t=Yj s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
exists hp,segments,records,zones;split.
- exact(YuX s t hp directory segments records zones Frame Dir).
- split.
+change(Ymp(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+split;[|exact(conj Floor(conj Bound Regions))].
exact(YeC2 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End Qe2.
Module QlO.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QeB QdO QCz QdQ Qau Qaa QZ QgU QCf.
Open Scope N_scope.
Lemma YeDl {F}(s:state 64 F)hp tab segments records:Yo6 s hp tab 20 24 segments(fun _ p=>records p) ->exists keys nodes order pos cap,YdN s tab keys nodes order pos 20 24 cap/\ w2n order+(cap+1)*8<=w2n hp/\2<=cap/\ Yl s tab 80=Word(n2w cap) /\Yxb segments tab 24 keys nodes order cap.
Proof.
intros[Empty|(Full&Rows)].
- destruct Empty as(ks&ns&ord&half&Layout&Head&_&Min&_&_&_&End&Sep).
exists ks,ns,ord,(n2w 0),(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
- destruct Full as(ks&ns&ord&half&pos&next&Sep& ((Layout&Head) &_) &_&_&Min&_&_&_&End).
exists ks,ns,ord,pos,(2*half).
split;[exact Layout|split;[exact End|split;[lia|split;[|exact Sep]]]].
exact(proj2(Head 80 _ ltac:(auto))).
Qed.
Theorem YxF {F}(s t:state 64 F)hp top tab segments more records zones:YcW s hp tab segments records zones -> (forall b len,YeW s hp tab segments records zones b len ->forall a,YD b len a ->memory t a=memory s a) ->forall b len,YeW t top tab more records zones b len ->YeW s hp tab segments records zones b len.
Proof.
intros Dir Keep b len[Table|[Record|(ad&kind&R&Slot& ->)]];[left|right;now left|right;right].
- pose proof Dir as(_&_&_&_&Index&_).
destruct(YeDl s hp tab segments records Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
assert(HeadPiece:YeW s hp tab segments records zones tab 88).
{ left;exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->Yl t tab off=Yl s tab off).
{ intros off Off;unfold Yl;apply(Keep tab 88 HeadPiece);unfold YD.
pose proof(Yon s hp tab segments records zones Dir tab 88 HeadPiece)as(_&_&Fit).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' &ns' &ord' &pos' &cap' &Layout' &End' &_&Cap' &_&Piece).
pose proof Layout as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Layout' as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite(Header 32)in Keys' by lia.
rewrite(Header 40)in Nodes' by lia.
rewrite(Header 48)in Order' by lia.
rewrite(Header 80)in Cap' by lia.
rewrite Keys in Keys';injection Keys' as<-.
rewrite Nodes in Nodes';injection Nodes' as<-.
rewrite Order in Order';injection Order' as<-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
- exists ad,kind;split;[exact R|split;[|reflexivity]].
assert(Piece:YeW s hp tab segments records zones ad 40)by(right;left;auto).
unfold Yl in*;rewrite<-(Keep ad 40 Piece(ad+n2w(Yvu kind))%w).
+exact Slot.
+assert(Off:Yvu kind<=32)by(destruct kind;cbn;lia).
pose proof(Yon s hp tab segments records zones Dir ad 40 Piece)as(_&_&Fit).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QlO.
Module QoW.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import QlO QeB QdO Qat Qau Qa9 Qb5 QcF QcC.
Open Scope N_scope.
Definition Y9y {F}(s:state 64 F)hp directory segments records zones ceiling:= (forall b len,YeW s hp directory segments records zones b len ->w2n b+len<=ceiling) /\ (forall item,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo item)) ->YaB s hp item ->forall b len,YV item b len ->w2n b+len<=ceiling).
Lemma YeDm {F}(s:state 64 F)hp directory segments records zones ceiling:YcW s hp directory segments records zones ->w2n hp<=ceiling ->Y9y s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split.
- intros b len Piece;pose proof(Yon s hp directory segments records zones Dir b len Piece)as(_&_&End);lia.
- intros item _(Floor&Width&Stride&Contents)b len Piece.
pose proof(Yh1 _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_&_&End);lia.
Qed.
Lemma YeDn {F}(s t:state 64 F)hp top directory segments more records zones ceiling index:YcW s hp directory segments records zones ->Y9y s hp directory segments records zones ceiling -> (forall b len,YeW s hp directory segments records zones b len ->forall a,YD b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaB s hp index ->YaB t top index ->Y9y t top directory more records zones ceiling.
Proof.
intros Dir(Directory&Index)Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(YxF s t hp top directory segments more records zones Dir Keep b len Piece).
- intros item Name Ready b len Piece.
assert(At:Yo item=Yo index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(Yba t top top item index(YaQ t top item Ready)(YaQ t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
End QoW.
Module QvB.
Import Base Classical.
Import words.
Import panSem.
Import QoW Qe2 Qgq QeH QdO Qkv Qas Qae Qab Ql7 QWe.
Open Scope N_scope.
Definition YgU {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymp s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrl s bs pl rows n bo arr tx log builder buf segments records zones/\ YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell/\ Y9y s hp directory segments records zones ceiling.
Lemma YU4 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma YeDo {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->w2n hp<=ceiling ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Hp End.
pose proof(proj1 Dir)as H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions(YeDm s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma YCs {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Yj t=Yj s ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(YuX s t hp directory segments records zones Same Dir).
- split.
+change(Ymp(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(YeC2 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(Y9y(Yj t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End QvB.
Module QBX.
Import Base Classical.
Import words.
Import panSem.
Import QoW Qe2 QeH QdO Qas Qae Qab.
Open Scope N_scope.
Import finite_map.
Import Qb5 Qnr Qmu QvB QaJ Qa0 Qbi QaT Qat Qae Qc2 QbO Qbm QZ.
Definition YFP {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:Prop:=let builder:=BuilderKeyBuffer buf in let regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx in exists hp segments records zones old fresh index,Yn s hp/\YcW s hp directory segments records zones/\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\ List.Forall2(YaU s tx)tx_rows fresh/\ Ydn s hp regular(old++fresh) /\ (forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)) ->YaB s hp r) /\ (forall r,List.In r(old++fresh) ->YvK segments records zones r) /\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) /\ Yaw index=28/\w2n arr+128<=w2n(Yo index) /\YaB s hp index/\ Yau(YPu bs tx(old++fresh))index/\Yau(fun b len=>b=buf/\len=64)index/\ YvK segments records zones index/\YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell/\Y9y s hp directory segments records zones ceiling.
Theorem YeDp {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->YFP s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp&segments&records&zones&Dir& (old&fresh&B&T&Group&Sep) &Ix&Floor&Bound&Regions&Reads).
pose proof Dir as(Ptr&_).
destruct(Ix hp old fresh Ptr B T Group)as(index&Name&Width&Order&Ready&Apart&Scratch&SepIndex).
exists hp,segments,records,zones,old,fresh,index.
split;[exact Ptr|split;[exact Dir|split;[exact B|split;[exact T|split;[exact(Y8M s hp _ _ Group)|]]]]].
split;[intros r In _;exact(proj1(proj1 Group r In))|].
exact(conj Sep(conj Name(conj Width(conj Order(conj Ready(conj Apart(conj Scratch(conj SepIndex(conj Floor(conj Bound(conj Regions Reads))))))))))).
Qed.
End QBX.
Module QqA.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QeR Qab QJ QaJ Qau Qae Qad.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QaR QcF QaT.
Lemma Yif {F}(s:state 64 F)hp top base specs xs ys:List.Forall2(YaU s base)specs xs ->List.Forall2(YaU s base)specs ys -> (forall r,List.In r xs ->Ybl s hp r) ->(forall r,List.In r ys ->Ybl s top r) ->xs=ys.
Proof.
intros X;revert ys;induction X as[|spec r rest xs Bound X IH];intros ys Y Rx Ry;inversion Y;subst;[reflexivity|].
match goal with Other:YaU s base spec ?peer|-_=>assert(E:r=peer)by(apply(Yba s hp top r peer(Rx r(or_introl eq_refl)) (Ry peer(or_introl eq_refl)));destruct Bound as((_&A) &_);destruct Other as((_&B) &_);congruence);subst peer end.
f_equal;apply IH;[assumption|intros q I;apply Rx;now right|intros q I;apply Ry;now right].
Qed.
Theorem YeDq {F}(s t:state 64 F)bs tx msg fence first hp stop owns packet bytes:Y7 s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n msg+176<=w2n packet ->owns packet bytes ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Y7 t bs tx msg fence first owns.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span After Own BG TG Dom Byte Write.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg| (r&b&n&I&Seg&Cell)]]];apply Write;unfold YD in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b n Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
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
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto.
Qed.
End QqA.
Module QLc.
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
Import Qe2 Qat QbV Qbi QbO Qa0 Qc2 Qnr Qau QfS Qae QaJ QBX QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QaR QiN QdO Qbm QbE Qdq QoW QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN QQ QbO Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 QaR QqA Qmu QlO.
Definition YAv {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor packet bytes:Prop:=let builder:=BuilderKeyBuffer buf in let regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx in exists hp segments records zones old fresh index,Yn s hp/\YcW s hp directory segments records zones/\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\ List.Forall2(YaU s tx)tx_rows fresh/\ Ydn s hp regular(old++fresh) /\ (forall r,List.In r(old++fresh) -> (List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)) ->YaB s hp r) /\ (forall r,List.In r(old++fresh) ->YvK segments records zones r) /\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) /\ Yaw index=28/\w2n arr+128<=w2n(Yo index) /\YaB s hp index/\ Yau(YPu bs tx(old++fresh))index/\Yau(fun b len=>b=buf/\len=64)index/\ YvK segments records zones index/\YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell/\(forall b len,YeW s hp directory segments records zones b len ->YU b len packet bytes) /\ (forall b len,YV index b len ->YU b len packet bytes).
Theorem YeDr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:mapped s ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YAv t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&DirAway&IndexAway)Ptr Stop Grow Tables Own Packet Accounts K Dom Byte Write.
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
destruct(Yon s hp dir parts records zones Dir b len Piece)as(_&_&End);pose proof(DirAway b len Piece)as Far;apply Write;[lia|destruct Far;[left|right];lia]. }
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(IndexAway b len Seg)as Far;destruct(Ydw s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|destruct Far;[left|right];lia]. }
pose proof(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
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
split;[intros b len Q;apply DirAway;exact(YxF s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
Theorem YeDs {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes:mapped s ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YFP t bs pl rows n bo arr tx log buf cell dir floor(w2n top).
Proof.
intros M C H T Grow Tables Owned After Names Index Dom Byte Write.
destruct(YeDr s t bs pl rows n bo arr tx log buf cell dir floor hp top msg fence first owns packet bytes M C H T Grow Tables Owned After Names Index Dom Byte Write)as(h&parts&records&zones&old&fresh&index&Ptr&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Gap).
unfold Yn in Ptr,T;rewrite T in Ptr;injection Ptr as<-.
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
exact(YeDm t top dir parts records zones(w2n top)Dir(N.le_refl _)).
Qed.
Lemma YeDt {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling packet bytes:YFP s bs pl rows n bo arr tx log buf cell dir floor ceiling ->ceiling<=w2n packet ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h&parts&records&zones&old&fresh&index&H&D&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads)L.
exists h,parts,records,zones,old,fresh,index.
do 17(split;[assumption|]).
split;intros b len Piece;left;[pose proof(proj1 Reads b len Piece)|pose proof(proj2 Reads index Name Ready b len Piece)];lia.
Qed.
End QLc.
Module QavU.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QED QhX QaE QiN Qcx QdY QbE Qdq Qbm Qa0 Qad Qae QbO.
Open Scope N_scope.
Lemma YeDu {F}(s t:state 64 F)pl rows n bo arr idx w builder hp next:let bs:=w_bs w in let tx:=w_ts w in let log:=w_log w in Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_tables s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y6N s t ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log ->Ya6 t bs pl rows n bo arr tx log builder.
Proof.
intros bs tx log(h&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)State H Ht Al Span Gl D B W;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof State as(hp0&a&d&e&Ph&_&_&_&_&_&_&_&_&_&Past&Gap&Fit&_&Bgap&Bt&Lr&Lw&Ls&End&_&_&_&_&_&_&Sep&Rest).
assert(SepB:=Sep log YP(or_intror(conj eq_refl eq_refl))).
exists next,old,fresh;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite(Gl(strlit "bs")ltac:(cbn;auto 8));exact Bs|split;[rewrite(Gl(strlit "ts")ltac:(cbn;auto 8));exact Ts|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;[lia|destruct SepB;unfold bs in*;lia]]|exact Block].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact D|intros x[Lo E];apply W;unfold tx,log in*;lia]|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(Ycy0 s t hp next _ _ Gr(proj1 Span)D B);intros x Earlier Apart;apply(W x Earlier).
apply(Apart log YP);left;unfold YbE;right;right;right;left;right;auto.
Qed.
End QavU.
Module QavV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import Qbj.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 Qan QaNv QNn QaNw Qnb QaNx QaNz QPX QG Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qac Qab1 QEC Qbj QRR Qab2 QhB Qaq Qci Qex.
Import SourceSemantics.
Import Qu2 QDE.
Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Example empty_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst)&&keeps_key k empty_account_family Yg7)Yys=true.
Proof. vm_compute;reflexivity. Qed.
Import QavU Qcx.
Theorem YeDv {F}(start s t:state 64 F)bo arr idx w pl rows n builder:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->withdrawal_tables s bo arr idx w ->Ya6 s(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder ->evaluate(Yg7,s)=(None,t) ->Ya6 t(w_bs w)pl rows n bo arr(w_ts w)(w_log w)builder.
Proof.
intros M Base Site St Group Run;pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof St as(hp&a&d&e&Hp&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&_).
assert(Range:YgZ s).
{ exists hp;split;[exact Hp|unfold Yt2;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Yg7,s)Site eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&Pt&_&Top&Align).
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_empty")[]Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look;destruct(YbWM(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Hp|lia])Body)as(other&Pn&Size&Bound).
assert(Pt':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Pn).
unfold Yn in Pt';rewrite Pt in Pt';injection Pt' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YeDu s t pl rows n bo arr idx w builder hp next Group St Hp Pt Align(conj Size Bound));try assumption.
- intros key In;pose proof empty_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All key In);apply andb_true_iff in All as(OK&Check);exact(Yao _ _ OK(_,s)(proj1 Ms)Check _ _ Run).
- intros x Old _;apply(YcbN s t hp Ms Hp Hi Run);lia.
Qed.
End QavV.
Module QxE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qe2 Qcx Qas Qw5 Qld QeB Qauq QiL QiI Qc2 QbO Qat Qau Qa9 QdO Qb5 QQ QG QT QJ Qac Qae Qad Qe7 QoW QvB.
Open Scope N_scope.
Theorem YeDw {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya6 t bs pl rows n bo arr tx log builder/\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yn in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yn in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:YdP(YbE bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,YeW s hp directory parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(Yon s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yd3c s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(YqC s t hp top directory parts parts records zones Dir M Dom Byte NewHp(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeBz s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones Snap(Y7t _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(Yh1 _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(YeDM s t bs pl rows n bo arr tx log builder hp top buf parts records zones Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
apply(YeDn s t hp top directory parts parts records zones ceiling index Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
Qed.
Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(YeDo s hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog OldHp(N.le_refl _))as Before.
destruct(YeDw s t hp top bs pl rows n bo arr tx log buf cell directory floor(w2n hp)M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated&Bound).
exact(conj Updated(YU4 t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import QDE Qbj QhB Qci Qaq Qex Qu2 QavV QIp Qab Qan Qag Qby.
Example empty_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family Yg7) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n hp ->evaluate(Yg7,s)=(None,t) ->exists top,table_heap_frame s t hp top/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:YgZ s).
{ exists hp;split;[exact Ptr|unfold Yt2;change(w2n hp<=scratchStart)in Limit;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(YxZ QG.entry_call start 0(proj1 M)B(Yxd start M B) (Yg7,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&P&_&_&Align).
destruct(Ydh s t(Some(strlit "a"))(strlit "acct_empty")_ Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look.
destruct(YbWM(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Ptr|lia])Body)as(other&Q&Size&Upper).
assert(Q':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Q).
unfold Yn in Q',P;rewrite Q' in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C&Key).
exact(Yao _ _ C(Yg7,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(YcbN s t hp Ms Ptr Limit Run);lia.
Qed.
Theorem YeDx {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg7 s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n YG<=w2n bs ->evaluate(Yg7,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&_).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia)Run)as(top& [Old New Align Span _ _ Domain Byte Keep] &Names).
exact(active_catalog_older_frame s t hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group Catalog Old New Align Span Domain Byte(fun a _ H=>Keep a H)Names).
Qed.
End QxE.
Module QZ6.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qb5 QER QJZ QN QT QJ Qab QaH QaM Qby QaX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example wrapper_catalog_globals:forallb(fun k=>forallb(Qag.entry_ok k YdMb)(functions guestAst)) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End QZ6.
Module QavW.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbB QBI QyH QnL Qkf Qel QqE Qvl QER QZ6 Qg6 QaX QaM QgM Qak Qbb Qae Qby Qb5 Qji QaH QcL QR5 QZ QUd QU Qad QN QT QJ Qaf QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YeDy {F}(s t:state 64 F)packet msg:code s=Yi ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->eval s YOi=Some(ValWord(n2w 0)) ->evaluate(Yd9,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post,reached Yd9 s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Yj en=Yj s/\Ya en(strlit "msg")msg/\reached Yd9 s Ylp post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Ylp,post)=(Some(panSem.Return(ValWord packet)),t).
Proof.
intros C Out Msg Guard E;rewrite(proj2 Ysu)in E.
set(sel:=If YOi create_branch YMs).
assert(Route:evaluate(sel,s)=evaluate(YMs,s)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel Ylp,s)=(Some(panSem.Return(ValWord packet)),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
destruct(evaluate(YMs,s))as[[r|]post]eqn:Call.
{ injection E as -> ->;exfalso;exact(YiM YMs eq_refl _ _ _ Call). }
rename E into Results.
destruct(YqI _ _ _ _ _ Call)as(vs&p&ls&rt&value&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycq,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C D Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
set(post:=set_var(strlit "frame")value(set_locals(locals s)mid))in*.
destruct(YbDS post t _ Results)as(out&frame&Word&Fr).
assert(Ret:value=ValWord frame).
{ unfold post,Ya in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;now injection Fr. }
subst value.
assert(Tick:clock s<>0)by exact(YB6 _ _ _ _ _ Call).
assert(Left:reached Yd9 s sel s)by(unfold sel;rewrite(proj2 Ysu);eapply reached_child;[apply reached_root|apply seq_left_run]).
assert(Enter:reached Yd9 s Ycq en).
{ eapply reached_child;[eapply reached_child;[exact Left|exact(branch_run _ _ _ _ _ Guard)]|].
eapply(called_run _ _ _ _ Ycq ls rt);exists vs;auto. }
assert(At:reached Yd9 s Ylp post).
{ rewrite(proj2 Ysu);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel Ylp s post Route). }
assert(Bind:Ya post(strlit "out")packet).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(Message:Ya en(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Msg;rewrite Msg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as LocalShape _;unfold en;rewrite<-LocalShape;reflexivity. }
exists en,mid,frame,post;exact(conj Enter(conj Exec(conj eq_refl(conj Message(conj At(conj eq_refl(conj Bind Results))))))).
Qed.
Theorem YeDz {F}(s t:state 64 F)msg ptr packet:code s=Yi ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame post last stop,reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ reached Ybk s Ylp post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Ylp,post)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\Ya en(strlit "msg")msg/\w2n msg+176<=w2n packet/\ table_heap_frame s en packet stop/\w2n packet+96<=w2n stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(Yhh _ _ _ _(proj1 Ysu)_ _ _ _ _(reached_root Ybk s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route YpR YhO s Yd9 route)in Steps.
destruct(YTc s route Yd9 msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQp(strlit "out")Yd9 ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
destruct(YeDy route last packet msg(YN _ _ C _ _ Visit)Out Arg(YczF route last msg ptr _ Arg Read Low E)E)as(en&mid&frame&post&Enter&Body&EnFrame&Message&At&Frame&Bind&Results).
destruct(Ykq _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YzA s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YN5 s route Yd9 packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yn en stop)by(change(Yn(Yj en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yj en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YCm key(Reflected key In)s route Yd9 packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbH _ _ _ _ Full).
- exact(QUd.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yj en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At) (conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End QavW.
Module QavX.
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
Import Qak Qaj Qam QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qax Qam Qak Qaj QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qasc Qef QgV QhA Qas5 QaQ Qha QnL Qxe QaK QaO Qdd Qaj.
Lemma YeE0 {F} copies tail(s t:state 64 F)out a ret:Ya s(strlit "out")out ->(forall d src,List.In(d,src)copies ->a<>(out+n2w d)%w) ->evaluate(copy_fields copies tail,s)=(Some(panSem.Return ret),t) ->exists u,evaluate(tail,u)=(Some(panSem.Return ret),t) /\code u=code s/\Ya u(strlit "out")out/\memory u a=memory s a.
Proof.
revert s;induction copies as[|[d src]tl IH];intros s O Away Run.
- exists s;auto.
- destruct(Yc4 _ _ _ _ _ _ Run)as(v&Write&Next).
destruct(Yvb _ _ _ _ Write)as(x&Read);destruct(YgT s _ x Read)as(w& ->).
destruct(YbT _ _ _ _ _ _(Ybj s _ out(n2w d)O)Read Write)as(_&_&Keep).
pose proof(proj1(Ybr _ _ _ _ Write))as Loc.
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite Loc;exact O).
destruct(IH v Ov(fun d src I=>Away d src(or_intror I))Next)as(u&E&C&U&Mem).
exists u;split;[exact E|split;[rewrite C;exact(evaluate_code_invariant _ _ _ _ Write)|split;[exact U|rewrite Mem;exact(Keep a(Away d src(or_introl eq_refl)))]]].
Qed.
Theorem YeE1 {F}(s t:state 64 F)out a ret:code s=Yi ->Ya s(strlit "out")out -> (forall i,i<96 ->a<>(out+n2w i)%w) ->evaluate(Ylp,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C O Away Run;rewrite(proj1 result_shape)in Run.
assert(Safe:forall d src,List.In(d,src)YbDN ->a<>(out+n2w d)%w).
{ intros d src I;apply Away;cbn[YbDN List.In]in I;repeat destruct I as[I|I];try contradiction;injection I as<- <-;lia. }
destruct(YeE0 YbDN YbDO s t out a ret O Safe Run)as(x&E&Cx&Out&Kept).
rewrite(proj1(proj2 result_shape))in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&value&mid&u&_&Look&Body&Tail& ->).
assert(D:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
assert(Code:code x=Yi)by congruence.
pose proof(Yal _ _ _ _ _ _ _ _ _ Code D Look)as ->.
assert(M:memory mid=memory x).
{ exact(f_equal fst(@YgH F(fun _=>false)ltac:(intros f H;discriminate H) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock x))mid _ Code Body)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Oe:Ya entry(strlit "out")out)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sep:forall i,List.In i[72;16;24;8;80;88] ->a<>(out+n2w i)%w).
{ intros i I;apply Away;repeat destruct I as[<-|I];try contradiction;lia. }
destruct(YbDM _ _ _(proj2(proj2 result_shape))entry u _ out _ Oe Sep(or_intror(ex_intro _ ret eq_refl))Tail)as(_&W).
change(memory u a=memory s a);rewrite W;change(memory mid a=memory s a);now rewrite M.
Qed.
End QavX.
Module QavY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QvB QoW Qld QeB QdO Qb5 QTm QcC Qdw QaD Qas Qat QdY Qa9 Qau Qae QbE QaT QJ QQ.
Open Scope N_scope.
Theorem YeE2 {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns(packet protected:word64) (size bytes:N): (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->owns protected bytes ->w2n fence<=w2n packet ->w2n protected<=w2n packet ->w2n packet+size<=w2n protected+bytes -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+size<=w2n a) ->memory t a=memory s a) ->YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Ptr Top Domain Byte DirectoryName IndexName Protected PacketFloor PacketLow PacketHigh Keep.
pose proof(proj1 Dir)as H;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct Tables as(h&os&fs&ws&Hw&_&_&BsEnd&TxEnd&LowMsg&HighMsg&FirstEnd&_&_&B&X&_&All&_).
unfold Yn in Hw;rewrite Ptr in Hw;injection Hw as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Full:Yeq s hp owns(os++fs)).
{ apply(Ycxz s hp owns((os++fs)++ws));[intros r Mem;apply in_or_app;now left|exact All]. }
destruct(Yrs s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group B X Full)as(<- & <-).
assert(KeepTable:forall r b len a,List.In r(old++fresh) ->YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r b len a Mem Seg(Lo&End).
destruct(proj1 Full r Mem)as((FloorT&Width&Stride&Contents) &Apart).
pose proof(Yh1 _ _ _ _ _ _ Contents FloorT Stride b len Seg)as(_&_&Cap).
pose proof(Apart protected bytes b len Protected Seg)as Outside.
apply Keep;[lia|destruct Outside;lia]. }
assert(BsFrame:Ypp s t bs 80).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
assert(TxFrame:Ypp s t tx 72).
{ split;[exact Domain|intros a(L&H);apply Keep;[lia|left;lia]]. }
destruct(YeAI s t hp hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)old fresh Bo Tx Group(N.le_refl _)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte BsFrame TxFrame KeepTable)as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeW s hp directory parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len D a(L&H);pose proof(proj1 Reads b len D).
apply Keep;[lia|left;lia]. }
destruct(Ix hp old fresh Ptr Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexReady:YaB t hp item).
{ pose proof Ready as(B0&W&Stride&Contents).
split;[exact B0|split;[exact W|split;[exact Stride|]]].
apply(Ygu s t hp hp _ _ _(table_lanes item)_ Contents(N.le_refl _)W eq_refl Domain Byte).
intros b len a S(L&H);pose proof(proj2 Reads item Index Ready b len S).
apply Keep;[lia|left;lia]. }
exists hp,parts,records,zones;split.
- exact(YqC s t hp hp directory parts parts records zones Dir M Domain Byte Top(N.le_refl _)(or_introl eq_refl)DirectoryName DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros top post fresh' H' B' T' G';unfold Yn in H';unfold Yn in Top.
rewrite Top in H';injection H' as<-.
destruct(Yrs t hp hp bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
exact(YeDn s t hp hp directory parts parts records zones(w2n fence)item Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
Theorem YeE3 {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&Low&High&_).
exact(YeE2 s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns msg fence 176(w2n first-w2n fence)Cover M Tables C Ptr Top D B Names Index ltac:(apply Cover;right;auto)Low Low ltac:(lia)Keep).
Qed.
End QavY.
Module QWK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfP Qd8 ProtectedGlobal Qa4 Qh6 QbQ Qap Qaa Qby Qae Qad QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YeE4 {F}(s t:state 64 F)child rec ret hp keys:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)keys=true -> (forall k,List.In k Yd8w ->List.In k keys) ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YkC s child ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->table_heap_frame s t hp hp/\ (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Check Cover M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run.
destruct(Yd8y s t child rec ret keys Check M Empty Ev Cur Fr Gap Q Run)as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:forall k,List.In k Yd8w ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(Keys k(Cover k I))).
split;[constructor|exact Keys].
- exact Ptr.
- unfold Yn;rewrite Names by(cbn;tauto);exact Ptr.
- exact Align.
- exact(conj(N.le_refl _)High).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- exact Dom.
- exact Byte.
- intros a Bound;apply Keep;destruct Fr as(_&Limit&_);change(w2n child+280<=2965299200)in Limit.
change(w2n Yy)with scratchStart in High;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QWK.
Module QavZ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qby QDS Qdw QaD Qacp QxE Qas Qb5 QvB QQ.
Open Scope N_scope.
Theorem YeE5 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YJ2 s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(YeDw s t hp top bs pl rows n bo arr tx log buf cell directory floor ceiling M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem YeE6 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
apply(YeE5 s t hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first(w2n fence)owns).
Qed.
End QavZ.
Module QMz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QfP QWK Qd8 QavZ Qdw QvB QaD Qas Qb5 Qby Qap QbQ QQ QN QT QJ ProtectedGlobal Qa4 Qh6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ysi:= [strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example handler_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)Ysi=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeE7 {F}(s t:state 64 F)child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YkC s child ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeE4 s t child rec ret hp Ysi handler_catalog_keys ltac:(intros k I;cbn[Yd8w Ysi List.In List.map]in*;tauto)M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame&Keys).
apply(YeE6 s t hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End QMz.
Module Qava.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavX QnL Qab6 QavY Qau Qdw QaD QvB Qas QMz ProtectedGlobal Qa4 Qae QU Qaa QQ QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example result_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 5)Ylp)Ysi=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeE8 {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->mapped s ->Ya s(strlit "out")packet ->w2n msg+176<=w2n packet ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ylp,s)=(Some(panSem.Return rv),t) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp&os&fs&ws&Ptr&Align&High&BsEnd&TxEnd&Fence&_&FirstEnd&_&_&_&_&_&_&_&Bounds).
assert(Keys:forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbU k _(YbM k 5)Ylp(Check k K)s t _(proj1 M)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->memory t a=memory s a).
{ intros a Bound Apart;refine(YeE1 s t packet a rv(proj1 M)Out _ Run).
intros i I E;subst a;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Yd48 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp packet 96 protected bytes Tables Ptr Top Align(conj(N.le_refl _)High)_ _ Domain Byte Owned Low End _ _ _ _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+unfold YU;right;lia.
+unfold YU;right;lia.
+unfold YU;right;lia.
+intros a _;exact(Keep a).
- refine(YeE2 s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ Owned ltac:(lia)Low End Keep).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
Qed.
End Qava.
Module QF9.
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
Import QQ QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qaz Qbi Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import Qas Qc2 QbO Qcx QdO QCf Qauk Qe2 Qaus QoW QvB QeH QcC Qaz.
Theorem YeE9 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop)ceiling:let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,external b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeBo s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart ltac:(intros xs ys B' Y' Gr';destruct(Yrs s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(YeC4 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)as(Index' &h&dest&index&OldHp&NewHp&Name&Same&Old&New).
unfold Yn in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YeA1 hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeDk hp parts records zones more records zones bs tx buf cell Progress ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(YeDn s t hp top directory parts more records zones ceiling index Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.
Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,external b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_).
pose proof(YeDo s h bs pl rows n bo arr tx log buf cell directory floor(w2n h)Catalog Ptr(N.le_refl _))as Before.
destruct(YeE9 s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret external(w2n h)Group Before Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run)as(Updated&Keep).
exact(conj(YU4 t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem YeEA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret:let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->Yeq s h owns(os++fs) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/False \/exists q,List.In q(os++fs) /\Yo q<>tab/\YV q b len) /\YD b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b&len&R&W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(withdrawal_catalog_owned_record_set s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret(fun _ _=>False)Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Run)).
Qed.
End QF9.
Module Qavb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QF9 QvB QaD Qdw Qhl Qacp Qat QdY QcC Qc2 QbO Qa0 Qbi Qbm QaT Qas Qaz QZ QU QN QT QJ QQ Qae QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeEB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:let builder:=BuilderKeyBuffer buf in let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaL]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yn s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Ready:Yeq s hp owns(old++fresh))by(eapply Ycxz;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->Yeq s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yau owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Yrs s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd3j s t bs tx msg fence first owns block_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd3j s t bs tx msg fence first owns transaction_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(YeE9 s t bs pl rows n bo arr tx log buf cell directory floor block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run).
Qed.
End Qavb.
Module QLG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qavb Qas QvB QaD Qdw Qat QeO Qrz QbE Qa0 QaT Qbm Qaz QZ QU Qab QN QT QJ QQ QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Definition query_owned(addr:word 64):=w2n addr+20<=dimword 64/\forall a,YcI addr 20 a ->exists b len,owns b len/\YD b len a.
Definition YuD ceiling(s:state 64 F):=YaV s bs tx msg fence first owns/\ YgU s bs pl rows count bo arr tx log buf cell directory floor ceiling.
Lemma YGv ceiling(s t:state 64 F):Yj t=Yj s ->YuD ceiling s ->YuD ceiling t.
Proof.
intros Frame(Tables&C);split.
- change(YaV(Yj t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YCs s t bs pl rows count bo arr tx log buf cell directory floor ceiling Frame C).
Qed.
Theorem YeEC ceiling(s t:state 64 F)addr:mapped s ->YuD ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->YuD ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YGv ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yo item))by(change(Yl(Yj ent)tx 8=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(YeEB ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yo item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(YGv ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem YeED ceiling(s t:state 64 F)addr ret:mapped s ->YuD ceiling s ->query_owned addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YuD ceiling t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block In)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YGv ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yo item))by(change(Yl(Yj ent)bs 72=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(YeEB ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaL(Yo item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(YGv ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End QLG.
Module Qavc.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QavW Qava QaX QaH QbB Qkf Qas Qby Qdw Qb3 Qacp QaD QxE QvB QZ QU Qab Qac QQ QJ.
Open Scope N_scope.
Theorem YeEE {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists en mid frame stop,reached Ybk s Ycq en/\evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya en(strlit "msg")msg/\table_heap_frame s en packet stop/\ YaV en bs tx msg fence first(Yai owns packet stop) /\ YgU en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (YaV mid bs tx msg fence first(Yai owns packet stop) ->YgU mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV t bs tx msg fence first(Yai owns packet stop) /\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Run.
destruct(YeDz s t msg ptr packet(proj1 M)Msg Region Cell Low Run)as(en&mid&frame&post&last&stop&At&Body&ResultAt&Post&Out&Result&Final&Message&Room&Layout&Span96&Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(YeDw s en packet stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a)Keys))as Retained.
pose proof(Ycyh s en bs tx msg fence first packet stop owns Tables Heap Top Align ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
intros Mt Mc.
assert(Pt:YaV post bs tx msg fence first(Yai owns packet stop)).
{ change(YaV(Yj post)bs tx msg fence first(Yai owns packet stop));rewrite Post;exact Mt. }
pose proof(YCs mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(YeE8 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own)) (or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia) (path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt&Lc).
split.
- change(YaV(Yj t)bs tx msg fence first(Yai owns packet stop));rewrite Final;exact Lt.
- exact(YCs last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qavc.
Module QKd.
Import Qai.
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
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import QaT QG Qei.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qag QbY Qab Qaz Qbi Qat QfS QbV Qa0 Qas Qc2 QjP Qei Qa9.
Import alignment.
Import QJi QKC Qcx QfS Qau QhF QcC QI0 QdO Qauq Qp9 Qe2 QeX QeH QiL QEf QauT.
Theorem YeEF {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YJT s bs pl rows n bo arr ->YcW s hp0 directory parts records zones ->Y66 s hp0 bs parts records zones ->YxE directory records zones floor ->floor<=w2n hp0 ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->YcP parts records zones bs 80 ->YcP parts records zones cell 8 ->YcP parts records zones keybuf 64 ->YcP parts records zones(YE bs)52 ->exists tx log,Yn s tx/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf/\w2n arr+128<=w2n keybuf/\w2n keybuf+64<=w2n tx/\ Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs(hp&log&buf&old&r&H&J&Buf&Align&Arr&Fit&Bl&Gr&ND&Bounds&Index&Width&Order&Ready&Apart&Scratch)Dir LayoutFloor HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold Yn in H;rewrite(proj1 Dir)in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as<-.
destruct(Ys3 start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T&Bg&Dom&Byte&Cells).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPJ start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YcmC t hp stop tx_rows(Yac hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
pose proof(YcyC s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bl)as B.
pose proof(Ycy6 s t hp stop _ old fresh Gr(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)ltac:(lia)Dom Byte Cells Layout)as Group.
destruct(Ye9y start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)as(last&_&_&_&FinalDir).
pose proof(proj1 FinalDir)as Last;unfold Yn in Last,Q;rewrite Q in Last;injection Last as<-.
set(more:=YqW parts hp stop).
assert(Progress:YpJ hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->YcP more records zones b len).
{ intros b len Min Max;pose proof Dir as(_&_&_&Bound&_&Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p&cap&P&L&R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:Ya6 t bs pl rows n bo arr hp log(BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(Ycy2 s t hp stop _ old fresh Gr ND ltac:(lia)Layout)|split;[exact Group|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
exists stop,more,records,zones;split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+exact(YeBy s hp q parts records zones more records zones(proj1(proj1 Gr q Earlier)) (proj1 LayoutFloor old Bl(fun r In=>proj1(proj1 Gr r In))q Earlier)Progress).
+intros b len Seg.
destruct(YcmE t stop fresh _ q Layout New)as(hq&Start&_&Rq).
pose proof(YuG t hq q Rq b len Seg)as Low.
pose proof(Ydw t stop q b len(proj1(proj1 Group q(in_or_app _ _ _(or_intror New))))Seg)as(_&End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(Y1i hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(Y1i hp parts records zones more records zones cell 8 CellRegion ltac:(lia)Progress)|].
split;[exact(Y1i hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(Y1i hp parts records zones more records zones(YE bs)52 CodeRegion ltac:(lia)Progress). }
intros h xs ys Heap Bx Ty G;unfold Yn in Heap;rewrite Q in Heap;injection Heap as<-.
assert(X:old=xs)by(refine(Yv9 t stop stop bs _ old xs B Bx _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yv9 t stop stop hp _ fresh ys Slots Ty _ _);intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists r;split.
+rewrite(Yao _ _(proj1 fresh_keeps_index_global) (_,s)(YN _ _(proj1 M)_ _ At)(proj2 fresh_keeps_index_global)_ _ Run);exact Index.
+split;[exact Width|split;[exact Order|split]].
*destruct Ready as(L&W&Wide&Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ygu s t hp stop _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(Yh1 s hp _ _ _ _ Content L Wide b len Seg)as(Lb&_&End).
unfold YD in Cell;apply Cells;lia.
*split.
2:{ exact(conj Scratch(YeBy s hp r parts records zones more records zones Ready(proj2 LayoutFloor r Index Ready)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q&In&Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(YcmE t stop fresh _ q Layout N)as(hq&Start&_&Rq).
pose proof(Ydw t hq q b len Rq Sq);pose proof(Ydw s hp r c k Ready Seg);right;lia.
Qed.
End QKd.
Module Qnx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcb QKd Qe2 Qc4 Qcx Qas Qak QG QN QT QJ QQ Qai QaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YSp(system:bool):prog 64:=if system then Yh guestFn_process_unchecked_system_transaction else Yae.
Definition Ydv(system:bool):prog 64:=match YSp system with Seq _ tail=>tail|_=>Skip end.
Example checked_transaction_fresh_prefix system:YSp system=Seq Qc4.fresh_tx_call(Ydv system).
Proof. destruct system;reflexivity. Qed.
Theorem YeEG {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start(YSp system)s ->evaluate(YSp system,s)=(Some(panSem.Return rv),t) ->YbR s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists mid tx log keybuf directory floor,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ reached(YSp system)s(Ydv system)mid/\ evaluate(Qc4.fresh_tx_call,s)=(None,mid) /\ evaluate(Ydv system,mid)=(Some(panSem.Return rv),t) /\ lower<=clock mid/\ YbR mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya6 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(YaG Qc4.fresh_tx_call(Ydv system)s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YeAl start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh C)as Kept.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeEF start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj Active Buf)))))))))).
Qed.
Theorem YeEH {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->reached QG.entry_call start(YSp system)s ->evaluate(YSp system,s)=(Some(panSem.Return rv),t) ->YbR s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists mid tx log keybuf directory floor,reached(YSp system)s(Ydv system)mid/\ evaluate(Qc4.fresh_tx_call,s)=(None,mid) /\ evaluate(Ydv system,mid)=(Some(panSem.Return rv),t) /\ lower<=clock mid/\ YbR mid bo arr pl rows n bs cell/\ w2n arr+128<=floor/\ w2n arr+128<=w2n keybuf/\aligned 3 keybuf/\w2n keybuf+64<=w2n tx/\ Ya6 mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log keybuf cell directory floor/\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
destruct(YeEG start s t system lower bo arr pl rows n bs cell rv M B U P Cut At Run C CellOrder)as(w_mid&w_tx&w_log&w_keybuf&w_directory&w_floor&_&Result).
exists w_mid,w_tx,w_log,w_keybuf,w_directory,w_floor;exact Result.
Qed.
End Qnx.
Module QJR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qe2 QF9 QEC Qcx QkW Qa0 Qbm QaT QbO Qas Qaz Qab QaA QQ QN QT QJ QZ Qat QbE Qc2 QaL QU QcH Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YeEI(block:bool):prog 64:=YGm(if block then BlockRead else TransactionRead)(Var Local(strlit "addr"))(Const(n2w 1)).
Theorem YeEJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(YeEI block,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaL else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaL]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yo r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybv s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybv s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YGo kind)=Some(ValWord(Yo r))).
{ destruct block;cbn[kind base row]in*.
- exact(YEi s "bs" bs 72(Yo r)Bs Slot).
- exact(YEi s "ts" tx 8(Yo r)Ts Slot). }
change(evaluate(YGm kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YGo kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yj en=Yj s)by(reflexivity).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(withdrawal_scan_catalog_frame s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:Yl en base(record_offset row)=Word(Yo r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,owns b len/\YD b len a).
{ intros a In;rewrite Width in In.
refine(Yzg bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yo r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Ycz8 en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Keep).
split;[exact Tables|split].
- apply(withdrawal_scan_catalog_frame last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(YeEA en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.
Theorem YeEK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(YeEI block,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(YeEJ s t bs pl rows n bo arr tx log buf cell directory floor block addr M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables&Final&Keep).
split;[exact Tables|split;[exact Final|]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold YbE;right;right;right;right;right;split;reflexivity.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QJR.
Module QFD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJR Qe2 Qxc Qw5 QeH QeB QdO Qas Qcx Qaz QEC QeO QHD Qkt Qc7 QaU Qab Qic QaY QyJ Qb9 Qah Qan Qrq Qai QaB QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Lemma YHA {F}(s t:state 64 F):Yj t=Yj s ->active_catalog s ->active_catalog t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya6(Yj t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(withdrawal_scan_catalog_frame s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame:=YHA.
Theorem YeEL {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeEK x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
destruct(YaG(YeEI true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Ykz _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeEM input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YeEL s t addr rv observe Preserve(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd6P input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeW en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeDN input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End QFD.
Module QLA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFD QxE Qu2 Qfv Qaw QbC Qe2 Qby QdO Qas Qcx Qaz QEC Qc7 Qab Qic Qb9 Qah Qan Qai QaB QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeEN input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site,Witness.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YeEM bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yaa _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeDx start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.
End ActiveAccountLookup.
End QLA.
Module Qli.
Import Base.
Import panLang.
Import panSem.
Import QJ QaM Qbl Qaq.
Section Prefix.
Variable mark:prog 64->bool.
Definition YeEO p q:=p=q \/q=before_mark mark p.
Lemma YeEP {F} p q(s t:state 64 F)a:YeEO p q ->child_run q s a t ->exists b,child_run p s b t/\YeEO b a.
Proof.
intros[->| ->]Step;[exists a;split;[exact Step|left;reflexivity]|].
destruct p;cbn[before_mark]in Step;match type of Step with context[if ?cond then _ else _]=>destruct cond eqn:Test end;try solve[inversion Step];try solve[exists a;split;[exact Step|left;reflexivity]].
all:inversion Step;subst;try first[eexists;split;[eapply dec_run;eassumption||reflexivity|right;reflexivity]|eexists;split;[apply seq_left_run|left;reflexivity]|eexists;split;[eapply seq_right_run;eassumption|right;reflexivity]|eexists;split;[eapply bound_run;eassumption|left;reflexivity]|eexists;split;[eapply continuation_run;eassumption||reflexivity|right;reflexivity]].
Qed.
Lemma YeEQ p q f args:YeEO p q ->YJ q f args ->YJ p f args.
Proof.
intros[->| ->]Call;[exact Call|];destruct p;cbn[before_mark]in Call;match type of Call with context[if ?cond then _ else _]=>destruct cond end;exact Call||contradiction.
Qed.
Theorem Yg4 {F} root(start s:state 64 F)p u q f args:reached root start p s ->reached(before_mark mark p)s q u ->YJ q f args ->exists site,reached root start site u/\YJ site f args.
Proof.
intros Orig R.
assert(Images:exists site,reached root start site u/\YeEO site q).
{ induction R as[|a v b t At(site&Path&Rel)Step].
- exists p;split;[exact Orig|right;reflexivity].
- destruct(YeEP _ _ _ _ _ Rel Step)as(next&Edge&More).
exists next;split;[eapply reached_child;eassumption|exact More]. }
destruct Images as(site&Path&Rel);intro Call;exists site;split;[exact Path|exact(YeEQ _ _ _ _ Rel Call)].
Qed.
End Prefix.
End Qli.
Module Qr5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLA QJN Qx6 QeX Qcd Qa6 Qbd Qag QvW Qu4 QEK QaW QFD Qfv Qe2 QdO Qas Qcx Qaz QEC Qc7 Qab Qic Qb9 Qah Qan Qai QN QT Qaf QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yo3 input ctxt s0 k out p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out p s ->installed_key_address s.
Proof.
intros D start Out Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good Bad Out)as(q&st&Mark&Visit&Tail).
pose proof(Yc7 Yeg _ _ _ _ C Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(bs&B&Sk).
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(YN _ _ C _ _ Visit)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keys&_).
exists bs;split.
- rewrite(proj2(Yaf _ _(proj1 QvW.block_pointer_after_init)_ _ _ _ Cs(proj2 QvW.block_pointer_after_init)Full));exact B.
- rewrite(proj2(Yaf _ _ Keys _ _ _ _ Cs Stable Full));exact Sk.
Qed.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Ytw:= (Yh guestFn_get_code).
Theorem YeER input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out Ytw s ->active_catalog s ->evaluate(Ytw,s)=(Some(panSem.Return rv),t) ->active_catalog t/\ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo3 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(YeC9 s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)as(top&more&Grow&Growth&Final&New&Group' &Index' &_).
split.
2:{ intros a Low Early;exact(YdZj s t bs pl rows count bo arr tx log builder rv a Ms Group Sk ltac:(lia)ltac:(lia)Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcP parts records zones b n ->YcP more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YU5 in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YeES input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out Ytw s ->active_catalog s ->evaluate(Ytw,s)=(Some(panSem.Return rv),t) ->active_catalog t.
Proof.
intros D start Out Site Catalog Run.
exact(proj1(YeER input ctxt s0 k out s t rv D Out Site Catalog Run)).
Qed.
Theorem YeET input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeEN bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeER input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
Theorem YeEU input ctxt s0 k out s t addr lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Run Time.
exact(proj1(YeET input ctxt s0 k out s t addr lower rv(fun _=>True)D Out Site C Bound Front Lo Near Addr U P(fun _ _ _ H=>H)I(fun _ _ _ _ _ _ _ H=>H)Run Time)).
Qed.
End ExternalCode.
End Qr5.
Module Qavd.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import QjP Qc4 QhF Qae Qai QG QQ QT QJ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEV {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->YJT s bs pl rows n bo arr ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run a Low Early.
destruct(Ys3 start s t lower M B At U P Time Run)as(base&H&_&_&_&_&Keep).
destruct I as(hp&log&buf&items&r&H' &_&_&_&_&_&_&_&_&Ranges&_).
assert(Top:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Ranges bs 80(or_introl(conj eq_refl eq_refl)))))).
unfold Yn in H,H';rewrite H in H';injection H' as<-.
exact(Keep a Low ltac:(lia)).
Qed.
End Qavd.
Module Qave.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import QaiF Qjp QvK Qa5 Qc1 QhW Qh9 Qae Qad Qc7 Qag ProtectedGlobal QU Qai Qah Qaw Qab QY QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeEW input ctxt s0 k sys s t hp target lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->reached body sys after_block_read s ->Ya sys(strlit "target")target ->Yn s hp ->w2n target+8<=w2n hp ->w2n hp<=w2n Yy ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t target=memory s target.
Proof.
intros D start Sys At Target Hp Fit Top U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Y6U start sys target M(Yaa _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YN _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals s)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)body sys after_block_read s Cs ltac:(vm_compute;reflexivity)At)), (proj2(Yaf _ _(proj1 nibble_key_checked)YEb post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib. }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
apply(YkW s t target rv(YN _ _(proj1 M)_ _ Root));[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib target lower rv D Root Hp Top Fit N Nlo Sp U P Run Time).
Qed.
End Qave.
Module Qt5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QaRm Qab Qev Qba Qaz Qag QN QT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YccD.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Example system_builder_key_checked:keeps_key Ybm Yht body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YNy {F}(s t:state 64 F)p:code s=Yi ->reached body s p t ->FLOOKUP(globals t)Ybm=FLOOKUP(globals s)Ybm.
Proof.
intros C At.
exact(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _ C system_builder_key_checked At)).
Qed.
Record system_builder_geometry {F}(s:state 64 F)(bs tx arr buf:word 64)(floor:N):Prop:={
system_builder_key:FLOOKUP(globals s)Ybm=Some(ValWord buf);system_builder_storage_key:Yaj bs tx;system_builder_storage_key_bound:w2n(YE bs)+64<=w2n arr+128;system_builder_buffer_order:w2n arr+128<=w2n buf;system_builder_buffer_alignment:aligned 3 buf;system_builder_buffer_bound:w2n buf+64<=w2n tx;system_builder_floor:w2n arr+128<=floor }.
End Qt5.
Module Qavf.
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
Import Qnx Qr5 QFD Qcb Qe2 Qcx Qas QaiF QJh QkI Qc4 QAo Qfv Qavd Qave QaY Qan Qb9 QG QN QT QJ QQ Qac QY Qai QU Qab Qah Qaw Qu4 Qba Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Theorem YeEX input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Yml ready/\ evaluate(Yml,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yaj bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog ready bs pl rows n bo arr tx log buf cell directory floor/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEG start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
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
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YSp true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(YeEV start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed: (Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeET bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(reached_trans _ _ _ _ _ _ Site Visit) (YHA bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeEW input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yaj bs tx)by(unfold Yaj;lia).
destruct(YHA bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables&Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qavf.
Module Q9v.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavf Qr5 Qcb QxE Qcx Qas QaD QFb Qb5 Qba Qb9 QSn QMq QQx QRc Qbw QkI Qd7 QaX Qbb QUd QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan QvB QaL QZ Qahj Qd5 QbN Qaij Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Example system_constructor_catalog_globals:forallb(fun k=>tail_key_check k 6 YIB Yml) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeEY input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yaj bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgU wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YeEX input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6U YIB Yml Yh5 ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6Y start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YcyA input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbH _ _ _ _ From).
pose proof(QUd.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YKc _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(YeDo ready hp bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(YeDw ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YcyF ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXx _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(Ycu4 sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(YnB _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZl start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
Theorem YeEZ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,reached body sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yaj bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgU wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YeEY input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(w_wrapper&w_last&w_msg&w_tx&w_log&w_buf&w_directory&w_floor&w_fence&w_first&_&Result).
exists w_wrapper,w_last,w_msg,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Q9v.
Module Qavg.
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
Import Qavc Qdw Qb3 Q9v Qcb QaD Qcx Qas Qqs QLa Qof QDF Qba QBu QbU QbB QaH Qgi QcZ Qfv Qbg Qan Qb9 Qai QaB Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QvB QaL Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YeEa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ YgU process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ (YaV mid bs tx msg fence first owns ->YgU mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ YgU returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEY input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd2J input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6h input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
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
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeEE wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YCs call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)R)as(process&mid&frame&top&Process&Body&Name&Prefix&Reservation&Pc&Finish).
pose proof(Y92 wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
pose proof(YEs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YRW wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y4C wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yan process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yl process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yl in*;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp&os&fs&ws&_&_&_&BsFit&TxFit&Fence&_).
now rewrite Keep by lia. }
assert(Empty:YhR process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned, (set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exact JournalName|].
assert(ExitFrame:Yj fin=Yj last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|].
assert(TargetData:exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\ memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess(conj Builder(conj TargetData(ex_intro _ top(conj Reservation Finish)))))))))))))))))).
Qed.
Theorem YeEb input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ YgU process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ (YaV mid bs tx msg fence first owns ->YgU mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ YgU returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YeEa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(w_process&w_mid&w_frame&w_msg&w_te&w_wrapper&w_returned&w_before&w_last&w_packet&w_tx&w_log&w_buf&w_directory&w_floor&w_fence&w_first&_&Result).
exists w_process,w_mid,w_frame,w_msg,w_te,w_wrapper,w_returned,w_before,w_last,w_packet,w_tx,w_log,w_buf,w_directory,w_floor,w_fence,w_first;exact Result.
Qed.
End Qavg.
Module Qavh.
Import Qas.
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
Import QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI QbY Qab Qbi Qat QfS Qa9.
Import alignment.
Import QbE QaD.
Import QaJ Qhl ProtectedGlobal.
Theorem YeEc {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row tab:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->exists hp r,Yn s hp/\w2n hp<=w2n Yy/\Yo r=tab/\Ybl s hp r/\ Yau owns r/\forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Proof.
intros owns(hp&old&fresh&warm&H&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)Member Slot.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&r&post&ListEq&Bind);pose proof Bind as((_&Field) &Size&Str).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(R:List.In r(pre++r::post))by(apply in_or_app;right;left;reflexivity).
destruct(proj1 Group r R)as(Ready&Sep).
exists hp,r;repeat first[assumption|split|congruence].
Qed.
End Qavh.
Module Qavi.
Import Qau.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import QasG QasU Qasc Qef QgV QhA Qby.
Definition YeEd {F}(s:state 64 F)bs bo out address:=forall hp r,Yn s hp ->Ypu s hp bo out bs r ->Yo r=address ->forall b n,YFN bs r b n ->YU b n out 96.
End Qavi.
Module Qavj.
Import Qby Qad Qaa Qae QPY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qak QbB QfX QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz QdR Qkd Qaf Qgk Qez QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QyH QaX QZ Qcx QMq Qa4 Qac.
Definition opening_group_key(k:mlstring):=tail_key_check k 4[seq_second;seq_second;declaration_tail;declaration_tail]Ycq&&call_global_check k(preserves_key k 10)Yf3.
Definition YeEe:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts"].
Example opening_catalog_names_kept:forallb opening_group_key YeEe=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_group_keys:forallb opening_group_key(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbv QacM Qm6 QacN QaD Qaw Qrr Qlr QzZ Qji Qfv.
Lemma YeEf input ctxt s0 k lower s t frame msg hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ lower<=clock last/\Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp/\(forall key,List.In key YeEe ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/i=160 ->exists tab,Yl s msg i=Word tab/\w2n tab+88<=scratchStart) ->YdH after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhh _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycq s)Run)as(b&z&Path&At&_&E).
destruct(YsJ _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Ykq _ _ _ _ _ Path _ _ E)as(post2&Same2&Frame2);rewrite Run in Same2;injection Same2 as<-.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yal _ _ _ _ _ _ _ _ _ Cb Ybqp L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y2h _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbSM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YDr _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y3K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet&Layout).
destruct(Yd2I s b msg Path Msg)as(Bm&Mem).
destruct(YRZ input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg Bm Sized)as(Link&Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YY6 e mid _ Body)as Spent.
pose proof(Y8d start e(lower+1)M(Yaa _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YIz e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h&fp&sp& (_&_&S) &_&_&Lo&Bound&ScratchHi&_).
pose proof(proj1(YbqZ e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycq s root_open b)in Steps.
assert(Keys:forall key,List.In key YeEe ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbU key _(YbM key 10)Yf3 Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YKc _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite<-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd7E input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs).
Qed.
Lemma YeEg input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->Ya6 s bs pl rows n bo arr tx log builder ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\Ya6 after bs pl rows n bo arr tx log builder/\exists hp,table_heap_frame s after hp hp/\(forall key,List.In key YeEe ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,Ydg s bs pl rows n bo arr tx log builder msg fence first ->YdH after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp&old&fresh&H&Al&Hi&_).
destruct(YeEf input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)as(after&last&At&Ev&Cut&Exit&Cur&Names&Layout&Packet&Link&Keep&Fr&Keys&Handles).
assert(Env:YhR after msg te).
{ destruct Fields as(Sized&OrderEnv&Cell&Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yl;rewrite Keep;[exact Cell|rewrite Yq by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y92 s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yd7F s bs tx msg fence first _ Warm)]].
Qed.
End Qavj.
Module Qavk.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavj Q6W QavZ Qdw Qacp Qcx Qas QvB QaL Qaa QaD Qby Qm6 Qgk Qez Qof QfF QaH QDF Qb5 Qai Qab QU QZ Qah QN QT QJ QQ QG Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeEh input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->YaV s bs tx msg fence first owns ->YgJ s msg bs ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\Ynz after frame/\Yl after frame 112=panSem.Word msg/\ YhR after msg te/\YdH after frame msg/\YgJ after msg bs/\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV after bs tx msg fence first owns/\ YgU after bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yan s msg 152 first ->Yan after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YC8 s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeEg input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YRW s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y4C s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
pose proof(YeE5 s after hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yan s msg 152 first ->Yan after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yl after msg i=Yl s msg i).
{ intros i Offset;unfold Yl;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm) (conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem YeEi input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->YaV s bs tx msg fence first owns ->YgJ s msg bs ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\Ynz after frame/\Yl after frame 112=panSem.Word msg/\ YhR after msg te/\YdH after frame msg/\YgJ after msg bs/\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV after bs tx msg fence first owns/\ YgU after bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yan s msg 152 first ->Yan after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YeEh input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after&last&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);intros a Bound;apply Keep;lia.
Qed.
End Qavk.
Module Qavl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QavZ QLG Qdw Qacp Qb5 Qcx Qas QvB QaL QFD QaD Qby Qm6 Qgk Qof Qig Ql4 QfF QaH QDF QFz QyW Qbr QxH Qij Qa4 Qdg Qch QaG Qaj QUd Qbb Qae QZ QN QT QJ QQ Qac QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeEj {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YD1 false s s t(ValWord child) \/exists raised dispatch ended val finish, (reached YaA s YaN dispatch/\ evaluate(YaN,dispatch)=(YdZ raised val,ended) /\Yj finish=Yj ended/\ YD1 raised s finish t(ValWord child) /\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yl dispatch child 112=Word msg/\ YgJ dispatch msg bs/\YdH dispatch child msg/\ Ya6 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV dispatch bs tx msg fence first owns/\ YgU dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yan s msg 152 first ->Yan dispatch msg 152 first) /\ YF finish child/\ FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\ (exists depth,reached YaA s preparation s/\ reached preparation s Ya4 depth/\Yx depth=Yx s/\ reached Ya4 depth YaN dispatch/\Yj dispatch=Yj depth)) /\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M(Rec&Ev&_)Link(Size&Gap&Env&Zero)Inputs Handle Cover Warm C Run.
destruct(Yd8G s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yl depth child 112=Word msg)by(unfold Yl;now rewrite Mem).
assert(E:Yl depth msg 8=Word te)by(unfold Yl;now rewrite Mem).
assert(Z:Yl depth te 152=Word(n2w 0))by(unfold Yl;now rewrite Mem).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yn depth hp)by(unfold Yn;now rewrite Globals).
pose proof(YbH _ _ _ _ Depth)as Domain.
pose proof(QUd.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(YeE5 s depth hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first ceiling owns Cover M Warm C Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals) (f_equal(fun g=>FLOOKUP g(Yag false))Globals))as Kept.
destruct(@YGv F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns ceiling depth dispatch Frame Kept)as(WarmE&Bound).
pose proof(YpP dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:YgJ dispatch msg bs).
{ change(YgJ(Yj dispatch)msg bs);rewrite Frame;change(YgJ depth msg bs).
unfold YgJ,Yl in*;now rewrite Mem. }
assert(WarmHandle:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg).
unfold YdH,Yl in*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:Yl dispatch child 112=Word msg)by(change(Yl(Yj dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:Yan s msg 152 first ->Yan dispatch msg 152 first).
{ intros Slot;change(Yan(Yj dispatch)msg 152 first);rewrite Frame.
change(Yan depth msg 152 first).
destruct Slot as[D F'];split;[now rewrite Domain|unfold Yl in*;now rewrite Mem]. }
assert(ChildFinish:YF finish child).
{ unfold YF.
rewrite(YbU _ _(@Yoh F _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ed. }
assert(DepthSlots:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite<-Globals;apply(Yd8I depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End Qavl.
Module Qavm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qdw Qcx Qas QvB QaL QFD QaD Qby Qm6 Qgk Qof Qig Ql4 QfF QaH QDF QFz Qdg QaG Qaj QZ QN QT QJ QQ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qavl.
Theorem YeEk {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:mapped s ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YD1 false s s t(ValWord child) \/exists raised dispatch ended val finish,reached YaA s YaN dispatch/\ evaluate(YaN,dispatch)=(YdZ raised val,ended) /\Yj finish=Yj ended/\ YD1 raised s finish t(ValWord child) /\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\Yl dispatch child 112=Word msg/\ YgJ dispatch msg bs/\YdH dispatch child msg/\ Ya6 dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV dispatch bs tx msg fence first owns/\ YgU dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling/\ (Yan s msg 152 first ->Yan dispatch msg 152 first) /\ YF finish child/\ FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\ (exists depth,reached YaA s preparation s/\ reached preparation s Ya4 depth/\Yx depth=Yx s/\ reached Ya4 depth YaN dispatch/\Yj dispatch=Yj depth).
Proof.
intros M Layout Link Empty Inputs Handle Cover Warm Catalog Run.
destruct(YeEj s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns M Layout Link Empty Inputs Handle Cover Warm Catalog Run)as[Skip|(raised&dispatch&ended&val&finish&Facts&Outcome)].
- now left.
- right;exists raised,dispatch,ended,val,finish;exact Facts.
Qed.
End Qavm.
Module Qavn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QLG QaD Qas QeO Qaz QHD Qc7 Qkt QaB QaU Qab QaY QN QT QJ QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop) (AtFrame:forall s t,Yj t=Yj s ->Catalog s ->Catalog t) (TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->Catalog t) (BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t) (s t:state 64 F)addr rv:mapped s ->Catalog s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->Catalog en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm(AtFrame u m Frame U)Ticket Key Again)as Zt.
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+exact(AtFrame z t(eq_trans Final Same)Zt).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me(AtFrame z en Entry Zt)Ticket Ae Record)as Ft.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t(eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.
Theorem YeEl ceiling(s t:state 64 F)addr rv:mapped s ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer(YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling) (YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling) (YeEC bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling) (YeED bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)s t addr rv).
Qed.
End OwnedAccountLookup.
End Qavn.
Module Qavo.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qxc Qw5 QvB QoW QeH QeB QdO Qb5 Qcx Qas Qat Qau Qa9 Qae Qc1 QhW Qh9 Qc7 QGw Qan Qah Qai QN QT Qaf QJ QQ QG Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeEm input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->YgU en bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YgU last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,YeW en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(YeDN input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkW en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,YeW en hp directory parts records zones b len ->forall a,YD b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Yon en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
apply(YeDn en last hp top directory parts parts records zones ceiling item Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End Qavo.
Module Qavp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLG Qavn Qavo QaD Qacp QZi QdO Qas Qaz QyJ Qb9 Qah Qan Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeEn input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(YeEl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(YpP en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd7H input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeEm input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qavp.
Module Qavq.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavp QLG QxE Qu2 Qfv Qaw QaD QDS Qby Qacp Qas Qaz Qb9 Qah Qan QbC Qab Qic Qai QaB QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeEo input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YGv HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(YeEn input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit KeyFit D Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YpP b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YJ2 b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeDw b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
End Qavq.
Module Qavr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QvB QF9 Qcx Qat Qas QkW Qaz Qio QbE Qc2 QbO Qa0 QaT QcH Qau QeO Qab QZ QU QN QT QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YeEp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in let addr:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,owns b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YCs s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(Ycz8 en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(YeE9 en fin bs pl rows n bo arr tx log buf cell directory floor false row(Yo item)addr(n2w 1)rv(fun _ _=>False)ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya6(Yj t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YCs fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End Qavr.
Module Qavs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qauj Qr5 Qavr QuW Qaur Qgq QoW QvB QeB QdO Qio Qcx Qas Qaz QbV Qa9 Qat Qau Qbe Qae Qu4 Qb9 Qah QN QT QJ QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YeEq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:let builder:=BuilderKeyBuffer buf in let key:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n key)52 ->Ya6 t bs pl rows n bo arr tx log builder/\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,YeW s hp directory parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YDN s hp directory parts records zones key 52(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y9m s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(YeAD s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeAN s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YeC1 s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
refine(YeDn s t hp hp directory parts parts records zones ceiling item Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Ydw s hp item b len Ready Seg)as(L&H).
apply Around;right;lia.
Qed.
Theorem YeEr input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell directory floor ceiling:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)s ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo3 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeBm s t(YE bs)rv Ms Sk Fit Run)as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(YeEq s t bs pl rows n bo arr tx log buf cell directory floor ceiling Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(YeEq s u bs pl rows n bo arr tx log buf cell directory floor ceiling Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(YeEp u mid bs pl rows n bo arr tx log buf cell directory floor ceiling Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YI _ _ _ _ Mark Mu)as Mm.
exact(YeEq mid t bs pl rows n bo arr tx log buf cell directory floor ceiling Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Qavs.
Module Qavt.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavq QLG Qavs QvB Q2i QaD Qba Q77 Qig Qacp Qas Qaz Qb9 Qah Qan Qfv Qic Qab Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Ytw:=(Yh guestFn_get_code).
Theorem YeEs input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys YaN dispatch ->reached YaN dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\ (forall a,YlO dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YGv HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YeEo input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(YpP code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YeEr input ctxt s0 k out code_entry post v bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd8E input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YCs post t bs pl rows count bo arr tx log buf cell directory floor ceiling(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qavt.
Module Qavu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qcx Qas QDF Q7f Qig Ql4 QOm QoG QkI Qap QaL Qbr Qb9 Qan Qaz QZ Qab Qai QaU Qah QU QN QT QJ QQ QG Qac QY QaD Q2i Qavt Qacp QvB Qaa QpM Qm6 Qln QFM Qcu Qag Qdw Qba Qbb QcH Qau QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Definition Yyd:=local_tail YIF.
Theorem YeEt input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YaN s ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->YgY s(child+n2w 168)%w ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaN,s)=(YdZ raised rv,t) ->lower<=clock t ->exists post last YK7,reached YaN s Yyd post/\ evaluate(Yyd,post)=(YdZ raised rv,last) /\Yj t=Yj last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YK7/\ Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan post msg 152 first/\YdH post child msg/\ YaV post bs tx msg fence first owns.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycr s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YGA raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YGV s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yyd,call)=(YdZ raised rv,end_))in R.
destruct(YGW raised YaN s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yip(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaV ent bs tx msg fence first owns).
{ change(YaV(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcI ptr 20 a ->exists b len,owns b len/\YD b len a).
{ intros a A;destruct(Yzg bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YgU ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YCs s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeEs input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaV post bs tx msg fence first owns).
{ change(YaV(Yj post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YpP post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YCs ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Observed:forall a,YlO s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbH _ _ _ _ Next).
+unfold Yl in*;rewrite Observed;[exact Value|left;unfold YD].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- split;[|exact FinalTables].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yuu child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YD.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qavu.
Module Qavv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QacQ Q0d QxE Qcx QvB Qas Qap Qaa Qae QQ QJ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEu {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->evaluate(Yd73 fee,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YeDw s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qavv.
Module Qavw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacR Q3n Qdw QaD Qbm Qat Qa0 QbE Qbi Qa9 Qau Qae QaL Q0d Qab QU QZ QJ QQ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEv {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->YaV s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->exists hp old fresh warm,Yn s hp/\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\ List.Forall2(YaU s tx)tx_rows fresh/\ List.Forall2(YaU s msg)message_access_rows warm/\ Yeq s hp owns((old++fresh)++warm) /\ List.NoDup(map Yo((old++fresh)++warm)) /\ forall peer b len a,List.In peer((old++fresh)++warm) ->Yo peer<>tab ->YV peer b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M K Ev Frame Slot G Run.
destruct(Yd74 s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
destruct G as(hp&old&fresh&warm&Ptr&A&Limit&Bs&Tx&Msg&Top&End&Bg&Tg&Block&Tr&Warm&Group&Unique&Bounds).
destruct(Ybv _ _ _ _ _ Warm(or_introl eq_refl))as(pre&item&post&Found&Row).
pose proof Row as((_&Field) &Width&Stride).
change(Yl s msg 152=Word(Yo item))in Field;rewrite Slot in Field;injection Field as Addr.
assert(InItem:List.In item((old++fresh)++warm)).
{ apply in_or_app;right;rewrite Found;apply in_or_app;right;left;reflexivity. }
pose proof(proj1(proj1 Group item InItem))as Ready.
assert(R:YaB setter hp item).
{ change(YaB(Yj setter)hp item);rewrite Input;exact Ready. }
assert(Ms:mapped setter).
{ change(mapped(Yj setter));rewrite Input;exact M. }
assert(P:Yn setter hp).
{ change(Yn(Yj setter)hp);rewrite Input;exact Ptr. }
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact Block|split;[exact Tr|split;[exact Warm|split;[exact Group|split;[exact Unique|]]]]]].
intros peer b len a InPeer Diff Segment Cell.
pose proof(proj1(proj1 Group peer InPeer))as ReadyPeer.
pose proof ReadyPeer as(Floor&W&Str&Contents).
destruct(Yh1 _ _ _ _ _ _ Contents Floor Str b len Segment)as(Low&Length&High).
assert(Away:forall c bytes,YV item c bytes ->YU b len c bytes).
{ intros c bytes Chosen.
exact(proj2 Group item peer InItem InPeer ltac:(congruence)b len c bytes Segment Chosen). }
change(memory(Yj t)a=memory(Yj s)a);rewrite Output,<-Input.
exact(Yd7N setter last hp item key(n2w 1)rv b len R Ms P Limit ltac:(now rewrite<-Addr)Key V Low Length High Away SetRun a Cell).
Qed.
End Qavw.
Module Qavx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q3n QacS Qavw Qacp Qdw QaD Qcx Qas Qe2 QdO Qld QeB Qkv QoW QvB QTm QcC Qbm QbO Qa0 Qc2 QbE Qat Qa9 QcH Qau Qae QaL Q0d QjR Qwe QaS Qag Qb5 Qab QU QZ QN QJ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YeEw f:=bool_decide(f=strlit "warm_address") ||setter_family f.
Example warm_catalog_globals_checked:forallb(fun k=>forallb(Qag.entry_ok k YeEw)(functions guestAst) &&keeps_key k YeEw delegated_warm) [strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeEx {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory ceiling: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor ceiling ->ceiling<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd75 s t child tab key bs tx msg fence first owns M K Ev Frame Slot G BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd74 s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yj setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yn(Yj setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YIQ(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yn t top)by(change(Yn(Yj t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yao _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->forall a,YD b len a ->memory t a=memory s a)by(intros b len Low Length Below;exact(Yd7O s t child tab key bs tx msg fence first owns hp b len M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeEv s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:Ya6 s bs pl rows n bo arr tx log builder)by(exact(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:Yeq s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(Yrs s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yo r<>tab).
{ destruct(Ybv _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yl s msg 152=Word(Yo selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yo pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yo(old++fresh)++map Yo pre) (map Yo post)(Yo selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(YeAI s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO)) (fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeW s hp directory segments records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Yon s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1 Reads b len D);lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaB t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Ygu s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yh1 _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj2 Reads item Index Ready b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(YqC s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros high post fresh' H' B' T' G';unfold Yn in H';unfold Yn in Top.
rewrite Top in H';injection H' as<-.
destruct(Yrs t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(YeDn s t hp top directory segments segments records zones ceiling item Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End Qavx.
Module Qavy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacT Qavv Qavx QvB QxE QaD Qdw Qacp Qas Qap QaL Q0d QyU Qae QcH Qau QT QJ QQ QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeEy {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaV copied bs tx msg fence first owns ->YgU copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ YgU warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(YpP copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(Yd7P copied last child first key bs tx msg fence first owns(fun s=>YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) (fun s=>YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
exact(proj2(YeDw copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge Before.
pose proof(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(YeEu s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write Before.
exact(proj2(YeEx s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End Qavy.
Module Qavz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qavu Qcx Qas QxE QvB QaL Qaa Qm6 Qap Qbr Qb5 QMR Q9p Q0d Qaca QacU QacK Qb3 Ql4 QyU Qbe Qab QJ QQ QT Qavy Qdw QaD QZ Qae QUd Qbb QU Qac.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeEz {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Yyd s Yf1 gate/\Yj t=Yj ended/\ Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\ YaV gate bs tx msg fence first owns/\ evaluate(Yf1,gate)=(YdZ raised rv,ended) /\ ((raised=false/\Yd7S gate ended gate false rv/\ Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) \/exists end_arm key stop copied last,reached Yf1 gate YlD copied/\ evaluate(YlD,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yj end_arm=Yj last/\Ya copied(strlit "daddr")key/\aligned 3 key/\ w2n key+24<=w2n stop/\ YaV copied bs tx msg fence first(Yai owns key stop) /\ Ya6 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan copied msg 152 first/\YdH copied child msg/\Yd7S gate ended end_arm raised rv/\ (raised=false ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\ Yj last=Yj fin/\Ya warmed(strlit "daddr")key/\ YaV warmed bs tx msg fence first(Yai owns key stop) /\ YgU warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Theorem YeF0 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->YdH s child msg ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YaV s bs tx msg fence first owns ->evaluate(Yyd,s)=(YdZ raised rv,t) ->YeEz s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold YeEz.
change(evaluate(Yd2t,s)=(YdZ raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd2t s Yf1 gate/\ Ya gate(strlit "msg")msg/\Yj gate=Yj s/\ evaluate(Yf1,gate)=(YdZ raised rv,ended) /\Yj t=Yj ended).
{ destruct raised;[eapply Yd6w|eapply YMx]; [exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya6(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YCs s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:YdH gate child msg).
{ change(YdH(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaV gate bs tx msg fence first owns)by(change(YaV(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]].
destruct(YJM gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbH _ _ _ _ At)as Domain.
pose proof(QUd.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeDw gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yl;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YNJ gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(YeEy copied last child hp bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(Ytv hp stop owns Al Room).
Qed.
End Qavz.
Module Qaw0.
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
Import Qavt QLG QacP Qaca QF0 Q0d QaD Qb3 Qas Qaz Qig Qba Qb9 Qah QaU QJ Qac QN QT QU QQ QG QY Qab Qai Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Theorem YeF1 input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yai base key stop in YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\ evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\clock fin=clock last/\ YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(Ytv key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YGv bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(YeEs input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
exact(YGv bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End Qaw0.
Module Qaw1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QavY QvB Qb5 QacX QacZ Qacr QacP Qig Qch Qap Qaa Q2D ProtectedGlobal Qa4 QZ Qdw QaD Qas Qae Qab Qai QaQ Qac QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example delegated_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 0)YpI)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 6)Ygq)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:Yer child.
Hypothesis Fr:YH child.
Hypothesis Link:Yl en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaN en p s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(p,s)=(res,t) -> (forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) -> (forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbU k _(YbM k depth)p(Check k In)s t _(YN _ _(proj1 M)_ _ At)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(YeE3 s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem YeF2(s t:state 64 F):reached YaN en YpI s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YpI,s)=(None,t) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd7a en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem YeF3(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->reached YaN en Ygq s ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd7d start en s t lower child bs tx msg fence first owns rv Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YVG start en s t lower child msg rv a Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End Qaw1.
Module Qaw2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavz Qaw0 Qaw1 Qavu QvB Q6W Q2D Qch Qap Qbr Qig QaD Qdw Qb3 Qas Qba Qaz Qb9 Qah Qaw QZ Qan Qai QaU Qab Qac QN QT QJ QQ QG QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YeF4 input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yyd post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yl dispatch child 112=Word msg ->evaluate(YaN,dispatch)=(Some(panSem.Return rv),ended) ->Yj ended=Yj resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->YeEz post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaV ended bs tx msg fence first base/\ YgU ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaN dispatch Ygq s ->YaV s bs tx msg fence first base ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ygq,s)=(Some(panSem.Return rv),last) ->YaV ended bs tx msg fence first base/\ YgU ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intros s At Tables Catalog Final.
destruct(YeF3 dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split.
- change(YaV(Yj ended)bs tx msg fence first base);now rewrite Frame.
- exact(YCs last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before). }
destruct Cases as[(_& (At&Eval) &Group&Catalog)| (end_arm&key&stop&copied&result&Copied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- exact(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YeF1 input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_&Tables&Code).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yai base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YeF2 dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
apply(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval].
+change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame.
exact(YC8 tail bs tx msg fence first owns base Cover AfterTables).
+exact(YCs tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qaw2.
Module Qaw3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QFz QavZ Qdw Qb5 QvB QaD Qas QaG Qby Qae QfF QaH QUd Qab Qbb QT QJ QQ.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeF5 {F}(after finish final:state 64 F)child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YD1 false after finish final(ValWord child) ->YF finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->YaV finish bs tx msg fence first owns ->YgU finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ YgU launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish.
Proof.
intros Cover(launch&At&Data&Run)Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(YbH _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(QUd.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Top:Yn launch hp)by(unfold Yn;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(YeE6 finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Tables Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names) (f_equal(fun g=>FLOOKUP g(Yag false))Names))as(Warm&Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YF;now rewrite Names|]]].
exact(conj Warm(conj Before Mem)).
Qed.
End Qaw3.
Module Qaw4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qavz QacV Q6W QyU QvB QxE QaD Qas Qdw Qae Qac QQ QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeF6 {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YeEz s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M(gate&ended&Here&Exit&Name&First&Warm&Guard&Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(YaV(Yj t)bs tx msg fence first owns).
rewrite Exit;exact(Yd7X gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad&_)|(end_arm&key&stop&copied&last&At&Tail&End&Addr&Align&Room&Group&Block&Catalog&_&_&Back&_)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(YlD,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7W copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof Group as(h&old&fresh&ws&Ptr&Al&High&_).
assert(Top:Yn last h)by(unfold Yn;rewrite Globals;exact Ptr).
pose proof(proj2(YeDw copied last h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(YCs last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End Qaw4.
Module Qaw5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap Qaa QZ Qez QaG Qadk Qak Qam QaO QaK QaQ QaB QaA QJ Qgj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Ynz s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Ynz t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbT _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yl in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qadm Qa4 QdX.
Lemma heap_away_child child a:YH child ->w2n a<scratchStart ->forall i,i<=200 ->a<>(child+n2w i)%w.
Proof. intros(L&Bound&_)Low i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n child+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma YeF7 {F}(s t:state 64 F)child a:mapped s ->YH child ->YF s child ->w2n a<scratchStart ->evaluate(YdCr,s)=(None,t) ->locals t=locals s/\YF t child/\memory t a=memory s a.
Proof.
intros M Fr Ev Low Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&_&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)D L)as ->;split;[reflexivity|].
set(en:=set_locals ls(dec_clock s))in*.
destruct(YEV en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YEV en child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
assert(Check:call_global_check(strlit "ev")(preserves_key(strlit "ev")0)(Yh guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[change(YF mid child);unfold YF;rewrite(YbU _ _(YbM _ 0)_ Check en mid _(proj1 M)Body);exact Ev|].
apply(Yayd en mid child left spill v Ev L0 S Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YeF8 {F}(s t:state 64 F)child err a:mapped s ->YH child ->YF s child ->Ya s(strlit "perr")err ->w2n a<scratchStart ->evaluate(YdCs,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Err Low Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&v&mid&A&L&Body&_& ->).
assert(D:FLOOKUP Yi(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Err;rewrite Err in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YEV en child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L0).
destruct(YEV en child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
apply(Yaye en mid child spent left err v Ev eq_refl S L0 Body);intros i I;apply(heap_away_child child a Fr Low);destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
Lemma YeF9 {F}(s t:state 64 F)child msg bank err rv a:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->w2n a<scratchStart ->a<>(msg+n2w 48)%w ->evaluate(Yzq,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Away Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(Store(YfP(strlit "ev")200)(Const(n2w 0)))(Seq YdCr(Seq YdCs YdCv))),s)= (Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Run)as(u&First&Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Next)as(y&Second&Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl Rest)as(z&Refill&End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(YaG a b st t rv eq_refl End)as(last&Halt&Restore)end.
destruct(Ybr _ _ _ _ First)as(Lu&Gu),(Ybr _ _ _ _ Second)as(Ly&Gy).
assert(Eu:YF u child)by(unfold YF;rewrite Gu;exact Ev).
assert(Ey:YF y child)by(unfold YF;rewrite Gy;exact Eu).
destruct(YbT _ _ _ _ _ _(Ybj s _ msg(n2w 48)Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank))First)as(_&_&Wu).
destruct(YbT _ _ _ _ _ _(YdQ u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0)))Second)as(_&_&Wy).
pose proof(YI _ _ _ _ First M)as Mu;pose proof(YI _ _ _ _ Second Mu)as My.
destruct(YeF7 y z child a My Fr Ey Low Refill)as(Lz&Ez&Wz).
assert(Er:Ya z(strlit "perr")err)by(unfold Ya;rewrite Lz,Ly,Lu;exact Err).
pose proof(YeF8 z last child err a(YI _ _ _ _ Refill My)Fr Ez Er Low Halt)as H.
rewrite(Ybl7 YdCv last a(proj1(YI _ _ _ _ Halt(YI _ _ _ _ Refill My))) (fun _=>false)(fun _ _=>false)(fun _=>false)ltac:(intros f vs b ls rt Bad;discriminate Bad)ltac:(intros p Bad;discriminate Bad)ltac:(intros x e Bad;discriminate Bad)YdCv eq_refl _ _ _(reached_root _ _)Restore Logic.I).
rewrite H,Wz,Wy,Wu;[reflexivity|exact Away|apply(heap_away_child child a Fr Low);lia].
Qed.
End Qaw5.
Module Qaw6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qap QZ Qez QaG Qadk QaK QaQ QaB QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store_frames_marks {F}(s t:state 64 F)child addr value dst w:YH child ->Ynz s child ->eval s addr=Some(ValWord dst) ->eval s value=Some(ValWord w) ->(forall a,(a=(child+n2w 208)%w \/a=(child+n2w 224)%w) ->a<>dst) ->evaluate(Store addr value,s)=(None,t) ->Ynz t child.
Proof.
intros Fr(sp&fp&X&Y&Bound&Al&Safe)A V Sep Run.
destruct(YbT _ _ _ _ _ _ A V Run)as(_&_&Keep).
exists sp,fp;unfold Yl in*;rewrite !Keep by(apply Sep;auto);auto.
Qed.
Import Parameters.
Import Qadm QacW Qdw Qae Qac Qa4 Qaw5 Qab Qdg Qadk Qadl Qadn QH4 Qai.
Example cleanup_table_keys:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeFA {F}(s t:state 64 F)child bs tx msg fence first owns bank err rv:mapped s ->YH child ->YF s child ->Ya s(strlit "msg")msg ->Ya s(strlit "prep_reservoir")bank ->Ya s(strlit "perr")err ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Yzq,s)=(Some(panSem.Return rv),t) ->YaV t bs tx msg fence first owns.
Proof.
intros M Fr Ev Msg Bank Err Reg G Run;pose proof G as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Keys:forall k,List.In k(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof cleanup_table_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks k In).
exact(YbU k _(YbM k 4)Yzq Checks s t _(proj1 M)Run). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yd7Y s t bs tx msg fence first owns hp hp[48]_ Reg G H _ Al(conj(N.le_refl _)Hi) (Keys _ ltac:(now left)) (Keys _ ltac:(right;now left))Dom Byte _).
- intros i[<-|[]];lia.
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- intros a Bound Away;exact(YeF9 s t child msg bank err rv a M Fr Ev Msg Bank Err ltac:(change(w2n hp<=scratchStart)in Hi;lia) (Away 48(or_introl eq_refl))Run).
Qed.
Theorem YeFB {F}(start h t:state 64 F)lower child bs tx msg fence first owns rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->owns fence(w2n first-w2n fence) ->YaV h bs tx msg fence first owns ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->YaV t bs tx msg fence first owns.
Proof.
intros M B U P At Time Fr Ev Msg Snap Reg G Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCq start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdCp h t _ Run)as(err&Err).
destruct(YdCo h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaG journal_call Yzq h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCy h u(proj1 Mh)Snap Call)as(Frame&Names).
assert(Gu:YaV u bs tx msg fence first owns)by(change(YaV(Yj u)bs tx msg fence first owns);now rewrite Frame).
apply(YeFA u t child bs tx msg fence first owns bank err rv(YI _ _ _ _ Call Mh)Fr);try assumption.
- change(YF(Yj u)child);now rewrite Frame.
- unfold Ya;rewrite Names;exact Msg.
- unfold Ya;rewrite Names;exact Bank.
- unfold Ya;rewrite Names;exact Err.
Qed.
End Qaw6.
Module Qaw7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaw5 Qadl Qadk Qadn QH4 Qdg QaG Qai Qap Qa4 ProtectedGlobal QU QaB QG QQ Qac QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YeFC {F}(start h t:state 64 F)lower child msg rv keys:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)keys=true ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->evaluate(Yle,h)=(Some(panSem.Return rv),t) -> (forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\ (forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
Proof.
intros Check M B U P At Time Fr Ev Msg Snap Run.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YdCq start h lower M B U P At Time)as(other&bank&_&_&Bank).
destruct(YdCp h t _ Run)as(err&Err).
destruct(YdCo h t _ Run)as(Site&End);rewrite(proj2 cleanup_order)in Site,End.
destruct(YaG journal_call Yzq h t _ eq_refl End)as(u&Call&Rest).
destruct(YdCy h u(proj1 Mh)Snap Call)as(Frame&Names).
pose proof(YI _ _ _ _ Call Mh)as Mu.
split.
- intros k I;rewrite forallb_forall in Check.
rewrite(YbU k _(YbM k 4)Yzq(Check k I)u t _(proj1 Mu)Rest).
now rewrite(f_equal(@globals _ _)Frame:globals u=globals h).
- assert(Evu:YF u child)by(change(YF(Yj u)child);now rewrite Frame).
assert(Msgu:Ya u(strlit "msg")msg)by(unfold Ya;now rewrite Names).
assert(Banku:Ya u(strlit "prep_reservoir")bank)by(unfold Ya;now rewrite Names).
assert(Erru:Ya u(strlit "perr")err)by(unfold Ya;now rewrite Names).
intros a Older Away;rewrite(YeF9 u t child msg bank err rv a Mu Fr Evu Msgu Banku Erru Older Away Rest).
now rewrite(f_equal(@memory _ _)Frame:memory u=memory h).
Qed.
End Qaw7.
Module Qaw8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaw6 Qaw7 QavY QvB QaD Qas Qb5 Qai QaG Qadk Qdg QH4 Qae Qap Qaa Qdw Qa4 ProtectedGlobal QU QG QQ Qac QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition YeFD:=[strlit "heap_ptr";strlit "bal_accounts";Yag false].
Example cleanup_checks_catalog:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)YeFD=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YeFE {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first rv owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->YaV h bs tx msg fence first owns ->YgU h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->YaV t bs tx msg fence first owns/\ YgU t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeFB start h t lower child bs tx msg fence first owns rv M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(YeFC start h t lower child msg rv YeFD cleanup_checks_catalog M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&MsgTop&FirstEnd&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YeE3 h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left))_).
intros a Older Away;apply Words.
+change(w2n hp<=scratchStart)in Hi;lia.
+intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qaw8.
Module Qaw9.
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
Import Q9v Qcb Qas Qqs QBu QbU QaH Qgi QcZ Qfv Qbg Qb9 Qai QaB Qab QU QN QT QJ Qaf QQ QG Qac QY Qah Qaw Qby QbX Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QbU QYM QavW Qbd QG2 Qav QHj.
Local Definition outside_incorporation:=outside_names(strlit "process_unchecked_system_transaction"::YDi).
Local Lemma YeFF {F} mark p(sys s t:state 64 F):forallb(YaD mark outside_incorporation)(functions guestAst)=true ->forallb(YaD(fun q=>negb(separated mark outside_incorporation q))(outside_names YDi))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark outside_incorporation q))(outside_names YDi)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark outside_incorporation q=true).
{ intros q u At;pose proof(YaR(fun q=>negb(separated mark outside_incorporation q)) (outside_names YDi)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside_incorporation p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZc mark outside_incorporation Closed root sys p s(YUw mark outside_incorporation Closed root sys p s C Safe A Live)Hit C p t(YUw mark outside_incorporation Closed root sys p t C Safe B Live)Hit)).
Qed.
Example incorporate_once_checks:forallb(YaD YGU outside_incorporation)(functions guestAst)=true/\ forallb(YaD(fun q=>negb(separated YGU outside_incorporation q))(outside_names YDi))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated YGU outside_incorporation q))(outside_names YDi)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeFG input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv before packet:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yec before ->Ya before(strlit "out")packet ->w2n arr+128<=w2n packet/\w2n bs+80<=w2n packet.
Proof.
intros D start Out Site U P Cut Run S CellFit Seen Held.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEZ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet0& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YeDz wrapper returned msg ptr packet0(proj1 Mw)Message Region Field Lo R)as(proc&mid&child&post&ended&stop&_&_&_&_&_&_&_&_&MsgEnd&_).
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(pre&Skip&Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct incorporate_once_checks as(One&Two&Three).
pose proof(YeFF YGU Yec sys _ before One Two Three eq_refl(YN _ _(proj1 M)_ _ At)Next Seen)as<-.
unfold Ya in Held;rewrite YaS in Held;injection Held as<-.
destruct Warm as(h&os&fs&ws&_&_&_&BsEnd&TxEnd&Fence&_).
lia.
Qed.
End Qaw9.
Module QawA.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 Qbd QHj Qaw9 QYM QaH.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YeFH(p:prog 64):=match p with|Seq(If _(Raise k _)panLang.Skip)(Seq panLang.Skip(Dec _ _ _(Dec _ _ _(DecCall _ _ f _ _))))=>bool_decide(k=strlit "EvmErr") &&bool_decide(f=strlit "frame_open") |_=>false end.
Local Abbreviation bad:=(fun p=>negb(separated YeFH Y5X p)).
Example process_entry_unique_checks:forallb(YaD YeFH Y5X)(functions guestAst)=true/\ forallb(YaD bad(outside_names YDi))(functions guestAst)=true/\ excludes_site bad(outside_names YDi)body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YeFI {F}(s x y:state 64 F):code s=Yi ->reached body s Ycq x ->reached body s Ycq y ->x=y.
Proof.
destruct process_entry_unique_checks as(Closed&Scopes&Body).
exact(YdZv YeFH Ycq s x y Closed Scopes Body eq_refl).
Qed.
End QawA.
Module QawB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qavk Qcb Qcx Qas QDF Qgk QfF QZ QaH Qba Qb9 Qai Qab QaU Qah QU QN QT QJ QQ QG Qac QY Qaw2 QaD Qdw Qb3 QvB QaL Qm6 QpM Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawA Qof Qan Qba QaU.
Definition YeFJ {F}(sys:state 64 F)lower bs pl rows n bo arr cell(protect:word 64->Prop):Prop:=forall after last frame msg te tx log buf directory floor fence first target owns, (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->Ya sys(strlit "target")target ->Yl after msg 24=Word target ->w2n YG<=w2n bs ->Yaj bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Yl after frame 112=panSem.Word msg ->YhR after msg te ->Yan after msg 152 first ->YdH after frame msg ->YgJ after msg bs ->Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YaV after bs tx msg fence first owns ->YgU after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory after a.
Theorem YeFK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(protect:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YeFJ sys lower bs pl rows n bo arr cell protect ->forall en end_ frame msg,reached body sys Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),end_) ->Ya en(strlit "msg")msg ->forall a,protect a ->w2n a+8<=w2n msg ->memory end_ a=memory en a.
Proof.
intros D start Out Site U P Cut Run S CellFit Preserve en end_ frame message Enter Call Arg a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeEb input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEh input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
assert(CutTail:lower<=clock tailfin).
{ pose proof(YaP _ _ _ _ TailAt)as ClockBound;rewrite Process,Tail in ClockBound;cbn[snd]in ClockBound;lia. }
assert(ActualTarget:Yl after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(en=process)by(exact(YeFI sys en process(proj1(path_mapped _ _ _ _ Mo Site))Enter Body));subst en.
rewrite Call in Process;injection Process as<- <-.
unfold Ya in Name;rewrite Arg in Name;injection Name as<-.
change(memory(Yj end_)a=memory process a);rewrite MidFrame.
change(memory tailfin a=memory process a).
rewrite(Preserve after tailfin frame message te tx log buf directory floor fence first target owns Cover(reached_trans _ _ _ _ _ _ Body TailAt)Tail CutTail Target ActualTarget Front Order Floor ArrBuf BufFit Child Msg Layout Link Env(FirstChild First)Handle Recipient Ga Wa Ca a Protected Low).
apply BeforeBlock;exact Low.
Qed.
End QawB.
Module QawC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qavm Qas QDF Qgk QfF Qig Ql4 QFz QZ QaH Qba Qai Qab QaU Qah QU QN QT QJ QQ QG Qac QY Qaw2 QaG Qaw QaD Qdw QvB QaL Qm6 QBU Qln QpM Qaa Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawA Qba QaU QawB Qap Qaw7 QaG.
Theorem YeFL input ctxt s0 k sys lower bs pl rows n bo arr cell(protect:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,protect a ->memory t a=memory s a) -> (forall raised s t val child msg tx log buf directory floor fence first target owns, (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached body sys YaN s ->evaluate(YaN,s)=(YdZ raised val,t) ->lower<=clock t ->Ya sys(strlit "target")target ->Yl s msg 24=Word target ->YH child ->YF s child ->Yan s msg 152 first ->YgY s(child+n2w 168)%w ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->Yaj bs tx ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a) ->YeFJ sys lower bs pl rows n bo arr cell protect.
Proof.
intros D start Sys U P Prepared Dispatch s t child msg te tx log buf directory floor fence first target owns Cover At Run Time Target TargetWord Sponge Order Floor BufLo BufFit Child Msg Layout Link Empty First Handle Inputs Group Tables Catalog a Protected Low.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as From.
pose proof(path_mapped _ _ _ _ M From)as Ms.
assert(Normal:forall finish,YD1 false s finish t(ValWord child) ->YF finish child ->memory finish a=memory s a ->memory t a=memory s a).
{ intros finish(post&Site&Equal&Ready)Ev Same.
assert(Active:YF post child)by(unfold YF;rewrite(f_equal snd Equal:globals post=globals finish);exact Ev).
rewrite(Prepared post t child(reached_trans _ _ _ _ _ _ At Site)Active Ready Time a Protected), (f_equal(fun pair=>fst pair a)Equal:memory post a=memory finish a);exact Same. }
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEk s t child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns Ms Layout Link Empty Inputs Handle Cover Tables Catalog Run)as[Skip|(raised&dispatch&ended&val&finish&Enter&Eval&End&Journal&Ev&Slot&Recip&HandleD&Gr&Warm&Scans&Leaf&Active&Stable&depth&Prep&Depth&Same&DepthDispatch&Frame)].
- exact(Normal s Skip(proj1(proj2 Layout))eq_refl).
- assert(Dmem:memory dispatch=memory s).
{ change(memory(Yj dispatch)=memory s);rewrite Frame;exact(f_equal fst Same). }
pose proof(YaP _ _ _ _ Enter)as Limit;rewrite Run,Eval in Limit;cbn[snd]in Limit.
assert(Tgt:Yl dispatch msg 24=Word target)by(unfold Yl;rewrite Dmem;exact TargetWord).
assert(SlotOrder:YgY dispatch(child+n2w 168)%w).
{ apply(YvO start s depth dispatch lower child _ M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ From Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout Depth Same DepthDispatch).
destruct(Yuu child(proj1 Layout))as(High&_);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Dispatch raised dispatch ended val child msg tx log buf directory floor fence first target owns Cover(reached_trans _ _ _ _ _ _ At Enter)Eval ltac:(lia)Target Tgt(proj1 Layout)Ev(Leaf First)SlotOrder Slot Recip HandleD Order Floor BufLo BufFit Warm Scans a Protected Low)as Kept.
assert(Fin:memory finish a=memory s a).
{ change(memory(Yj finish)a=memory s a);rewrite End;change(memory ended a=memory s a);now rewrite Kept,Dmem. }
destruct raised;[|exact(Normal finish Journal Active Fin)].
destruct Journal as(h&last&Visit&HF&EvalH&Tail&Names&Snap).
pose proof(YaP _ _ _ _ Visit)as HTime;rewrite Run,EvalH in HTime;cbn[snd]in HTime.
pose proof(evaluate_clock _ _ _ _ EvalH)as StartH.
assert(Ah:YF h child)by(change(YF(Yj h)child);now rewrite HF).
assert(Mh:Ya h(strlit "msg")msg)by(unfold Ya;now rewrite Names).
destruct(YeFC start h last lower child msg(ValWord child) []eq_refl M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ From Visit)ltac:(lia) (proj1 Layout)Ah Mh(Snap Stable)EvalH)as(_&Words).
pose proof Tables as(hp&os&fs&ws&_&_&High&_&_&_&Room&Fit&_).
change(w2n hp<=scratchStart)in High.
change(memory(Yj t)a=memory s a);rewrite Tail;change(memory last a=memory s a).
rewrite(Words a ltac:(lia)ltac:(intros E;subst a;rewrite Yq in Low by(pose proof(w2n_lt hp);lia);lia)).
change(memory(Yj h)a=memory s a);rewrite HF;exact Fin.
Qed.
End QawC.
Module QawD.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QaW QG Qbd QHj Qiz.
Definition YeFM(p:prog 64):=match p with|Seq(Call _ f _)_=>bool_decide(f=strlit "execute_block") |_=>false end.
Definition YeFN:=outside_names(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt"]).
Example execute_suffix_unique_check:forallb(YaD YeFM YeFN)(functions guestAst)=true/\ Ye1(fun p=>negb(separated YeFM YeFN p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YeFO {F}(start s t:state 64 F):code start=Yi ->reached QG.entry_call start YAn s ->reached QG.entry_call start YAn t ->s=t.
Proof.
intros C A B;destruct execute_suffix_unique_check as[Closed Static].
exact(YdZd _ _ Closed QG.entry_call start YAn s t C Static eq_refl A B).
Qed.
End QawD.
Module QawE.
Import Qab Qbg Qda Qai.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QU QaS ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import Qak QY QgW Qhy QbN QaX QG.
Import SourceSemantics.
Import QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QcN Qbs Qak QhI QaB QbY QeV QaZN QaZK Qdd Qep QfU Qb9 QaM QZ.
Import extra.
Lemma block_binds_withdrawals {F}(entry sys:state 64 F)si pl bs:Ya entry(strlit "si")si ->Ycx9 entry si pl ->FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs) ->w2n si+96<=w2n pl ->w2n pl+136<=w2n bs ->reached Yjs entry(Yh guestFn_process_unchecked_system_transaction)sys ->exists s rows n,reached Yjs entry Yaq s/\reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys/\ Yj s=Yj entry/\withdrawal_inputs s pl rows n bs.
Proof.
intros Si(Obj&rows&n&Rslot&Nslot&Rlow&End)Bs Gap Size Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
match goal with Read:eval entry _=Some ?v|- _=>destruct(YgT _ _ _ Read)as(w& ->);destruct(YMg _ _ _ _ Read)as(x&X&W);unfold Ya in X;rewrite Si in X;injection X as<-;unfold Yl in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as<- end.
destruct(Ya3 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
exists s,rows,n;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|split;[exact R2|split;[reflexivity|]]].
unfold withdrawal_inputs;split;[unfold s;apply Yat;[discriminate|apply YaS]|].
split;[exact Bs|split;[lia|split;[lia|split;[exact Rlow|split;[lia|exact(conj Rslot Nslot)]]]]].
Qed.
Import QgT Qaz Qaic QawD.
Theorem YeFP input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya sys(strlit "target")target ->exists s hdr pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start Yaq s/\reached Yaq s(Yh guestFn_process_unchecked_system_transaction)sys/\ YaJ(w2n hdr)(globals s) /\YcO s hdr/\w2n bs<=w2n hdr/\withdrawal_inputs s pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\YsL s bs.
Proof.
intros D start Sys Cut Prior Saved Target.
destruct(YcxF input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&si&pl&bs&Visit&Next&Floor&T&Si&Bs&Front&Gap&PlHi&BsHi&Obj&KeyEnd&Group).
destruct(YdZY input ctxt s0 k sys lower target D Sys Target Cut Prior Saved)as(s' &si' &unused_pl&unused_bs&unused_hp&_&_&Visit' &_&Slot&Front' &Bound&_).
assert(s'=s)by(exact(YeFO start s' s(evaluate_decls_functions _ guestAst s0 D)Visit' Visit));subst s'.
unfold Ya in Slot;rewrite Si in Slot;injection Slot as<-.
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D). pose proof(YN _ _ Cs _ _ Visit)as C.
change(reached(Seq YpB YavI)s(Yh guestFn_process_unchecked_system_transaction)sys)in Next.
destruct(Ya3 _ _ _ _ Next)as[(Eq&_)|(q&t&Edge&Tail)];[discriminate Eq|].
inversion Edge;subst.
- destruct(Ya3 _ _ _ _ Tail)as[(Eq&_)|(p&en&Call&Rest)];[discriminate Eq|].
inversion Call;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yjs,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Si with Ya ?st _ _=>rename st into s end.
change(extra.OPT_MMAP(eval s)[loc "si";loc "hdr"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args.
destruct(FLOOKUP(locals s)(strlit "hdr"))as[value|]eqn:V;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of Rest with reached _ ?en _ _=>set(entry:=en)in*end.
assert(SiE:Ya entry(strlit "si")si)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(At:reached QG.entry_call start Yjs entry)by(eapply reached_child;[eapply reached_child;[exact Visit|exact Edge]|exact Call]).
destruct(block_binds_withdrawals entry sys si pl bs SiE Obj Bs Gap PlHi Rest)as(out&rows&n&R&Rsys&Eq&W).
exists out,hdr,pl,rows,n,bs;split;[lia|];split;[exact(reached_trans _ _ _ _ _ _ At R)|split;[exact Rsys|split;[|split;[|split;[exact BsHi|split;[exact W|split;[exact KeyEnd|change(YsL(Yj out)bs);rewrite Eq;exact Group]]]]]]].
+change(YaJ(w2n hdr)(globals(Yj out)));rewrite Eq;exact Floor.
+change(YcO(Yj out)hdr);rewrite Eq;exact T.
- pose proof(YaR _ _(proj1 header_excludes_system)YavI _ _ sys(YfE _ _ _ _ C Edge)eq_refl Tail)as Bad;discriminate Bad.
Qed.
End QawE.
Module QawF.
Import Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QgW Qhy QbN QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU QcN Qbs Qac QhI QaI Qar QbY QeV QaYH Qb9 Qcc Qai QCl Quj QaZP QfU QHE Qaa Qad QaXW QaL.
Import alignment.
Import QjH.
Import QgT Qaz QawE.
Theorem YeFQ input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya sys(strlit "target")target ->exists t hdr bo hp fp sp pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start Ytm t/\reached Ytm t(Yh guestFn_process_unchecked_system_transaction)sys/\ FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo/\w2n bo+88<=w2n hp/\YaH t hp fp sp/\YbD hp fp sp/\YcO t hdr/\w2n bs<=w2n hdr/\withdrawal_inputs t pl rows n bs/\Yan t bo 64(n2w 0) /\w2n(YE bs)+64<=w2n hdr/\YsL t bs.
Proof.
intros D start Sys Cut Prior Saved Target;destruct(YeFP input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s&hdr&pl&rows&n&bs&Earlier&At&R2&Floor&T&Below&W&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yld YiI start s Yaq lower);try eassumption;try reflexivity;try solve[exact(Yaa _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yas _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Yup(Seq Yq9 Ytm))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya3 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yup _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya3 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)Yq9 _ _ sys(YfE _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Yup,_)=(None,_),B:evaluate(Yq9,_)=(None,_) |- _=>destruct(Yctm _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab);pose proof(YcxQ _ _ _ pl rows n bs bo fp sp Ms P O ltac:(lia)W A B)as Wt;destruct(YcxP _ _ _ hdr bo fp sp Ms P O Low A B)as(_&_&Keep)end.
assert(Al:aligned 3 bo)by(exact(proj1(proj2(proj2(proj2(proj2(proj2 O))))))).
assert(Range:w2n bo+88<=dimword 64)by(pose proof(w2n_lt(Yac bo(n2w 88)));lia).
assert(Z:Yl t bo 64=panSem.Word(n2w 0)).
{ match goal with A:evaluate(Yup,s)=(None,?allocated),Clear:evaluate(Yq9,?allocated)=(None,t) |- _=>destruct(allocated_block_frontier s allocated bo fp sp Ms P O A)as(G&_);exact(Yctw allocated t bo(proj1(YI _ _ _ _ A Ms))G Al Range Clear)end. }
assert(Word:Yan t bo 64(n2w 0)).
{ split;[|exact Z].
pose proof(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4))as Mt;rewrite(proj2 Mt).
assert(Off:w2n(bo+n2w 64)%w=w2n bo+64)by(apply Yq;lia).
apply Y7L;[rewrite Off;pose proof(proj1 O);lia|rewrite Off;pose proof(proj1(proj2 Oa));lia|apply aligned_iff;rewrite Off;apply aligned_iff in Al;change(w2n bo mod 8=0)in Al;change((w2n bo+64)mod 8=0);lia]. }
assert(Gt:YsL t bs).
{ apply(Ycm8 s t bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ s)E3)E4)));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
eexists _,hdr,bo,_,fp,sp,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact At|exact E3]|exact E4]|];exact(conj R4(conj Bo(conj Low(conj Room(conj Pa(conj Oa(conj Tab(conj Below(conj Wt(conj Word(conj KeyEnd Gt))))))))))).
Qed.
End QawF.
Module QawG.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QbN QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbs QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qbs Qac QhI QaI QbY QeV QhY Qb8 QeP QiE QjQ Qi2 QjT QjC QfU QgC QgT Qaz QawF.
Theorem YeFR input ctxt s0 k sys lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya sys(strlit "target")target ->exists b hdr bo arr pl rows n bs,w2n target+16<=w2n pl/\reached QG.entry_call start YaM b/\reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys/\YK3 b hdr bo/\w2n bo+88<=w2n arr/\YpS b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\YsL b bs/\YVT b(w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved Target;destruct(YeFQ input ctxt s0 k sys lower target D Sys Cut Prior Saved Target)as(s&hdr&bo&hp&fp&sp&pl&rows&n&bs&Earlier&At&From&Bo&Low&Room&P&O&Tab&Below&W&Zero&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YK3 s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:YpS s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YcwB s sys bo Ms F0 From)as(u&First&Ru&Fu).
destruct(YcwD u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v&arr&Second&Rv&Gap&Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(YcwE v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb&Third&Rb&Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(YcxO _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(YcxH s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:YsL b bs).
{ apply(Ycm8 s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(YcwG s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctu start b lower M(Yaa _ _ _ D)Prior Saved Full ltac:(pose proof(Yas _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)YPr _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPr,_)=(None,_) |- _=>pose proof(Yctv _ _ hdr bo Mb A Kept H)as Layout;pose proof(YcwH _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(YcxS _ _ _ Mb A(proj1(proj2(proj2 Fb)))H)as(Builder&lo&Limit&Pt&Bt&Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with YVT ?st _=>set(post:=st)in*end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(YcxH b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:YsL post bs)by(apply(Ycm8 b post bs Gb Dom);intros;apply Kt;lia).
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaR _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfE _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[exact Earlier|];split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End QawG.
Module QawH.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import SourceSemantics Parameters.
Import QaiF Qjp QvK Qa5 Qc1 Qag ProtectedGlobal QU Qai Qah Qaw Qab QG QQ QN QT Qaf QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QawG QkP Qb8 Qan.
Theorem YeFS input ctxt s0 k b sys p s pl target lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->Ya sys(strlit "target")target ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached body sys p s ->exists nib,FLOOKUP(globals s)YaF=Some(ValWord nib) /\ w2n nib+64<=w2n target/\w2n YG<=w2n target/\w2n target+16<=w2n pl.
Proof.
intros D start Beacon Local Root T Cut U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YeFR input ctxt s0 k sys lower target D Root Cut U P T)as(b' &hdr&bo&arr&pl' &rows&n&bs&Earlier&Visit&_&_&_&_& (Pl&_) &_).
assert(b'=b)by(exact(YeT start b' b(proj1 M)Visit Beacon));subst b'.
unfold Ya in Pl;rewrite Local in Pl;injection Pl as<-.
destruct(Y6U start sys target M(Yaa _ _ _ D)Root T)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YN _ _(proj1 M)_ _ Root)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
exists nib;split;[|tauto].
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)body sys p s Cs ltac:(vm_compute;reflexivity)At)), (proj2(Yaf _ _(proj1 nibble_key_checked)YEb post _ _ Cp ltac:(vm_compute;reflexivity)Post)).
exact Nib.
Qed.
End QawH.
Module Q4i.
Import Qai.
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
Import QY QgW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qan QbY Qb8 QfU QcM Qd5 QdK Qab Qaz Qgg Qat Qcd QfS QbO.
Import alignment.
Import QhF Qp9 QdO QeH QeX Qaz Qan.
Theorem YeFT input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists b first bo arr pl rows n bs,reached QG.entry_call start YaM b/\ reached YaM b(Yh guestFn_process_unchecked_system_transaction)first/\ Yj first=Yj b/\(first=sys \/Y09 Yk2 b Yof first sys) /\ YE9 first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\ YJT first bs pl rows n bo arr/\ exists hp directory parts buf,YcW first hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\ YxE directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\ w2n arr+128<=w2n hp/\ FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\ Y66 first hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\ YcP parts(fun _=>False)(fun _ _ _ _=>False)bs 80/\ YcP parts(fun _=>False)(fun _ _ _ _=>False)buf 64/\ YcP parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52/\ forall cell,w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->YcP parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(Ycxw input ctxt s0 k sys lower D Sys Cut U P)as(b&first&hdr&bo&arr&pl&rows&n&bs&Visit&At&Frame&Which&J&W&KeyEnd&Low&Group&Builder).
pose proof(Ym5 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(Ycy5 b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_&_&_&_&Rlow&Rhi&_);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp&key&log&owner&tab&_&_&_&_&_&_&_&After&_).
pose proof(Ye4y first bs pl rows n bo arr ltac:(lia)ltac:(lia)Builder Prepared)as Indexed.
destruct(YeAQ first bs pl rows n bo arr ltac:(lia)Gap ltac:(lia)Prepared)as(front&directory&last&buf&Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
exists front,directory,(Q5B.Y9V directory last front),buf;exact Catalog.
Qed.
End Q4i.
Module QXg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcM QJ QN QT Qab Qan Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qcx Qas Qat QbV Qbi QdO Qau QfS Qae Qan Qa9 QaQ Qnb Qbm.
Lemma YeFU {F}(s:state 64 F)bs rows members spec:List.Forall2(YaU s bs)rows members ->List.In spec rows ->exists r,List.In r members/\YaU s bs spec r.
Proof.
intros P;induction P as[|q r qs rs B Rest IH];intros In;[contradiction|].
destruct In as[<-|In];[exists r;auto using in_eq|].
destruct(IH In)as(item&I&R);exists item;split;[now right|exact R].
Qed.
Theorem YeFV {F}(s:state 64 F)bs pl rows n bo arr tx log buf hp:Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn s hp ->w2n YG<=w2n bs -> (forall b k,journal_output_regions(YE bs)log bo arr b k ->YU b k bs 80) ->exists tab,YzY s hp bs tab(journal_output_regions(YE bs)log bo arr).
Proof.
intros(top&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&B&_&Bl&Tr&Unique&Gr&Bounds)Hp Floor Sep.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YeFU s bs _ _ YaL Bl(ltac:(apply in_or_app;right;now left)))as(r&In&Slot&Width&Stride).
change(Yaw r=20)in Width;change(table_stride r=24)in Stride.
destruct(proj1 Gr r(in_or_app _ _ _(or_introl In)))as(Ready&Apart).
assert(Shape:r=YnT(Yo r)(table_arrays_at r)).
{ destruct r as[t w lanes arrays];cbn in Width;change(8*lanes=24)in Stride;subst w.
assert(lanes=3)by lia;now subst. }
assert(Head:YV r(Yo r)88)by(left;auto).
pose proof(proj2(Ydw s hp r _ _ Ready Head))as Bound.
pose proof(proj1 Ready)as Low.
assert(Gap:w2n bs+80<=w2n(Yo r)).
{ pose proof(Apart(n2w 88)(w2n bs+80-88)(Yo r)88(or_introl(or_intror(or_intror(or_intror(or_intror(or_intror(conj eq_refl eq_refl)))))))Head)as S.
unfold YU in S;change(w2n(n2w 88:word 64))with 88 in S;change(w2n YG)with 2701132496 in Floor;unfold sourceBase in Low;lia. }
exists(Yo r);split;[exact B|split;[exact Slot|split;[exact Floor|split;[exact Gap|split;[exact Bound|split;[exact Sep|]]]]]].
apply(Ycm5 s hp(Yo r)(table_arrays_at r)).
- now rewrite<-Shape.
- rewrite<-Shape;intros b k p m R S;exact(Apart b k p m(or_introl(or_intror(or_intror(or_intror(or_introl R)))))S).
Qed.
End QXg.
Module QawI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QcM QJ QN QT Qab Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qe2 Qcx Qas Qgq Qkv QcC QcF Qat QbV Qp9 QdO QfS Qae.
Theorem YeFW {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf parts records zones:Yn s hp ->Ymp s hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)parts records zones ->Yrl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf parts records zones ->Y66 s hp bs parts records zones.
Proof.
intros Hp(old&fresh&B&T&G&Sep)Index.
destruct(Index hp old fresh Hp B T G)as(r&Key&_&_&Ready&_&_&Safe).
split.
- intros items Bind All.
assert(E:items=old).
{ apply(Yv9 s hp hp bs _ items old Bind B All).
intros x In;exact(proj1(proj1 G x(in_or_app _ _ _(or_introl In)))). }
subst items;intros x I;exact(Sep x(in_or_app _ _ _(or_introl I))).
- intros q K Q;rewrite Key in K;injection K as Eq.
assert(r=q)by(exact(Yba s hp hp r q(YaQ s hp r Ready) (YaQ s hp q Q)Eq));now subst.
Qed.
Theorem YeFX {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->YeAg s pl rows n bs ->(exists idx,YE9 s bo arr idx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) ->aligned 3 buf ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n(YE bs)+64<=w2n arr+128 ->YbR s bo arr pl rows n bs cell.
Proof.
intros(hp&old&fresh&H&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&Unique&G&Bounds) (top&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Payload Journal Log Buf Al Lo End Before KeyEnd.
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H in H';injection H' as<-.
destruct(Ix hp old fresh H Bl Tr G)as(r&Name&Width&Start&Ready&Apart&Scratch&Safe).
split;[exact Payload|split;[exact Journal|split]].
- exists hp,log,buf,old,r;split;[exact H|split;[exact Log|split;[exact Buf|split;[exact Al|split;[exact Lo|split;[lia|split;[exact Bl|split]]]]]]].
+split.
*intros x I;destruct(proj1 G x(in_or_app _ _ _(or_introl I)))as(Q&Sep).
split;[exact Q|intros b k p m R S;exact(Sep b k p m(or_introl R)S)].
*intros x y X Y Ne;exact(proj2 G x y(in_or_app _ _ _(or_introl X))(in_or_app _ _ _(or_introl Y))Ne).
+split;[rewrite map_app in Unique;exact(NoDup_app_remove_r _ _ Unique)|split;[intros b k R;exact(Bounds b k(or_introl R))|]].
refine(conj Name(conj Width(conj Start(conj Ready(conj _ Scratch))))).
intros b len p bytes[Prefix|[(-> & ->)|(peer&In&Segment)]]Piece.
*exact(Apart b len p bytes(or_introl Prefix)Piece).
*pose proof(proj2(Ydw s hp r p bytes Ready Piece));right;lia.
*apply(Apart b len p bytes);[right;right;exists peer;split;[apply in_or_app;now left|exact Segment]|exact Piece].
- exists hp,directory,parts,records,zones,buf,floor;split;[exact Dir|split].
+exact(YeFW s hp bs pl rows n bo arr tx log buf parts records zones H Snap Ix).
+destruct Regions as(B&_&Cell&K&S).
exact(conj Floor(conj(conj Before Bound)(conj Buf(conj KeyEnd(conj B(conj Cell(conj K S))))))).
Qed.
End QawI.
Module QfA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import Qas Qat QbO QdO Qau QfS Qa9 QaQ Qaa Qt5 QJ Qab.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition Yf6(pl bo a:word 64):Prop:=List.In a[(pl+n2w 48)%w;(pl+n2w 56)%w;(bo+n2w 56)%w;(bo+n2w 64)%w].
Lemma YvX bs pl rows n log bo arr builder tx a:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 ->Yf6 pl bo a ->exists b len,YbE bs pl rows n log bo arr builder tx b len/\YD b len a.
Proof.
intros P B[<-|[<-|[<-|[<-|[]]]]].
all:first[exists pl,64;split;[right;left;auto|unfold YD;rewrite Yq by lia;lia] |exists bo,72;split;[right;right;right;left;left;right;left;auto|unfold YD;rewrite Yq by lia;lia]].
Qed.
Lemma YeFY {F}(s t:state 64 F)bs pl rows n log bo arr builder tx:w2n pl+64<=dimword 64 ->w2n bo+72<=dimword 64 -> (forall b len a,YbE bs pl rows n log bo arr builder tx b len ->YD b len a ->memory t a=memory s a) ->forall a,Yf6 pl bo a ->memory t a=memory s a.
Proof.
intros P B Keep a Cell;destruct(YvX bs pl rows n log bo arr builder tx a P B Cell)as(b&len&R&Own).
exact(Keep b len a R Own).
Qed.
End QfA.
Module QawJ.
Import Base Classical.
Import words.
Import QfA Qaa.
Open Scope N_scope.
Lemma YeFZ(pl bs scratch bo:word 64):w2n pl+64<=w2n bs ->w2n bs<=w2n scratch ->w2n scratch+52<=w2n bo ->w2n bo+72<=dimword 64 ->forall a,Yf6 pl bo a ->w2n pl<=w2n a/\ (w2n a+8<=w2n scratch \/w2n scratch+52<=w2n a).
Proof.
intros P B S E a[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
Qed.
End QawJ.
Module QMa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJR Qe2 Qxc Qw5 QeH QeB QdO Qas Qcx Qaz QEC QeO QHD Qkt Qc7 QaU Qab Qic QaY QyJ Qb9 Qah Qan Qrq Qai QaB QN QT QJ QU QQ QG Qac QY Qc2 QbO Qau QFD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (QFD.YHA bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeFa {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,(forall b len a,YdP(YbE bs pl rows count log bo arr builder tx)tx b len ->YD b len a ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->active_catalog s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros b len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog x ->observe x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->active_catalog y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YeEJ x y bs pl rows count bo arr tx log buf cell directory floor block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
destruct(YaG(YeEI true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Ykz _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YeFb input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall b len a,YdP(YbE bs pl rows count log bo arr builder tx)tx b len ->YD b len a ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YeFa s t addr rv observe Preserve(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd6P input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions).
assert(Geo:forall b len,YeW en h0 directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en h0 directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top&Grow&Final&Snapshot&_).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YeDN input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End QMa.
Module QMb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFD QxE Qu2 Qfv Qaw QbC Qe2 Qby QdO Qas Qcx Qaz QEC Qc7 Qab Qic Qb9 Qah Qan Qai QaB QN QT QJ QU QQ QG Qac QY Qc2 QbO Qau QMa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Theorem YeFc input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall base len a,YdP(YbE bs pl rows count log bo arr builder tx)tx base len ->YD base len a ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site,Witness.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YeFb bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yaa _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YeDx start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_&_&_&_&_&_&Range).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&_).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros base len a R[Low HighWord];destruct(Range _ _ R)as(Bottom&_&Ceiling);exact(Keep a ltac:(lia)).
Qed.
End ActiveAccountLookup.
End QMb.
Module QLL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLA QJN Qx6 QeX Qu4 QFD Qfv Qe2 QdO Qas Qcx Qaz QEC Qc7 Qab Qic Qb9 Qah Qan Qai QN QT QJ QU QQ QG Qac QY QbO Qau QMb Qr5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition active_catalog {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame:= (YHA bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Ytw:= (Yh guestFn_get_code).
Theorem YeFd input ctxt s0 k out s t rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out Ytw s ->active_catalog s ->evaluate(Ytw,s)=(Some(panSem.Return rv),t) ->active_catalog t/\ (forall base len a,YbE bs pl rows count log bo arr builder tx base len ->YD base len a -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a).
Proof.
intros D start Out Site(Group&Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo3 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions).
pose proof Regions as(_&_&_&_&Code).
destruct(YeC9 s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)as(top&more&Grow&Growth&Final&New&Group' &Index' &_).
split.
2:{ intros base len a Region Own Apart;exact(YdZi s t bs pl rows count bo arr tx log builder rv a Ms Group Sk ltac:(lia)ltac:(lia)Run base len Region Own Apart). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,YcP parts records zones b n ->YcP more records zones b n).
{ intros b n((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YU5 in*;destruct Regions as(A1&A2&A3&A4&A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YeFe input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->active_catalog s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall base len a,YbE bs pl rows count log bo arr builder tx base len ->YD base len a -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros base len a _ _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeFc bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P(fun x y Keep=>Preserve x y(fun base len a R W _=>Keep base len a(or_introl R)W)) (Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
destruct(YeFd input ctxt s0 k out code_entry post v D Out(reached_trans _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done&Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End QLL.
Module QawK.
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
Import Qr5 QFD Qcb Qe2 Qcx Qas QaiF QkI Qave Qb9 QG QN QT QJ Qaf QY Qai QU Qaz Qab Qu4 Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Import QawH QfA QawJ QLL Qau Qaz Qb8 Qh9 QhW QaI.
Theorem YeFf input ctxt s0 k b out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->YbR sys bo arr pl rows n bs cell ->Ya6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->sourceBase<=w2n target ->w2n target+20<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall a,Yf6 pl bo a ->memory last a=memory en a.
Proof.
intros D start Beacon Local Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YeFS input ctxt s0 k b sys ext_body en pl target lower D Beacon Local Root T Time U P Visit)as(nib0&N0&Nlow&Sponge&PlLow).
destruct Prior as((Bs&_&PlEnd&_) & (index&previous_heap&key&j&owner&tab&_&Key&_&_&_&LogStart&LogEnd&BoEnd&_) &_&hp0&parts0&records0&zones0&keybuf&front&top&_&_&_&_&_&KeyEnd&_).
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key;injection Key as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(YeFZ pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)a Field)as(Above&Apart).
destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base&len&R&W).
refine(proj2(YeFe bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr input ctxt s0 k out en last target lower rv(fun st=>memory st a=memory en a)D Out Ext(conj Tables Cat)Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group&_)TimeZ Witness Seen.
destruct Group as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len(or_introl R))as(_&_&Top).
pose proof(reached_trans _ _ _ _ _ _ Visit AtV)as AtW.
destruct(YeFS input ctxt s0 k b sys _ v pl target lower D Beacon Local Root T Time U P AtW)as(nib&Nib&NibLow&Sp&_).
pose proof(reached_trans _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold YD in W;lia).
refine(eq_trans _ Seen).
apply(YkW v z a ret(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia)ltac:(lia)U P Witness TimeZ).
Qed.
End QawK.
Module QawL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qcx Qas QDF Q7f Qig Ql4 QoG Qap QaL Qbr Qb9 Qan Qaz QZ Qab Qai QaU Qah QU QN QT QJ QQ QG Qac QY QaD Q2i Qavt Qacp QvB Qaa QpM Qm6 Qln QFM Qcu Qag Qdw Qba Qbb QcH Qau QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import Qavu QawK QfA Qb8 Qcb.
Theorem YeFg input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yl s msg 24=Word target ->YbR sys bo arr pl rows n bs cell ->reached QG.entry_call start Yaq out ->reached Yaq out YaN s ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->YgY s(child+n2w 168)%w ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaN,s)=(YdZ raised rv,t) ->lower<=clock t ->exists post last YK7,reached YaN s Yyd post/\ evaluate(Yyd,post)=(YdZ raised rv,last) /\Yj t=Yj last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YK7/\ Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (Yan post msg 152 first/\YdH post child msg) /\ YaV post bs tx msg fence first owns/\ forall a,Yf6 pl bo a ->memory post a=memory s a.
Proof.
intros D start Beacon PlLocal TargetName TargetWord Prior Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycr s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YGA raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YGV s msg bs Inputs)Run)as(call&end_&recipient&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
rewrite TargetWord in Word;injection Word as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yyd,call)=(YdZ raised rv,end_))in R.
destruct(YGW raised YaN s call end_ _ _ _ _ _ _ _ target rv(proj1 Mc) (Yip(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaV ent bs tx msg fence first owns).
{ change(YaV(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a).
{ intros a A;destruct(Yzg bs pl rows n log bo arr(BuilderKeyBuffer buf)tx target 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(base&len&Region&W).
exists base,len;exact(conj(Cover base len(or_introl Region))W). }
assert(Before:YgU ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YCs s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
assert(CopyFit:w2n target+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeEs input ctxt s0 k out sys s ent ef target lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaV post bs tx msg fence first owns).
{ change(YaV(Yj post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YpP post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YCs ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(Handles:Yan post msg 152 first/\YdH post child msg).
{ assert(Observed:forall a,YlO s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbH _ _ _ _ Next).
+unfold Yl in*;rewrite Observed;[exact Value|left;unfold YD].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yuu child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YD.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
}
split;[exact Handles|split;[exact FinalTables|]].
intros a FieldA.
pose proof(YpP ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as Group.
pose proof(YU4 ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Before)as Scans.
pose proof(YeFf input ctxt s0 k b out sys ent ef lower bs pl rows n bo arr tx log buf cell directory floor target val D Beacon PlLocal Out Sys(reached_trans _ _ _ _ _ _ Dispatch Visit)TargetName Addr Prior Group Scans CellFit BufFit ArrEnd Base Lo ltac:(lia)U P Call Cut a FieldA)as Saved.
change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite Saved.
change(memory(Yj ent)a=memory s a);now rewrite En,Same.
Qed.
End QawL.
Module QawM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qavu Qcx Qas QxE QvB QaL Qaa Qm6 Qap Qb5 QMR Q9p QacU Qb3 Ql4 QyU Qbe Qab QY QJ QQ QG QT Qdw QZ Qae QUd Qbb QU Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import Qacr Qap QaG QQ QG Qai QaU Qby Qae.
Import Parameters.
Import QfF QacV Qch Qig Q2D.
Theorem YeFh {F}(start en s t:state 64 F)lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(protect:word 64->Prop):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaN en ->reached YaN en Yyd s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->Ya s(strlit "msg")msg ->Yan s msg 152 first ->YdH s child msg ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Yyd,s)=(YdZ raised rv,t) ->lower<=clock t -> (forall copied last key stop,reached YaN en YlD copied ->evaluate(YlD,copied)=(None,last) ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->YaV copied bs tx msg fence first(Yai owns key stop) ->Ya6 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgU copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan copied msg 152 first ->YdH copied child msg ->forall a,protect a ->w2n a+8<=w2n msg ->memory last a=memory copied a) ->forall a,protect a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros M0 Base Root Site U P Ev Cells Fr Link Msg First Handle G C Warm Run Time Rest a Protected Low.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Root Site))as M.
change(evaluate(Yd2t,s)=(YdZ raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd2t s Yf1 gate/\ Ya gate(strlit "msg")msg/\Yj gate=Yj s/\ evaluate(Yf1,gate)=(YdZ raised rv,ended) /\Yj t=Yj ended).
{ destruct raised;[eapply Yd6w|eapply YMx]; [exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya6(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YCs s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:YdH gate child msg).
{ change(YdH(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaV gate bs tx msg fence first owns)by(change(YaV(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(Older:memory gate a=memory s a)by(change(memory(Yj gate)a=memory s a);now rewrite Frame).
pose proof WarmGate as(h0&os&fs&ws&H0&A0&Max&BsEnd&TxEnd&Gap0&MsgEnd&FEnd&_).
assert(EndTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ Here)as T;rewrite Run,Eval in T;cbn[snd]in T;lia. }
assert(Final:forall arm,reached Yf1 gate Ygq arm ->evaluate(Ygq,arm)=(Some(panSem.Return rv),ended) ->memory ended a=memory arm a).
{ intros arm FinalAt FinalRun.
change(w2n h0<=scratchStart)in Max.
refine(YVG start en arm ended lower child msg rv a M0 Base U P Root Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Here FinalAt))ltac:(lia)_ _ FinalRun EndTime);intros Eq;subst a;rewrite Yq in Low by(pose proof(w2n_lt h0);lia);lia. }
change(memory(Yj t)a=memory s a);rewrite Exit;change(memory ended a=memory s a).
destruct(YJM gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ subst raised;destruct Skip as(Next&Finish);rewrite(Final gate Next Finish);exact Older. }
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbH _ _ _ _ At)as Domain.
pose proof(QUd.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeDw gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yl;rewrite Keep;[exact V|left].
pose proof WarmGate as(head0&os1&fs1&ws1&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YNJ gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(CopyFrame:memory copied a=memory gate a).
{ unfold Yn in H0,Ptr;rewrite H0 in Ptr;injection Ptr as<-;apply Keep;left;lia. }
assert(Write:memory last a=memory gate a).
{ destruct raised.
- change(evaluate(YlD,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(Yd7W copied last rv(proj1(path_mapped _ _ _ _ Mg At))Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory;now rewrite Memory.
- rewrite(Rest copied last hp stop(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Here At))Tail Key Al Room New Gc Cc FirstCopied WarmHandle a Protected Low);exact CopyFrame. }
assert(Arm:memory arm a=memory gate a)by(change(memory(Yj arm)a=memory gate a);now rewrite End).
unfold Yd7S in Back;destruct raised;[subst arm|destruct Back as(Next&Finish);rewrite(Final arm Next Finish)];now rewrite Arm.
Qed.
End QawM.
Module QawN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qavb Qas QaD Qat QeO Qrz QbE Qa0 QaT Qbm Qaz QZ QU Qab QN QT QJ QQ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QLG.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem YeFi ceiling(s t:state 64 F)addr:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->CBefore ceiling t/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yo item))by(change(Yl(Yj ent)tx 8=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(YeEB ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yo item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&Words).
split.
2:{ intros b len a Owned Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yj ent)a=memory s a);now rewrite En. }
exact(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
Theorem YeFj ceiling(s t:state 64 F)addr ret:mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block In)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yo item))by(change(Yl(Yj ent)bs 72=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(YeEB ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaL(Yo item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&Words).
split.
2:{ intros b len a Owned Cell;change(memory(Yj t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yj ent)a=memory s a);now rewrite En. }
exact(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End QawN.
Module QawO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QLG QaD Qas Qaz Qc7 Qab QN QT QJ QU QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Qavn QawN Qau.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore:= (YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
Theorem YeFk ceiling(s t:state 64 F)addr rv base len a:owns base len ->YD base len a ->mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->CBefore ceiling last/\memory last a=memory en a) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->CBefore ceiling t/\memory t a=memory s a.
Proof.
intros Owned Cell M Cat Q Addr Witness Run.
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u/\memory u a=memory s a)_ _ _ s t addr rv M(conj Cat eq_refl)Q Addr _ Run).
- intros u v Frame[Cu Word];split;[exact(YGv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
change(memory(Yj v)a=memory s a);now rewrite Frame.
- intros u v key Mu[Cu Word]Query Key Mark.
destruct(YeFi bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv&Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v key r Mu[Cu Word]Query Key Mark.
destruct(YeFj bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv&Keep).
exact(conj Cv(eq_trans(Keep base len a Owned Cell)Word)).
- intros u v r Here[Cu Word]End Time;destruct(Witness u v r Here Cu End Time)as(Cv&Keep);exact(conj Cv(eq_trans Keep Word)).
Qed.
End OwnedAccountLookup.
End QawO.
Module QawP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QLG Qavn Qavo QaD Qacp QZi QdO Qas Qaz QyJ Qb9 Qah Qan Qai QN QT Qaf QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8 QawO QawH QhW Qh9 QaI Qau.
Theorem YeFl input ctxt s0 k b out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YD base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yaq out ->reached Yaq out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(YeFk bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling s t addr rv base len a Owned Word(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(YpP en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(Yas _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
destruct(YeFS input ctxt s0 k b sys _ en pl target lower D Beacon Pl Sys Target Tsys U P AtW)as(nib0&N0&Nlow&Sponge&PlLow).
pose proof Warm as(h0&os&fs&ws&Hp&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Owned)as(_&_&Top).
apply(YkW en last a v(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Visit));[|exact End].
exact(initialized_witness_word input ctxt s0 k en last h0 nib0 a lower v D Visit Hp Hi ltac:(destruct Word;lia)N0 ltac:(lia)ltac:(lia)U P End Ct'). }
split.
- exact(Yd7H input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YeEm input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End QawP.
Module QawQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavp QLG QxE Qu2 Qfv Qaw QaD QDS Qby Qacp Qas Qaz Qb9 Qah Qan QbC Qab Qic Qai QaB QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QawP Qae Qb8 QbO Qau.
Theorem YeFm input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YD base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned Word Low Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YGv HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Zw:Catalog z/\memory z a=memory s a).
{ apply(YeFl input ctxt s0 k b0 out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z&Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
assert(Lift:Catalog mid/\memory mid a=memory b a ->Catalog t/\memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
change(memory(Yj t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite Keep;exact Saved. }
apply Lift.
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj B eq_refl)].
assert(E:reached sys_body sys Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YpP b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
2:{ pose proof Warm as(h0&os&fs&ws&Hp0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,Hp0;rewrite Ptr in Hp0;injection Hp0 as<-.
destruct(Bounds base len Owned)as(_&_&Limit);apply Keep;destruct Word;lia. }
split.
- exact(YJ2 b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YeDw b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem YeFn input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YbE bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->YD base len a ->w2n pl<=w2n a ->reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Beacon Pl Target Owned _ Word Low.
exact(YeFm input ctxt s0 k b0 out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a Cover CellFit BufFit KeyFit D Beacon Pl Target Owned Word Low).
Qed.
End QawQ.
Module QawR.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavq QLG QaD Qba Qig Qacp Qas Qaz Qb9 Qah Qan Qfv Qic Qab Qai QN QT QJ QU QQ QG Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Ytw:=(Yh guestFn_get_code).
Import QawQ QJN Qr5 Qu4 Qb8 QbO Qau.
Theorem YeFo input ctxt s0 k b0 out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->owns base len ->YbE bs pl rows count log bo arr(BuilderKeyBuffer buf)tx base len ->YD base len a0 ->w2n pl<=w2n a0 -> (w2n a0+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a0) ->reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys YaN dispatch ->reached YaN dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->memory t a0=memory s a0.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Beacon Pl Target Owned Region Word Low Apart Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YuD bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YGv HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\memory mid a0=memory s a0).
{ apply(YeFn input ctxt s0 k b0 out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling target base len a0 Cover CellFit BufFit ltac:(lia)D Beacon Pl Target Owned Region Word Low Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(YpP code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo3 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(YdZi code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk ltac:(lia)ltac:(lia)CodeRun base len Region Word Apart)as Post.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Result.
change(memory(Yj t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
rewrite Post;exact Saved.
Qed.
End QawR.
Module QawS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QacT Qavv Qavx QvB QxE QaD Qdw Qacp Qas Qap QaL Q0d QyU Qae QcH Qau QT QJ QQ QU Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Parameters.
Import QacS QacQ Qaa.
Theorem YeFp {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns(observe:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaV copied bs tx msg fence first owns ->YgU copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) -> (forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n first/\w2n b+len<=scratchStart) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ YgU warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ forall b len a,observe b len ->YD b len a ->memory warmed a=memory copied a.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Ranges Run.
set(W:=fun s:state 64 F=>forall b len a,observe b len ->YD b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd73 fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(YpP copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
refine(Yd7P copied last child first key bs tx msg fence first owns(fun s=>YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s) (fun s=>YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\W s)M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte;split;[|intros b len a Seen Cell;now rewrite Mem].
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
exact(proj2(YeDw copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge[Before Saved];split;[|intros b len a Seen Cell;rewrite(FeeKeep s t fee Ms Es Charge a ltac:(pose proof(Ranges b len Seen);destruct Cell;lia));apply Saved with b len;assumption].
pose proof(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
exact(proj2(YeEu s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge)).
- intros s t Ms Name Es Ss Field Tables Write[Before Saved];split.
2:{ intros b len a Seen Cell;specialize(Ranges b len Seen)as(L&Size&Below&Limit).
pose proof Tables as(hp&old1&fresh1&warm1&Ptr&_).
rewrite(Yd7O s t child first key bs tx msg fence first owns hp b len Ms Name Es Ss Field Tables Ptr L Size Below Write a Cell);exact(Saved b len a Seen Cell). }
exact(proj2(YeEx s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write)).
- intros s Before;exact Before.
Qed.
End QawS.
Module QawT.
Import QaD QaU Qai Qaa.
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
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan QbY Qb9 Qb8 Qab Qaz Qat QfS Qa9 Qau.
Import alignment.
Import QbO.
Import alignment.
Import Qba Qdw Qb3 Q0d QacP QF0 Qhl Qaca Qas Qbr QyU Qch QawR QawS QvB QLG QaG Qig Qm6 Qb8 QbO Qap QacX QZ.
Theorem YeFq input ctxt s0 k b0 out sys dispatch copied last key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first parent target base len a:let owns:=Yai parent key stop in(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->parent b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b0 ->Ya b0(strlit "pl")pl ->Ya sys(strlit "target")target ->reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch YlD copied ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YF dispatch child ->Yer child ->YH child ->Yl dispatch child 112=Word msg ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yan copied msg 152 first ->YdH copied child msg ->YaV copied bs tx msg fence first owns ->YgU copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx base len ->YD base len a ->w2n pl<=w2n a ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->88<=w2n a ->w2n a+8<=w2n msg ->evaluate(YlD,copied)=(None,last) ->memory last a=memory copied a.
Proof.
intros owns Cover D start Beacon Pl Target Out Sys Scope Site U P Time Ev Cells Fr Link Cell Buf Early Arr Order Floor Front K Al Gap First Handle Group Catalog Region Word Above Apart Bottom Low Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope)))as Me.
pose proof(path_mapped _ _ _ _ Me Site)as Mc.
destruct Handle as(tab&Ec&Wc&Fd);rewrite(proj2 First)in Fd;injection Fd as<-.
assert(Slot:Yan copied child 168 first)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof Group as(h&old&fresh&warm&Hp&_&Max&BsEnd&TxEnd&GapF&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Obs:forall(b:word 64)len,b=n2w 88/\len=w2n msg-88 ->88<=w2n b/\24<=len/\w2n b+len<=w2n first/\w2n b+len<=scratchStart).
{ intros b len0[-> ->];change(w2n(n2w 88:word 64))with 88.
assert(112<=w2n YG)by(vm_compute;discriminate);repeat split;lia. }
assert(Query:query_owned owns key)by(split;[pose proof(w2n_lt stop);lia|exact(Ytv key stop parent Al Gap)]).
destruct(YeFp copied last child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns _(fun b len Own=>or_introl(Cover b len Own))Mc Fr K Ec Slot First Group Catalog(proj1 Query)(proj2 Query)Obs Run)as(warmed&fin&Warm&TailRun&Back&Kw&Gw&Cw&WarmKeep).
pose proof(path_mapped _ _ _ _ Mc Warm)as Mw.
pose proof(reached_trans _ _ _ _ _ _ Site Warm)as At.
rename Run into CopyRun,TailRun into Run,K into CopyKey,Kw into K.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last0&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>set(YRx:=ex)in*end.
assert(Tm:lower<=clock ef).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ At Entry)))as Bound;rewrite Call in Bound;cbn[snd]in Bound;lia. }
assert(Ce:YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)YRx)by(exact(YGv bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed YRx eq_refl(conj Gw Cw))).
pose proof(YeFo input ctxt s0 k b0 out sys dispatch YRx ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)target base len a(fun b len Own=>or_introl(Cover b len Own))Cell Buf Early Arr Order D Beacon Pl Target(or_introl(Cover base len(or_introl(or_introl Region))))Region Word Above Apart Out Sys Scope(reached_trans _ _ _ _ _ _ At Entry)Time Ce Floor Front Query eq_refl U P Call Tm)as Keep.
lazymatch type of Tail with evaluate(_,?post)=_=>set(post_state:=post)in*end.
assert(Stores:memory last0 a=memory post_state a).
{ refine(delegated_result_away dispatch child msg a(memory post_state a)Me Ev Cells Link _ _ post_state _ last0(reached_trans _ _ _ _ _ _ At Resume)eq_refl Tail Logic.I).
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
change(memory(Yj last)a=memory copied a);rewrite Back;change(memory last0 a=memory copied a).
rewrite Stores;change(memory ef a=memory copied a);rewrite Keep.
apply(WarmKeep(n2w 88)(w2n msg-88)a(conj eq_refl eq_refl));unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QawT.
Module QawU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qr5 QFD Qas QDF Qig Ql4 Qap QaL Qbr Qb9 Qan Qaz QZ Qab Qai QaU Qah QU QN QT QJ QQ QG Qac QY QaD Qavt QvB QpM Qm6 Qln Qdw Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Import Qavu QfA Qb8 Qcb.
Import QawL QawM QawT QawJ Qr5 Qu4 Qch Qaw.
Theorem YeFr input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->Ya sys(strlit "target")target ->Yl s msg 24=Word target ->YbR sys bo arr pl rows n bs cell ->reached QG.entry_call start Yaq out ->reached Yaq out YaN s ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->YgY s(child+n2w 168)%w ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaN,s)=(YdZ raised rv,t) ->lower<=clock t ->forall a,Yf6 pl bo a ->w2n a+8<=w2n msg ->memory t a=memory s a.
Proof.
intros D start Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time a Field Low.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Ms);apply(Ycr s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YeFg input ctxt s0 k b out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first target owns D Beacon Pl Target Tgt Prior Out Site Sys Path SystemTime Fr Ev Link Inputs Handle SlotOrder Order Bound Front Cell Buf KeyEarly Arr Cover Warm C First U P Run Time)as(post&last&val&Next&Tail&End&Msg&Code&Gr&Cat& (Slot&Wh) &Ready&Prefix).
pose proof(YaP _ _ _ _ Next)as Tpost;rewrite Run,Tail in Tpost;cbn[snd]in Tpost.
change(memory(Yj t)a=memory s a);rewrite End;change(memory last a=memory s a).
rewrite<-(Prefix a Field).
refine(YeFh start s post last lower raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns(Yf6 pl bo)M(Yaa _ _ _ D)Root Next U P Ev Cells Fr Link Msg Slot Wh Gr Cat Ready Tail ltac:(lia)_ a Field Low).
intros copied ending key stop At Copy Key Al Gap Gc Ac Cc Fc Hc x F L.
pose proof Prior as((Bs&PlLow&PlEnd&_) & (index&previous_heap&key0&j&owner&tab&_&Key0&_&_&_&LogStart&LogEnd&BoEnd&_) &_&_).
destruct(Yo3 input ctxt s0 k out _ sys D Out Sys)as(owner1&B&Sk).
rewrite Bs in B;injection B as<-;rewrite Sk in Key0;injection Key0 as<-.
pose proof(YwG input ctxt s0 k out _ sys _ _ D Out Sys Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(YeFZ pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)x F)as(Above&Apart).
destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)F)as(base&len&R&W).
exact(YeFq input ctxt s0 k b out sys s copied ending key stop lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns target base len x Cover D Beacon Pl Target Out Sys Path At U P SystemTime Ev Cells Fr Link Cell Buf KeyEarly Arr Order Bound Front Key Al Gap Fc Hc Gc Cc R W Above Apart ltac:(lia)L Copy).
Qed.
End QawU.
Module QawV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVY QcA Qib Qij Qzg Qck QaM Qaa QaB Qby Qae Qad Qbb QfF QaH QN QT Qaf QJ QG Qab Qbk QSS Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YeFs input ctxt s0 k lower s u hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(Ylo "frame_start")Ycj u prepared s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->globals u=globals s/\table_heap_frame s u hp hp.
Proof.
intros D start U P Site Time Path Ptr Align High.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbeQ start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd8c input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMm en s(YN _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfS _ _ _ _ _ Path)as(last&E&Data).
destruct(YXY s last rec(YN _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
pose proof(YJm _ _ _ _ _ Path _ _(reached_root prepared s))as Visits.
split;[exact Gl|constructor].
- exact Ptr.
- unfold Yn;now rewrite Gl.
- exact Align.
- exact(conj(N.le_refl _)High).
- now rewrite Gl.
- now rewrite Gl.
- exact(YbH _ _ _ _ Visits).
- exact(Qbk.reached_byte_order _ _ _ _ Visits).
- intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yy)with scratchStart in High;lia.
Qed.
End QawV.
Module QawW.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QawV Qck QaM QaB QavZ Qdw Qb5 QvB QaD Qas Qby QfF QaH Qah Qac QN QT QJ QQ QG Qab Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YeFt input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(Ylo "frame_start")Ycj u prepared s -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->globals u=globals s/\ YaV u bs tx msg fence first owns/\ YgU u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
destruct(YeFs input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl&Frame).
split;[exact Gl|].
exact(YeE6 s u hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Ms Group Catalog Frame(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl) (f_equal(fun g=>FLOOKUP g(Yag false))Gl)).
Qed.
End QawW.
Module QawX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QX2 QMz Qg4 Qd8 QaD Qdw Q6W QLG QvB Qas Qap QbP QaG Qck Qai Qab QaH QY Qah Qac QN QT QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YeFu input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->lower<=clock s ->YF s child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->exists head last out,reached Ycj s driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ (YkC s child ->YaV head bs tx msg fence first owns/\ YgU head bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
Proof.
intros D start U P Site Time Ev Cover Group Catalog Run.
pose proof(YC8 s bs tx msg fence first owns _ Cover Group)as Narrow.
destruct(Yd91 input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site Time Ev Narrow Run)as(en&mid&rv&head&last&out&Entry&In&Init&Head&Framed&Drive&End&Tables).
exists head,last,out;split;[exact Head|split;[exact Drive|split;[exact End|]]].
intro Quiet.
destruct(Y0a input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Entry))as Me.
pose proof(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Site Entry)ltac:(cbn;auto))as Empty.
assert(Ev':YF en child)by(change(YF(Yj en)child);now rewrite In).
assert(Cur':FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(Yj en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(Quiet':YkC en child)by(change(YkC(Yj en)child);now rewrite In).
assert(Group':YaV en bs tx msg fence first owns).
{ change(YaV(Yj en)bs tx msg fence first owns);now rewrite In. }
pose proof(YCs s en bs pl rows n bo arr tx log buf cell directory floor _ In Catalog)as Before.
pose proof(YeE7 en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Me Empty Ev' Cur' Fr Floor Gap Quiet' Group' Before Init)as After.
exact(@YGv _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)mid head Framed After).
Qed.
End QawX.
Module QawY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QVY QcA Qib Qij Qzg Qck QaM Qaa QaB Qby QfF QaH QN QT Qaf QJ QG Qab Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YeFv input ctxt s0 k lower s u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock s ->caller_path(Ylo "frame_start")Ycj u prepared s ->globals u=globals s/\forall a,w2n a<scratchStart ->memory u a=memory s a.
Proof.
intros D start U P Site Time Path.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbeQ start s C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd8c input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Floor&Room).
pose proof(YMm en s(YN _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
destruct(YfS _ _ _ _ _ Path)as(last&E&Data).
destruct(YXY s last rec(YN _ _ C _ _ Site)Key E)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals s)by congruence.
split;[exact Gl|];intros a Low;rewrite<-Mt;apply Keep;intro Eq;subst a;rewrite Yq in Low by lia;lia.
Qed.
End QawY.
Module QawZ.
Import QaH Qai Qaa.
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
Import Qak QQ QY QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qac Qak QhI QaB QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Import QbQ QfP Qg4 Qd8 Qbj Qck QaH QbP QaG Qap Qaa QpM.
Theorem YeFw input ctxt s0 k lower s t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->lower<=clock s ->YF s child ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Ycj s(Yh guestFn_frame_start)en/\Yj en=Yj s/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Ycj s driver head/\Yj head=Yj mid/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ (YkC s child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P Site Time Ev Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Y0a input ctxt s0 k lower s child D U P Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaG start_call Yqq s t _ eq_refl Run)as(next&Call&Tail).
destruct(Ydh s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Ycj s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Ycj s Yqq next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaG drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydh next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycj s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yj t=Yj back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
exists en,mid,rv,head,last,out;split;[exact Ren|split;[reflexivity|split;[exact Body|split;[exact Rhead|split;[exact End|split;[exact Dr|split;[exact(eq_trans Last Exit)|]]]]]]].
intros Quiet a Low;change(memory(Yj head)a=memory s a);change(Yj head)with(Yj next);rewrite End.
assert(Empty:empty_word en)by(exact(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
apply(proj2(Yd8z en mid child rec rv Ms Empty Ev Cur Fr Gap Quiet Body));split.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I.
destruct(Yuu child Fr)as(High&Base);change scratchEnd with 2965299200 in High.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt child);lia);lia.
Qed.
End QawZ.
Module Qawa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd8 Qas Qap QaG Qai Qck QaM Qji QY Qab QaU QaH QaB QN QT QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QawY QawZ.
Theorem YeFx input ctxt s0 k lower s t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch head last out,caller_path(Ylo "frame_start")Ycj launch prepared s/\ reached prepared s Ycj launch/\reached Ycj launch driver head/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ (YkC launch child ->forall a,w2n a<scratchStart ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev Run.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(Ykq _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeFv input ctxt s0 k lower s launch D U P At ltac:(lia)Path)as(Names&Keep).
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
destruct(YeFw input ctxt s0 k lower launch launched child D U P(reached_trans _ _ _ _ _ _ At Visit)ltac:(lia)Active Actual)as(en&mid&rv&head&last&out&Entry&In&Init&Head&From&Drive&End&Saved).
exists launch,head,last,out;split;[exact Path|split;[exact Visit|split;[exact Head|split;[exact Drive|split;[exact(eq_trans Frame End)|]]]]].
intros Q a Bound;exact(eq_trans(Saved Q a Bound)(Keep a Bound)).
Qed.
End Qawa.
Module Qawb.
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
Import QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qaa Qab.
Local Opaque evaluate.
Import QaH Qck.
Import SourceSemantics.
Import Qd8 Qib QcA Qck QaM QaB Qap Qaa Qa2 Q8s.
Import Parameters.
Lemma YeFy {F}(post launch:state 64 F)child rec msg target:code post=Yi ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->caller_path(Ylo "frame_start")Ycj launch prepared post ->Yl post child 112=panSem.Word msg ->Yl post msg 136=panSem.Word(n2w 0) -> (Yl post msg 168=panSem.Word(n2w 1) \/(Yl post msg 104=panSem.Word target/\ (memory launch target=memory post target ->YUm launch target))) ->YkC launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices.
destruct(YfS _ _ _ _ _ Path)as(z&Prefix&Data);destruct(YXY _ _ _ C Cur Prefix)as(_&Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->Yl launch msg i=Yl post msg i).
{ intros i I;unfold Yl;apply Heap;rewrite Yq by lia;lia. }
assert(L:Yl launch child 112=panSem.Word msg).
{ unfold Yl;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by lia;lia]. }
destruct Choices as[Dis|(Code&Test)].
- destruct(Yl launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End Qawb.
Module Qawc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qavk Qavu Qcb Qcx Qas QDF Qgk QfF Qig Ql4 QFz Qad0 Qacz Qaiv QZ Qbr Qch QbU QbB QaH Qba Qb9 Qai Qab QaU Qah QU QN QT QJ QQ QG Qac QY Qaw2 Qaw3 Qaw4 Qaw8 QaG Qaw Qbb QUd QaD Qdw Qb3 Q6W Qavz QvB QaL Qm6 QBU Qln QpM Qaa Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qavl.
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
Import Qdw Qb3 Q9v Qcb QaD Qcx Qas Qof QDF Qba QbU QbB QaH Qan Qb9 Qai Qab QU QN QT QJ QQ QG Qac QY Qah Qaw QZ Qby Qaa QbX QaU QvB QaL Qt5.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YeFz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs -> (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybk wrapper/\ evaluate(Ybk,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybk wrapper Ycq process/\ evaluate(Ycq,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys Yec before/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\YhR process msg te/\ Yaj bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ process msg bs/\ YgU process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaV process bs tx msg fence first owns/\ Publish tx log buf directory msg fence first floor packet stop mid returned) ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(exists mid returned,Yj mid=Yj tailfin/\Yj before=Yj returned/\Publish tx log buf directory msg fence first floor packet stop mid returned) /\ (YD1 false after after tailfin(ValWord child) /\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ YgU launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YK7, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaN dispatch/\ YgU dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan dispatch msg 152 first/\ reached YaN dispatch Yyd post/\ evaluate(Yyd,post)=(YdZ raised val,end_) /\ Yj ended=Yj end_/\Yj finish=Yj ended/\ YD1 raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YK7/\ Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yan post msg 152 first/\ YdH post child msg/\ YaV post bs tx msg fence first owns/\ YeEz post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaV finish bs tx msg fence first owns/\ YgU finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ YgU launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaV tailfin bs tx msg fence first owns/\ YgU tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEi input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yl after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target/\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr&Low&High&To&_);rewrite TargetAtChild in To;injection To as<-;auto. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop;split;[exact JournalName|].
split;[exact(reached_trans _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(YeEj after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)as[Skip|(raised&dispatch&ended&val&finish& (Dispatch&Eval&End&Journal&Ev&Field&Recipients&W&Group&Gr&Catalog&FirstDispatch&FinishChild&JournalStable& (depth&Prep&Depth&DepthData&DepthDispatch&DispatchFrame)) &RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(YeF5 after after tailfin child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)as(launch&AtLaunch&LaunchRun&ActiveChild&Tables&Bound&Memory).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&Flag&_).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]].
split.
- unfold dispatch_startup_fields,Yl in*;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->YgY dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaP _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(YvO start after depth dispatch lower child _ M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Yuu child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
destruct(YeEt input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out(reached_trans _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut) (proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)as(post&end_&YK7&Post&Continue&Return&Message&Code&New&NewCatalog&FirstPost&HandlePost&WarmPost).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ Dispatch Post))as MapPost.
pose proof(YeF0 post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->YaV finish bs tx msg fence first owns/\ YgU finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ YgU launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(YeF4 input ctxt s0 k out sys dispatch ended post end_ lower val child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables&Final).
assert(TablesFinish:YaV finish bs tx msg fence first owns).
{ change(YaV(Yj finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(YCs ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yj finish));rewrite End;exact(YI _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain&_&Byte&_).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yj finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbH _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yj finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QUd.reached_byte_order _ _ _ _ Dispatch). }
destruct(YeF5 after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)as(launch&AtLaunch&LaunchRun&ActiveChild&LaunchTables&LaunchCatalog&Memory).
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md(proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(YC8 dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:Yan dispatch child 112 msg).
{ split;[exact(Ycr dispatch child 112 Md(proj1 Layout)ltac:(lia)eq_refl)|exact Field]. }
destruct(Yd8b input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval)as(ChildPtr&Transfer&CodeField).
assert(SameOperand:Yl dispatch msg 104=Yl after msg 24).
{ destruct Recipient as(ptr&_&_&To&_&CodeAt&_).
unfold Yl in*.
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr&_&_&_&_&_&Flag&_).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite<-SameOperand]]. }
exists launch;split;[exact AtLaunch|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]].
split.
- unfold dispatch_startup_fields,Yl in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yl dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(Yda5 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first target D(reached_trans _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yl in*;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth), (f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->YaV tailfin bs tx msg fence first owns/\ YgU tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ intro Exn;subst raised.
destruct(YeF6 post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover MapPost Copy)as(Tables&Bound).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler&done_&H&HandlerFrame&Handler&EndTail&Names&Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaV handler bs tx msg fence first owns).
{ change(YaV(Yj handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(YCs end_ handler bs pl rows n bo arr tx log buf cell directory floor _ FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YF handler child)by(change(YF(Yj handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaP _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(YeFE start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first(ValWord child)owns Cover M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)as(AfterHandler&AfterCatalog).
split.
- change(YaV(Yj tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- exact(YCs done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog). }
exists raised,dispatch,ended,val,finish,post,end_,YK7;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj Copy(conj Finished Exceptional)).
Qed.
End Qawc.
Module Qawd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qavu Qcb Qcx Qas Qgk QfF Qig Ql4 QFz Qad0 QZ QbU QaH Qb9 Qai Qab QU QN QT QJ QG Qaw2 QaG QaD Qdw Qb3 QLG Qavz QvB QaL Qm6 QpM Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qawc.
Theorem YeG0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->YuD bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\ (YD1 false after after tailfin(ValWord child) /\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ YgU launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YK7, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaN dispatch/\ YgU dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan dispatch msg 152 first/\ reached YaN dispatch Yyd post/\ evaluate(Yyd,post)=(YdZ raised val,end_) /\ Yj ended=Yj end_/\Yj finish=Yj ended/\ YD1 raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YK7/\ Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YgU post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yan post msg 152 first/\ YdH post child msg/\ YaV post bs tx msg fence first owns/\ YeEz post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaV finish bs tx msg fence first owns/\ YgU finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ YgU launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaV tailfin bs tx msg fence first owns/\ YgU tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaV mid bs tx msg fence first owns ->YgU mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ YgU returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
destruct(YeFz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(YeEa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result) &Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop.
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj _ Cases))))))))))))))).
intro Layout.
destruct(YGv bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)tailfin mid Mid Layout)as(Tables&Catalog).
exact(YGv bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)returned before Frame(Result Tables Catalog)).
Qed.
End Qawd.
Module Qawe.
Import Base Classical.
Import panLang.
Import panSem.
Import Ast.
Import QYM QbW QiB Qav QcT QaW QG QaH QN QT QJ.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Example system_prepared_parent_ok:excludes_site(Yiw YbNZ(YjT YbNZ))(fun _=>true)body=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YeG1 {F}(sys entry ready:state 64 F):code sys=Yi ->reached body sys preparation entry ->reached body sys prepared ready ->evaluate(preparation,entry)=(None,ready).
Proof.
intros C At Next.
destruct(proj1 preparation_origins)as((D&T) &Only&_).
destruct(Ygm YbNZ _ _ D T body sys ready prepared C system_prepared_parent_ok eq_refl Next eq_refl)as(p&u&Parent&Child& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C Parent Matched)as In.
assert(G:Ye1(YjT YbNZ)body=[after_open_site]).
{ change(Ye1(YjT YbNZ)QG.entry_call=[after_open_site]);exact Only. }
rewrite G in In;destruct In as[<-|[]].
assert(H:reached body sys preparation u)by(eapply reached_child;[exact Parent|apply seq_left_run]).
assert(entry=u)by(exact(YQe sys entry u C At H));subst entry.
unfold after_open_site in Child;inversion Child;subst;assumption.
Qed.
End Qawe.
Module Qawf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd8 Qas Qap QaG Qai Qck QaM QY Qab QaU QaH QaB QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QawY Qawa Qawb Qg4 Q2o QaI Qb8 QU QpM Qap QaG QZ.
Theorem YeG2 input ctxt s0 k b sys s t child lower msg target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)sys ->Yj sys=Yj b ->Ya sys(strlit "target")target ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->Yl s child 112=Word msg ->Yl s msg 136=Word(n2w 0) -> (Yl s msg 168=Word(n2w 1) \/Yl s msg 104=Word target) -> (Yl s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->exists head last rv,reached prepared s driver head/\evaluate(driver,head)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\(exists u,caller_path(Ylo "frame_start")Ycj u prepared s/\YkC u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Beacon Enter Frame Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(reached_trans _ _ _ _ _ _ Beacon Enter)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeFx input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)as(launch&head&last&rv&Path&Visit&At&Drive&End&Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(YeFv input ctxt s0 k lower s launch D Un Pn Root ltac:(lia)Path)as(Names&_).
assert(A:YF launch child)by(unfold YF;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(YaP _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(Ycj,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(Y0a input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia)A)as(rec&Fr&Cur&Floor&Gap).
rewrite Names in Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:YkC launch child).
{ refine(YeFy s launch child rec msg target(YN _ _ C _ _ Root)Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(YdZe input ctxt s0 k sys lower target b D Beacon Enter Frame Target ltac:(pose proof(Yas _ _ _ _ Scope);lia)U P Ycj launch Lroot(eq_trans Held Saved)). }
destruct(Yuu child Fr)as(H&_);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj(ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End Qawf.
