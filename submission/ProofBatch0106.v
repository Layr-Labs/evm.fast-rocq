From Candidate Require Import ProofBatch0056 ProofBatch0085 ProofBatch0093 ProofBatch0102 ProofBatch0090 ProofBatch0080 ProofBatch0095 ProofBatch0100 ProofBatch0054 ProofBatch0000 ProofBatch0034 ProofBatch0014 ProofBatch0082 ProofBatch0081 ProofBatch0021 ProofBatch0039 ProofBatch0007 ProofBatch0013 ProofBatch0105 ProofBatch0075 ProofBatch0103 ProofBatch0057 ProofBatch0058 ProofBatch0006 ProofBatch0073 ProofBatch0078 ProofBatch0043 ProofBatch0011 ProofBatch0047 ProofBatch0062 ProofBatch0092 ProofBatch0086 ProofBatch0089 ProofBatch0091 ProofBatch0101 ProofBatch0002 ProofBatch0024 ProofBatch0055 ProofBatch0035 ProofBatch0004 ProofBatch0097 ProofBatch0096 ProofBatch0001 ProofBatch0063 ProofBatch0084 ProofBatch0079 ProofBatch0066 ProofBatch0067 ProofBatch0018 ProofBatch0003 ProofBatch0023 ProofBatch0022 ProofBatch0083 ProofBatch0094 ProofBatch0098 ProofBatch0077 ProofBatch0074 ProofBatch0071 ProofBatch0040 ProofBatch0046 ProofBatch0052 ProofBatch0036 ProofBatch0069 ProofBatch0045 ProofBatch0065 ProofBatch0025 ProofBatch0012 ProofBatch0051 ProofBatch0026 ProofBatch0010 ProofBatch0009 ProofBatch0019 ProofBatch0072 ProofBatch0059 ProofBatch0060 ProofBatch0005 ProofBatch0064 ProofBatch0044 ProofBatch0037 ProofBatch0032 ProofBatch0070 ProofBatch0029 ProofBatch0038 ProofBatch0020 ProofBatch0041 ProofBatch0053 ProofBatch0068 ProofBatch0099 ProofBatch0008 ProofBatch0076 ProofBatch0049 ProofBatch0028.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
Module QbrY.
Import Qno.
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
Import Qnd Qbkj QblF Qb8R QbWX Qbfu QDp Qas QT Qan QaF QaG Qzy QaE Qos QQ QaH Qai QJ QY QN QG Qbr1 QbrT QbrX QzT Qro Qd3 QbTj Qui.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh5M cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\YrV s t bs tx msg.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.
intros L0 PL Out BA Low SP Nib FP FB Gs.
destruct Read as(Loc&Marks&_).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:Qjc.Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }
refine(Yh5F s bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout B(Loc ev E)Order Fetch Call PL ltac:(lia)BA ltac:(lia)SP Nib(Yka input ctxt s0 k sys driver head D Root Path)FP FB Gs _).
intros h site args x body ls rt v z Hit Eq A Here Gx Old En Run Bound.
destruct(YfyU start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
exact(Yh5L input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Root U P Before After(Qac.path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time Init Journal Hit Eq A Here En Run Bound Old Good L0 PL Out BA Low SP Nib(Yka input ctxt s0 k sys driver head D Root Path)FP FB Gx).
Qed.
Theorem Yh5N cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs.
exact(proj1(Yh5M cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)).
Qed.
End QbrY.
Module QbrZ.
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
Import QN Qao Qb0 Qos Qcn.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaK Qb8t Qjm QZ QnO Qbu Qcy QaC Qau Qaje Qjl.
Lemma Yh5O {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->YbG s msg ->YLD s bs tx msg ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya7 s child rec ->Ybh s child msg ->YuC bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache&Idx&Aa&Ak)Fr Low Gap St Links.
pose proof Tables as(hp&old&fresh&warm&H&_&Limit&Bt&Tf&Fm&_&_&_&_&_&_&W&Group&_).
pose proof Order as(OL&OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].
unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_&WordA) &Wa&_);change(Yl s msg 152=Word(Yq a))in WordA.
destruct BindB as((_&WordB) &Wb&_);change(Yl s msg 160=Word(Yq b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' &Sa&Ta);destruct(Ak hp H)as(b' &Sb&Tb).
assert(a'=a)by(apply(Ya9 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya9 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Y8(memory s)msg 152=Yq a)by(change(theWord(Yl s msg 152)=Yq a);now rewrite WordA).
assert(B:Y8(memory s)msg 160=Yq b)by(change(theWord(Yl s msg 160)=Yq b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L&_);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia)) (conj(YdAv s hp a child RA Floor)(YdAv s hp b child RB Floor))))))).
Qed.
End QbrZ.
Module Qbra.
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
Import Qjc QbrY Qb8R QbTj QbWX QbNN QzT QbQu Qjl QbiJ Qbfu QbrZ QDp Qas Qb0 QZ QT Qan QaF Qaa QaG Qzy QaE Qos QQ QaH Qac Qai Qcn QJ Qbu QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh5P cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s -> (exists ev rec,Ya7 t ev rec) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.
intros L0 PL Out BA Low SP Nib FP FB Gs(ev2&rec2&Stack).
destruct(Yh5M cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)as(Gt&Replay).
destruct(Replay(YRR s bs pl rows n bo arr tx log builder msg fence first Joint))as(Post&Pins).
destruct Read as(Loc&Marks&_).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:Qjc.Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }
destruct(YgoN input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P(path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time Layout Orders Marks(proj1(proj1 Good)ev E)Call)as(_&Et&Rt&Saved).
pose proof Stack as(Et' &Rt' &_).
unfold YF in Et,Et';rewrite Et in Et';injection Et' as<-.
rewrite Rt in Rt';injection Rt' as<-.
refine(Yh5O t ev rec bs pl rows n bo arr tx log builder msg fence first(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt) (proj1(proj1(proj2 Gt)))Post Fr Lo Sep Stack _).
assert(Cells:forall i,i=168 \/i=176 ->Yl t ev i=Yl s ev i).
{ intros i I;unfold Yl;apply Saved;split.
- right;destruct I as[->| ->];auto.
- pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
unfold Ybh,Y8;unfold Yl in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)), (Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qbra.
Module Qbrb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeU QVg QfX QZ QT QU Qod Qaa Qao QaG QaU Qbn QQ Qbd Qff QJ Qab QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Theorem Yh5Q {F} root(start s t:state 64 F)ev msg target r(P:state 64 F->Prop):reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YH ev -> (w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yl s ev 112=Word msg ->Yl s msg 32=Word target -> (forall x,P x ->YF x ev) -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall stmt x y o fuel,Yeh(effect_function YcP fuel)stmt=true ->mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaZ o ->P y) -> (forall mid en z v,evaluate(YsC,s)=(None,mid) ->Yj en=Yj mid ->reached root start(Yh guestFn_get_account)en ->Ya en(strlit "addr")target ->P en ->evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yah r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YsC,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;apply(Phrase YsC s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good||contradiction. }
pose proof(Phrase YsC s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yl mid ev 112=Word msg).
{ unfold Yl;rewrite(YfZG s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid msg 32=Word target).
{ unfold Yl;rewrite(YfZG s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yo ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YGy]balance_tail)in*.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YGy])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZH mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YGy](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(Getter mid en z v Fee eq_refl GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as<- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YI _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yis(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End Qbrb.
Module Qbrc.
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
Import QVg QbFU Qlz Q73 QgL QFG Qbh3 QbgK Qbrb QZ QT Qky Qan Qaa Qah QqO Qm2 Qgo QaU QsY QdH QdD QQ Qw1 Qa9 Qbz Qbd QeY Qac Qai QJ QaV QY QN Qkl QG QLm QdJ Qaj Qsa QQM QbE QdS QjI.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem Yh5R input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yb8 h tx -> (YcG bs target \/Ycj h bs tx msg fence first target) ->let P:=fun s=>Yae s ev/\rj_inv h ev rec tail l bs tx msg fence first s/\ Ye0 s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target Fields TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(Yh5Q body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Buf&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yee x y ev(f_equal(@Yx _)F)Buf)|].
refine(conj(Yj0 x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkI x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))_)).
exists a,b;exact(proj2(Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))).
- intros stmt x y o fuel Check Mx(Buf&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(Ys7 stmt x y ev rec fuel o Check Mx Fr(conj St Buf)Call Flow))|].
refine(conj(Yue x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))_)).
exists a,b;exact(proj2(Ytm stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)).
- intros mid en z v Fee Eq Site Key(Buf&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Keep:(forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q) ->Yae z ev).
{ intro High;apply(Yjs en z ev).
- exact(Yt1 en z _(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit)))Get _(or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold Yl;unfold YnG in I.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact Buf. }
destruct TK as[Sep|TK].
{ assert(Mode:Yem en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
{ apply Keep;intros q Hi Top.
exact(Y5F input ctxt s0 k en z v q sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit) (proj1 L)_ Kp Key Sp Top Hi U V Get(N.le_trans _ _ _ Time T)). }
split.
+exact(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+destruct(YfZE input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(Iz&Lz).
split;[exact Iz|exists a,b;exact Lz]. }
destruct Live as(_&J0&Ix0&_).
assert(FieldsE:Yb8 en tx).
{ apply(Yih h en tx Fields).
intros spec I;pose proof(YDe spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yub YsC h mid ev rec 2%nat None eq_refl Ms Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:Yfm h en bs tx msg fence first).
{ apply(Yvp h mid en _ _ _ _ _ Eq).
apply(YgM7 YsC h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr(proj1(proj1(proj1 J0)))Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(YT1 h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlY en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Ygj1 input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&LinkedZ&_&Protected&Pass&Marks&Words).
pose proof(Ygla en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
exact(conj(Keep(proj1(Protected sp Sp))) (conj Jz(conj Iz LinkedZ))).
Qed.
End Qbrc.
Module Qbrd.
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
Import QbTj Qjl Qbfu Qbrc QbSy Qas QZ QT Qky Qaw Qan QaF QaG Qah QsY QQ QaH Qa9 Qbz Qbd Qac Qai QJ QY QN QG QdJ QbE Qab.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import Ast HostMemory.
Theorem Yh5S input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yb8 s tx ->Ye2 bs tx msg fence first s ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YuC bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder Sys Path Hit U V Time Floor Order Fields Read Fund(Ix&e&r0&a&b&_&Lo&_& ((E&R&_) &L))Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M(Qaw.Yac guestAst _ s0 D)U V Sys Path Hit Time Fund)as(_&_&root&stack&ev&rec&tail&l&N&X&C&Buf).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof St as(Ev&Cur&_).
unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
rewrite Cur in R;injection R as<-.
refine(YgDP main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b(or_introl eq_refl)At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_&Ih) &_&Lh)Run Good.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(Xh&Rh&_).
destruct(proj1(Yog bs tx msg fence first s h Eq Read)ev(proj1(proj1(proj1 Xh))))as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 Lh)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fh:Yb8 h tx).
{ apply(Yih s h tx Fields);intros spec I;unfold Yl;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
assert(Bh:Yae h ev)by(change(Yae(Yj h)ev);rewrite Eq;exact Buf).
destruct(Yh5R input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target D Sys Site U V Time Floor Order N Lim Ptr Tgt Fh TK(conj Bh(conj(conj Xh(conj Rh(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))Run Good)as(_&Jy&Iy&aa&ak&Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists aa,ak;exact(conj Sy Ly)].
Qed.
End Qbrd.
Module Qbre.
Import QnC QbSI QbRt Qvx QbQw Qaa Qsf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QbSH QmI QbRr Qjl QcI Qas Qky Qgz Qhw QbW QdU QaF Qcp FrameIterationWork Qa4 QbT Qam QbN QaG QbE Qah Qcm QsY Qbq QaR QQ QaH Qbz Qb6 Qac Qai Qaz Qo9 QlQ QJ Qab Qaj Q4y QeC QY QN QG Qap Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
Lemma Yh5T {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:YuC bs pl rows n bo arr tx log builder msg fence first s ->Yg95 s bs tx msg fence first.
Proof.
intros(((Tables&_) &_) &_).
exists(YS bs pl rows n bo arr tx log builder fence first).
split;[exact Tables|];split;left;left.
- right;right;right;right;right;split;reflexivity.
- right;right;right;left;left;left;split;reflexivity.
Qed.
Lemma Yh5U input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in(forall root stack ev rec tail l u,YaH(dec_clock x)ev rec tail ->reached QG.entry_call start Yz en ->nested_frames root stack((ev,rec)::tail) ->rj_inv en ev rec tail l bs tx msg fence first en ->Yae en ev ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yae u ev) /\ YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\ (tail=[] \/forall items,YbL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->exists kept,YbL u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo kept/\ forall q,List.In q kept ->List.In q items)) ->Head y/\YbZ start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof Live as(Rd&_&_).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen&Cen&_).
assert(Buf:Yae en ev).
{ destruct Bx as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest(conj Xen(conj Cen(fun a _=>eq_refl)))Buf)as Effects.
split.
2:{ apply(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E&R&_).
change(YaC en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
destruct(Effects u Site Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer). }
destruct(Yfe x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Effects u Site Call)as(((Xu&Cu&Ob) &_) &Owned&Rows).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(YiH u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Ygk u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yei(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfWd start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YXf start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yh5T u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Ymx y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9A u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
intros parent prev I.
destruct(Ymd _ _ _ _ _ Nest parent prev I)as(Above&Fp).
assert(Hi:YpI en u ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yo in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Y4h en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
destruct Rows as[->|Keep];[contradiction|].
pose proof(Yg9A(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(proj2(proj2 Live)ev rec tail Cs))as Init.
destruct(YMR en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Init parent prev I))as(items&R0&Clear).
destruct(Keep items R0)as(kept&R1&Sub).
apply(Y6g u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo kept R1).
intros r Ir b len c k' Alloc;exact(Clear r(Sub r Ir)b len c k'(Back b len Alloc)).
Qed.
Lemma Yh5V input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in(forall root stack ev rec tail l u,YaH(dec_clock x)ev rec tail ->reached QG.entry_call start Yz en ->nested_frames root stack((ev,rec)::tail) ->rj_inv en ev rec tail l bs tx msg fence first en ->Yae en ev ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yae u ev) /\ YuC bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\ (tail=[] \/forall items,YbL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->YbL u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items)) ->Head y/\YbZ start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
refine(Yh5U input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Run.
destruct(Body root stack ev rec tail l u Cs Site N J Buf Run)as(Packet&Read&Rest).
split;[exact Packet|split;[exact Read|]].
destruct Rest as[Nil|Keep];[now left|right].
intros items R;exists items;split;[exact(Keep items R)|auto].
Qed.
End Qbre.
Module Qbrf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qjc QbFU Qjl QbT6 QbSy Qsa QZ QT Qky Qan QaF Qaa QQM QbE Qah QqO Qgo QaU QsY QdH QdD Qyl QQ Qa9 Qbz QeY Qac Qai QJ QaV Qab Qaj QY QN Qkl QbFW QG QdS Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem Yh5W input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yem en bs tx target) ->let P:=fun s=>Yae s ev/\rj_inv h ev rec tail l bs tx msg fence first s/\ Ye0 s bs pl rows n bo arr tx log builder msg fence first/\ Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(YfZI body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Buf&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yee x y ev(f_equal(@Yx _)F)Buf)|].
exact(conj(Yj0 x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkI x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Buf&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(Ys7 stmt x y ev rec fuel o Check Mx Fr(conj St Buf)Call Flow))|].
exact(conj(Yue x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(Ytm stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Buf&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yem en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(Yddc en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split.
{ apply(Yjs en z ev).
- exact(Yt1 en z _(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit)))Get _(or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold Yl;unfold YnG in I.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
refine(Y5F input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit) (proj1 L)_ Kp Key Sp _ _ U V Get(N.le_trans _ _ _ Time T)).
all:try rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
- exact Buf. }
split.
+exact(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+exact(YfZE input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
Theorem Yh5X input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (forall h,reached main sys body h ->Yj h=Yj s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yem en bs tx target) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yae s ev ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yae t ev) /\ YuC bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(YgDQ input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b D Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call). }
refine(YgDz main sys s t root stack ev rec tail l 71 bs tx msg fence first(or_introl eq_refl)At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
assert(Bh:Yae h ev)by(change(Yae(Yj h)ev);rewrite Eq;exact Buf).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
destruct(Yh5W input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq) (conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))Run Good)as(By&Jy&_).
exact(conj Jy By).
Qed.
End Qbrf.
Module QpU.
Import QbWR Qay QbW1 QbVt QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbdb QmI Qjl Qbre QcI Qas QT Qan QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qah Qcm Qzy Qos Qbq QaR QQ QaH Qb6 Qac Qai Qaz QlQ QJ QY QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
Import Qbrf Qgx Q3x Qep.
Definition Yh5Y(s t:state 64 HostMemory.HostMemory)j bs tx:Prop:= ~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ ((w2n b=49 \/w2n b=63 \/w2n b=59) \/w2n b=60 \/ (w2n b=71/\selfbalance_ready(Ybj(YaX s)pc)bs tx)).
Lemma Yh5Z input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yln x ->Yh5Y(dec_clock x)y j bs tx ->Head y/\YbZ start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After KeyGap Past On Step Time Head Live Bx W(Ix0&W0&_)Meter(NC&pc&b&Pc&Fetch&Kind).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh5V input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
destruct Kind as[Kind|[Copy|(Code&Ready)]].
{ destruct(YgcA input ctxt s0 k sys en u(w2n b)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Buf Fetch Call)as(A&B).
refine(conj A(conj B _)).
right;intros items Rows.
exact(YgKM input ctxt s0 k sys en u(w2n b)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak first(n2w 0)address lo items D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call). }
{ unfold w2w in Fetch;rewrite Copy in Fetch.
destruct(YgE2 input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D(proj1(YrF x en Meter eq_refl))Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call)as(A&B).
refine(conj A(conj B(or_intror _))).
intros items Rows.
exact(YgLB input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak first(n2w 0)address lo items D(proj1(YrF x en Meter eq_refl))Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows). }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
pose proof(Yh5X input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak D Sys Here U P TimeSys Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo J Ix L Buf Fetch Call)as Out.
refine(conj(proj1 Out)(conj(proj2 Out)(or_intror _))).
intros items Rows.
refine(YgKD input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak first(n2w 0)address lo items D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt _ Lo J Ix L Rows Fetch Call).
intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption].
Qed.
End QpU.
Module Qbrg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qb4l QbSr QbSq QpA QbSI QbSG Qas QdU Qcl QaF QaG QbE QaE QsY QQ Qbz QxP Qbd QJ QeC QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma Yh5a {F}(start en u:state 64 F)root stack ev rec tail l op bs tx msg fence first hp:mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yaq=Some(ValWord(n2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yae en ev ->YZ en ->Yer en ->YgD0 en ->Yn en hp ->w2n hp<=scratchStart ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yae u ev) /\ YgCz en u ev rec hp(YgCw hp).
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Scratch Ptr Hi Call.
pose proof(YgD1 en ev rec tail l hp X Ptr Hi Scratch)as Storage.
destruct(Yvx en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
split.
- exact(YgD3 start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Storage M Site Range Fetch Men N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- exact(Y8i start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
Qed.
Lemma Yh5b(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo en op:mapped start ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ en ->(forall ev,YF en ev ->Yae en ev) ->160<=op<=164 ->Yer en ->YgD0 en ->YgAQ start bs pl rows n bo arr tx log buf address msg fence first lo op en.
Proof.
intros M Before After Arena Buf Range Ready Scratch u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(YT4 en u _ Men Bn(YgCv op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Witness as(Pw&Rpe&Pfx&Pk).
pose proof Rpe as(hp&_&_&_&H&A&Max&_).
destruct(Yh5a start en u root stack ev rec tail l op bs tx msg fence first hp M Site Range Bn Men Nest Xen Cen(Buf ev(proj1(proj1(proj1 Xen))))Arena Ready Scratch H Max Call)as(((Xu&Cu&Ob) &_) &_&Bs&Ts&Keep&_&stop&Top&Al&Span).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
exact(YGl en u bs tx msg fence first hp stop Pw Rpe H Top Al Span Bs Ts Dom Be Keep).
- intros parent prev I Back Live.
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp stop Live H Top Al Span Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply J;cbn;tauto].
+intros a _;exact(Keep a).
+intros b len Alloc;left;exact(Back b len Alloc).
Qed.
End Qbrg.
Module QpX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSH QpA Qbrg Qep QmI QbSG QcI Qky Qaw QbW QaF Qcp FrameIterationWork Qa4 QbT Qam QbN QaG Qah Qcm QaE Qbq QaR QQ QaH Qbd Qai Qci Qaz QJ QY QN QG Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Lemma Yh5c input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j -> ~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->let en:=Ybj(YaX(dec_clock x))pc in eval en Yaq=Some(ValWord(w2w b)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->160<=w2n b<=164 ->Yln x ->YgD0 en ->Head y/\YbZ start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Range Meter Scratch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Ymi start x Yb9 lower M(Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(YrF x en Meter eq_refl))as Ready.
split.
- apply(YgAS start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
refine(Yh5b start bs pl rows n bo arr tx log buf address msg fence first lo en _ M Before After Arena _ Range Ready Scratch).
destruct Bx as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
intros ev Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as<-;exact Buf.
- apply(YgAT input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf Fe Gap.
destruct Live as((Full&C) &_).
destruct(proj1 Full)as(ev&rec&tail&root&stack&X&N&Spill&_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first N eq_refl(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
change(YaC en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof Ca as(owns& (hp&_&_&_&Ptr&_&Hi&_) &_).
destruct(Yh5a start en u root stack ev rec tail l(w2n b)bs tx msg fence first hp M Site Range Fetch Men N Xa Ca Buf Ba Ready Scratch Ptr Hi Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer).
Qed.
End QpX.
Module Qbrh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgR Q0J QbVc QhU QcD QoP Qas Qag QYJ QaF QQ Qac QJ Qab QaxM QN Qat QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YO2 start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Lemma Yh5d(a b:state 64 F):mapped start ->reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 64)) ->YmQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a ->evaluate(Yz,a)=(None,b) ->C a ->C b.
Proof.
intros Ms Site Fetch(ev&rec&ca&cb&Fr&Low&Gap&St&_)Body Cache kb Key.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
assert(K:FLOOKUP(globals a)Yeu=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record& (h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&_).
assert(h=hp)by(change(Yn a h)in H;change(Yn a hp)in P;unfold Yn in H,P;rewrite H in P;injection P;auto).
subst h.
pose proof Layout as(_&_&_&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Max.
destruct(YgJn start a b ev rec(n2w 64)bs Ms Site ancestor_byte_checked Fetch Fr Low Gap St Bs ltac:(lia)Body)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yn b hp)by(unfold Yn;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(YiZ(Yj a)(Yj b)hp hp ws item R(N.le_refl _)_ D B _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Body).
+intros c len q Seg Fit;apply W.
*specialize(Record c len Seg);unfold YQT,YU,YC in*;lia.
*pose proof(YlJ(Yj a)hp ws item L R c len Seg)as(_&_&End).
unfold YC in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YgJo(Yj a)(Yj b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Outside Bound;apply W;[exact Outside|lia].
Qed.
End Cache.
End Qbrh.
Module Qbri.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QhV QgR QbVg QoP Qas Qag QaF Qah Qa7 Qayy Qzy Qzm Qlb QQ Qbd Qac QJ Qab QN Qat QG Qay Qby Qgr QbEC Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import ListNotations.
Theorem Yh5e input ctxt s0 k a out bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 92)) ->YmQ bs pl rows n bo arr tx log builder msg fence first a ->evaluate(Yz,a)=(None,out) ->YO2 start(Yj a)bs pl rows n bo arr tx log builder msg fence first ->YO2 start(Yj out)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder D start Site Fetch(ev&rec&ca&cb&Fe&Low&Gap&St&Rp&_)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0&_&_&_&Hp0&Al&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi0.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
destruct(YLN input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk2 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YD bs)+52<=scratchStart)by lia.
destruct(Y9f input ctxt s0 k a out ev rec kb(YD bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_&Keys&Wint).
refine(YgJu start bs pl rows n bo arr tx log buf msg fence first a out M Call(fun key I=>Keys key(in_or_app _ _ _(or_introl I)))_).
intros key ws item hp old fresh warm Bind Work(_&SK&KB&_)Ready Layout x End Cell.
rewrite Kb in Bind;injection Bind as<-.
pose proof Layout as(_&_&Max&_);change(w2n Yy)with scratchStart in Max.
apply Wint;[|lia].
destruct Cell as[(c&len&Seg&C)|Cell].
{ specialize(SK c len Seg);specialize(KB c len Seg).
unfold YU in KB,SK;unfold YC in C;unfold YU0;lia. }
pose proof(YJm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
split;[right;lia|].
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YC in C;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply QhV.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
Qed.
End Qbri.
Module Qbrj.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa4 Qao QbE Qar QgR QaG QbW Qkj QaF Qab Qgk Qfs.
Import Ql8 BBCopy Qae Qlb.
Import Qan.
Import QbVg Qgx QoP QoN Qat.
Theorem Yh5f input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->Ynd s v ->w2n YG<=w2n bs ->QXL.Y5T s ->mapped s ->YZ s ->YaC s ev rec ->Yae s ev ->eval s Yaq=Some(ValWord(n2w v)) ->YmQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->evaluate(Yz,s)=(None,t) ->YO2 start(Yj s)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YO2 start(Yj t)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Decl start Site Kind Sponge Kready M A X Buf Fetch(child&r&a&b&Fr&Lo&Gap&St&L)Call.
pose proof(proj1 X)as(E&R&_&Bank);pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Ptr&Align&Lim&_).
destruct(YgE3 input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)as(_&Keys&Interval).
refine(YgJu start bs pl rows n bo arr tx log buf msg fence first s t M Call Keys _).
intros kb world item top olds new hot _(Room&_)_ Cache Layout q End Cell.
pose proof(proj1 Layout)as P;change(Yn s top)in P.
unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
apply Interval;[|exact End].
destruct Cell as[(c&len&Seg&Cell)|Cell].
- unfold YC in Cell;destruct Seg as[(-> &_)|Seg];[lia|].
destruct Cache as(_&_&_&Before&Ready).
pose proof(Yt3 _ _ _ Ready _ _ Seg);lia.
- pose proof(YJm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Qbrj.
Module Qbrk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QeU Qjc QbFU QbI3 QbND QbW3 QbW2 QEg QY2 Qjo QbI2 QbHy Qas QfX QT QU Qky Qod Qaw Qan Qaa QcV Qah QqO Qgo QaU Qbn QsY QdD QQ QbM Qa9 Qbz Qff Qac Qai Qcn QJ QbX Qeh Qab Qaj QY QN Qkl QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem Yh5g input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxL(panLang.DecCall(if ext then strlit "code" else strlit "a")(YSp ext)(YxJ ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true -> (Yeh(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->YbS h ws item kb bs pl rows n bo arr tx log builder msg fence first -> (forall en z v,ext=true ->reached main sys(YCm ext)en ->evaluate(YCm ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->YZ en ->Ya en(strlit "addr")(ev+n2w 240)%w -> (exists aa ak,Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en) ->YbS en ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbS z ws item kb bs pl rows n bo arr tx log builder msg fence first) ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Ya7 t ev rec/\YbS t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Work C0 Ext Run Good Low.
assert(Move:forall x y:state 64 HostMemory.HostMemory,Yj y=Yj x ->Ya7 x ev rec/\YbS x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ya7 y ev rec/\YbS y ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros x y Eq(St&C);exact(conj(YiI x y ev rec(f_equal(@Yx _)Eq)St) (YcT x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq C)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YgKO ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)as[(Done&Saved&_)|(u1&l1&_&S1&M1&B1&C1&_&_&_&R1&F1)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l1 t F1)].
destruct(YgKR ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&C2&_&_&A2&_&R2&F2);apply(Move l2 l1 F2).
destruct(YgKP ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ _ r C2 Ms S2 B2 R2 Good)as[(Done&Saved&_)|(u3&l3&c&S3&M3&B3&C3cache&_&_&Loc3&R3&F3)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l3 l2 F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ split;[exact(proj1(YrN chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Lf))|].
exact(YfvM ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache). }
pose proof(YfvM ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxL u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YJF start u4 lower(strlit "c")M0(Yac _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgKY u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YMp u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&_&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YxJ ext)=Some([(strlit "addr",One)],(YCm ext,YSp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(YxJ ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yis(YxJ ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Move last l3 Ft).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygq h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCm ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
pose proof(YcT u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Cz:YbS z ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ destruct ext.
- exact(Ext en z v eq_refl Site Body ltac:(lia)Arena5 Kaddr(ex_intro _ aa(ex_intro _ ak Ben))Cen).
- assert(Key:Yem en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
exact(YfvK input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Body ltac:(lia)Work Sponge _ Kp Kb Kaddr Cen). }
assert(Post:exists a1 b1,Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(Yfew input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:Yem en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
destruct Ben as(_&_& (_&Len) &Hen).
destruct(YfZE input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaL _ _ _ N)as((_&Gap&_) &_);lia)Body)as(Hz&Lz).
pose proof(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1&b1&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(Ygq h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)as B6.
pose proof(proj1(proj1(proj2(proj2 B6))))as St6.
split.
- exact(proj1(proj1(proj2(proj2(YPo h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct M6 B6 Tail Lf))))).
- exact(YfvM ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf(YcT z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)).
Qed.
End Qbrk.
Module Qbrl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc Qbrk QEg QbWH QbSy QoP QT Qag Qky QYJ Qan QaF Qah QqO QsY QdH QdD QQ Qa9 Qbz Qbd QeY Qac Qai QJ QaV Qab QY QaxM QN QKi QG QbWE QVM Qao Qad Qaa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem Yh5h input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->YO2 start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->YO2 start(Yj t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YCg)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
assert(K:FLOOKUP(globals s)Yeu=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcT t(Yj t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YgKu main sys s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first Byte At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YkI s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcT(Yj s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct Kind as[->|[->| ->]].
- exact(Yh5g input ctxt s0 k _ YBy Yj4 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D op_balance_shape(proj1 account_tails_checked)YzO Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- exact(Yh5g input ctxt s0 k _ hash_tail Yj4 false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D op_extcodehash_shape(proj2 account_tails_checked)YzO Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- refine(Yh5g input ctxt s0 k _ size_tail YAt true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 _ Run Good Ty).
intros en z v _ AtCode Body Low _ Addr(aa&ak&_&_&_& (RM&CacheCode&Idx) &_)CacheEn.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(YgKq input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys AtCode U V Low Floor Work CacheEn RM CacheCode Idx Order Addr Hi Fit Body).
Qed.
End Qbrl.
Module Qbrm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjc QbWF QbWG QEg QbWH Qjo QbT4 QbT5 Q8L QoP QT Qag Qky QYJ Qan QaF QaG QbE Qah QqO QaU QsY QdH QdD QQ Qa9 Qbz Qbd QeY Qac Qai Qcn Qaq QJ QaV QbX Qab Qaj QY QaxM QN QG QdS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Theorem Yh5i input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yer h ->Yae h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Ya6 start ws ->YbS h ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya7 y ev rec/\YbS y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YgKr input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yae v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9J h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgDy h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YgKt u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiI last y ev rec(f_equal(@Yx _)Frame)St)(YcT last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.
Theorem Yh5j input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yer s ->Yae s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YO2 start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->YO2 start(Yj t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(K:FLOOKUP(globals s)Yeu=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record&Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcT t(Yj t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YgKu main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first ltac:(cbn;auto 8)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(YkI s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcT(Yj s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yee s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:Yer h).
{ intros child A;change(Yzt(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
exact(Yh5i input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Work Ch0 Run Good).
Qed.
End Qbrm.
Module QjW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgR QhU QcD QbT9 Qnd Qjl QoP Qpq Qas QT QrA QdE Qag QJ2 QU QYJ QaF FrameIterationWork Qa4 Qao QbT QsQ Qbq QeG QaR QQ Qzp QaH Qb6 Qac QaB Qb5 Qcn Qaf QJ QbX Qab Qpe Qb5r QY QaxM QN Qat QG Qae Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YO2 start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Lemma Yh5k(a b:state 64 F)ev rec(op:word 8):mapped a ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 a ev rec ->Yfd a op ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->C a ->C b.
Proof.
intros M Fr Low Gap St Price Fetch Body Cache kb Key.
assert(K:FLOOKUP(globals a)Yeu=Some(ValWord kb)).
{ pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite<-Eq;exact Key. }
destruct(Cache kb K)as(ws&item&Work&Record& (h&H&A&Cap&L&R) &KeyAway&BufAway&hp&old&fresh&warm&Layout&Sep).
pose proof Layout as(P&Al&Max&_).
assert(h=hp)by(change(Yn a h)in H;change(Yn a hp)in P;unfold Yn in H,P;rewrite H in P;injection P;auto).
subst h.
destruct(YGV a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Hb:Yn b hp)by(unfold Yn;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(YiZ(Yj a)(Yj b)hp hp ws item R(N.le_refl _)_ D B _).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Body).
+intros c len q Seg Fit;apply W.
pose proof(YlJ(Yj a)hp ws item L R c len Seg)as(_&_&End).
unfold YC in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(YrX(Yj a)(Yj b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros q Cell;apply W;exact(Yt4(Yj a)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.
Definition Yh5l(head:state 64 F)cut(pending:state 64 F ->word 8 ->Prop):Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->cut<clock b ->Y0j head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->C a ->C b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y0j head a b ->~Yfd a op ->pending a op ->C a ->C b).
Theorem Yh5m head cut:mapped head ->(cut<clock head ->Yan Yar(Yc9 head)=true ->C head) ->Yh5l head cut(fun _ _=>True) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YmQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->forall x,Qbq.driver_prefix head x ->cut<clock x ->reached driver head Yb9 x/\(Yan Yar x=true ->C x).
Proof.
intros Mh Seed(Finish&Other)Warm x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply Yaxo|exact(Seed Bound)].
- destruct(Yfe u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,Yj a=Yj(dec_clock u) ->Yj b=Yj v ->clock b=clock v ->Y0j head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(YbMz driver head _ v(YJ _ _(proj1 Mh)_ _ Inside)Inside Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(Yfe _ Again)as(ww&Test&Pos&_).
pose proof(Ycy(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
change(C fin).
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl));[|exact Go|unfold YO2;rewrite Frame;exact Live].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(QdE.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdCY mid ep(YJ _ _(proj1 Mh)_ _ Site)Ok)|exact(YdCn mid ep z(YJ _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(YeuF mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMr ep fin Exit).
+set(a:=Ybj(YaX(dec_clock u))pc)in*.
destruct(YUb a out Body)as(op&Fetch).
change(C out).
destruct(classic(Yfd a op))as[Price|No].
*destruct(Ypd bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock u)a eq_refl(Warm u Past On ltac:(exact(N.lt_trans _ _ _ Bound Strict))))as(ev&rec&ca&cb&Fr&Lo&Gap&Stack&_).
exact(Yh5k a out ev rec op(path_mapped _ _ _ _ Mh Site)Fr Lo Gap Stack Price Fetch Body Live).
*exact(Other a out op Site Fetch Body Bound(Origin a out eq_refl eq_refl eq_refl)No Logic.I Live).
Qed.
End Cache.
Theorem Yh5n start head cut bs pl rows n bo arr tx log buf address msg fence first lo:mapped head ->(cut<clock head ->Yan Yar(Yc9 head)=true ->YO2 start(Yj head)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yh5l start bs pl rows n bo arr tx log buf msg fence first head cut(fun _ _=>True) ->YgEq start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Seed Past Steps x y en u P On Run Next Time _ _ _ _.
pose proof(evaluate_clock _ _ _ _ Run)as Lt;change(clock y<=clock x-1)in Lt.
refine(proj2(Yh5m start bs pl rows n bo arr tx log buf msg fence first head cut M Seed Steps _ x P ltac:(lia))On).
intros z Q G T;destruct(Past z Q G T)as(_&_&_&Warm&_);exact Warm.
Qed.
Import Qgw Qbrh QbVg Qbri.
Import Qbrj Qgx QeQ Qep QeO QbE Qar QbW Qai Qci Qcm Qan QmA.
Import HostMemory.
Import Qbrl QbWH QbN QSx Qzy Qky QaG.
Import Qbrm QbTk BBCopy.
Definition Yh5o(a:state 64 HostMemory.HostMemory)bs tx(v:N) := (v=49 \/v=63 \/v=59) \/v=60/\Yer a \/v=71/\selfbalance_ready a bs tx.
Definition Yh5p a bs tx msg fence first v:=Yh5o a bs tx v \/160<=v<=164/\YgGv a bs tx msg fence first.
Definition Yh5q(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first head cut:=Yh5l start bs pl rows n bo arr tx log buf msg fence first head cut(fun a op=>List.In(w2n op)YfS/\ w2n op<>60/\ ~Yh5p a bs tx msg fence first(w2n op)).
Theorem Yh5r input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=cut ->Yrc head(cut+1) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yb0 head bs ws item ->Ya6 start ws ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yh5q start bs pl rows n bo arr tx log buf msg fence first head cut ->YgEq start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start M Base Sponge U P Le Meter Sys Path TimeSys Cache Work Past Steps.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mh.
refine(Yh5n start head cut bs pl rows n bo arr tx log buf address msg fence first lo Mh _ Past _).
2:{
destruct Steps as(Finish&Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin No _.
pose proof Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(Past pre Prefix On ltac:(lia))as(((Full&Own) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buf&_) &Index&Warm&_).
pose proof(Ypd bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)a Frame Warm)as Live.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path At))as Site.
destruct(classic(Yk4 op))as[Ar|Ar].
- exact(YgJv bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k a b op D M Site Ar Fetch Live Run).
- destruct(classic(w2n op=64))as[B|B].
+unfold w2w in Fetch;rewrite B in Fetch.
exact(Yh5d start bs pl rows n bo arr tx log buf msg fence first a b M Site Fetch Live Run).
+destruct(classic(w2n op=92))as[T|T].
*unfold w2w in Fetch;rewrite T in Fetch.
exact(Yh5e input ctxt s0 k a b bs pl rows n bo arr tx log buf msg fence first D Site Fetch Live Run).
*destruct(classic(Ynd a(w2n op)))as[Mem|Miss].
2:{ destruct(classic(Yh5p a bs tx msg fence first(w2n op)))as[Account|Rest].
2:{ apply(Other a b op At Fetch Run Time Origin No);split.
2:{ split;[|exact Rest]. intro Copy;apply Rest;left;right;left.
exact(conj Copy(proj1(YrF pre a(Meter pre Prefix On ltac:(lia))Frame))). }
destruct(YgE6 a _ Miss(YgBG a op Ar B T No))as[Writer|(_&Bad)];[exact Writer|].
exfalso;exact(proj2(proj2(YrF pre a(Meter pre Prefix On ltac:(lia))Frame))_ Bad). }
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0 pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(Own ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(proj1(proj1 Xa))as(E&R&_).
destruct Account as[Account|(Range&Logs)].
2:{ pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Path)(Ycl head pre Prefix))as Visit.
pose proof(Ymi start pre Yb9 lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(A:YZ a)by(change(YZ(Yj a));rewrite Frame;exact Arena).
assert(F:Yae a ev)by(change(Yae(Yj a)ev);rewrite Frame;exact Buf).
pose proof(proj1(YrF pre a(Meter pre Prefix On ltac:(lia))Frame))as Span.
exact(YgGx start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first M Site Range Fetch N Xa F A Span Logs Run). }
destruct Live as(child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
pose proof(YMG(dec_clock pre)a _ _ _ _ _ _ _ _ _ _ _ _ Frame Index)as Ix.
unfold w2w in Fetch;destruct Account as[Kind|[(Code&Span)|(Code&Ready)]].
{ exact(Yh5h input ctxt s0 k sys a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Kind Sys(reached_trans _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
{ rewrite Code in Fetch.
assert(Buffer:Yae a ev)by(change(Yae(Yj a)ev);rewrite Frame;exact Buf).
exact(Yh5j input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Span Buffer Sys(reached_trans _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
rewrite Code in Fetch;destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
exact(YgKv input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak D Sys(reached_trans _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Path)(Ycl head pre Prefix))as Visit.
pose proof(Ymi start pre Yb9 lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:Yj a=Yj pre)by exact Frame.
assert(A:YZ a)by(change(YZ(Yj a));now rewrite Fr).
assert(E:YaC a ev rec)by(change(YaC(Yj a)ev rec);now rewrite Fr).
assert(F:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Fr).
unfold w2w in Fetch.
exact(Yh5f input ctxt s0 k a b(w2n op)ev rec bs pl rows n bo arr tx log buf msg fence first D Site Mem Sponge(YUk start a M Base Site) (path_mapped _ _ _ _ M Site)A E F Fetch Live Run).
}
intros Bound On.
destruct(Past(Yc9 head) (prefix_entry head)On Bound)as(_&_&_&Warm&_).
destruct(Ypd bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock(Yc9 head))head eq_refl Warm)as(ev&rec&ca&cb&_&_&_&_&L).
exact(YgEH input ctxt s0 k sys driver head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item D Sys Path Cache Work(proj1 L)).
Qed.
End QjW.
Module Qbrn.
Import QaJ Qay QoP QpU Qpq QpP QaE QpT QpX QpA Qpp QpR QT QmK QpQ Ql6 QpW Qhn QlR QU Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaH QJ Qa4 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbd QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qa4 Qar Qai Qcm QY Qjl Qnd QgR QaG Qkj QaF Qab Qgk Qfs.
Import Ql8 BBCopy.
Import Qan Qgx Qep Qgw QeO Qa3 QnR QeY Qpe Qb5 QmI QcI Qbq Qb6 Qcp Qap Qaz QaR QbT Qam Qem QgI.
Import ListNotations.
Import QeQ QjW Qct QbX.
Definition Yh5s:list N:=YgEZ.
Lemma Yh5t v:List.In v YfS ->v<>49 ->v<>59 ->v<>60 ->v<>63 ->List.In v Yh5s.
Proof.
intros W A B C D.
assert(T:forallb(fun x=>existsb(N.eqb x)(49::59::60::63::Yh5s))YfS=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)T v W)as In;apply existsb_exists in In as(u&U&E).
apply N.eqb_eq in E;subst u;destruct U as[<-|[<-|[<-|[<-|U]]]];congruence||assumption.
Qed.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@YmQ HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Ye0 x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YuC(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition Yh5u(head:state 64 HostMemory.HostMemory)lower:Prop:= (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->clock b=lower ->Y0j head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->clock b=lower ->Y0j head a b ->RH a ->~Ynd a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) -> (160<=w2n op<=164 ->~log_ready a bs tx msg fence first) -> (~Yk4 op ->w2n op<>64 ->w2n op<>92 ->~Yden a op ->~Yfd a op ->List.In(w2n op)Yh5s -> (forall ev,YF a ev ->Ybn a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\ (Ix b ->~Yk4 op ->w2n op<>64 ->w2n op<>92 ->~Yf6F a op ->~Yfd a op ->List.In(w2n op)Yh5s ->W b)).
End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(YBa start head bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yh5v {F}(s t:state 64 F)j bs pl rows n bo arr tx log buf address msg fence first lo:Prop:= ~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ let en:=Ybj(YaX s)pc in eval en Yaq=Some(ValWord(w2w b)) /\160<=w2n b<=164/\(YgD0 en \/YgDG en bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yh5w(start head:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=let Head:=Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo in(forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=lower ->Yln x ->Head(dec_clock x) ->YbZ start x ->source_work YE YR(dec_clock x)=Some j ->YgEK(dec_clock x)y j ->~Yh5v(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo -> ~Yh5Y(dec_clock x)y j bs tx ->Head y/\YbZ start y).
  Lemma Yh5x cut a b:Earlier cut ->Y0j head a b ->cut<clock b ->YuC bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros Past(pre&next&Prefix&On&Run&Active&_&Frame&Eq&_)Strict.
destruct(Past next(Qbq.prefix_next head pre next Prefix On Run)Active ltac:(lia))as(_&_&Ix&Warm&_).
exact(Y4x bs pl rows n bo arr tx log builder msg fence first(dec_clock next)b Frame(conj Ix Warm)).
Qed.
Definition Yh5y(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEo(dec_clock x)y j bs tx ->YCo y base/\YFZ x y credit.
  Definition Yh5z(start head:state 64 HostMemory.HostMemory)cut bs pl rows n bo arr tx log buf msg fence first:=forall x y en u,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->reached YR(dec_clock x)Yz en ->eval en Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,en)=(None,u) ->clock y<=clock u ->YO2 start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Definition Yh60 lower:Prop:=forall cut,lower<=cut ->Earlier cut -> (Yrc head(cut+1) -> (Yh5z start head cut bs pl rows n bo arr tx log buf msg fence first \/Yh5q start bs pl rows n bo arr tx log buf msg fence first head cut) /\ Yh5y start head cut bs tx) /\ (Yrc head cut ->Yh5w start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ Yh5u bs pl rows n bo arr tx log builder msg fence first head cut).
Definition Yh61 lower:Prop:=YgE8 start head bs pl rows n bo arr tx log buf address msg fence first lo lower \/Yh60 lower.
Theorem Yh62 lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped start ->base_addr start=n2w sourceBase ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (exists n,YAo 1 head=Some n/\n<=30000002) -> (forall ev,YF head ev ->YdK head ev) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n bs -> (exists ws item,Yb0 head bs ws item/\Ya6 start ws) ->Yh60 lower ->forall cut,lower<=cut ->Earlier cut ->Yrc head cut.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge(ws&item&Init&Workspaces)Steps.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose(CacheAt:=fun c=>YgEq start head c bs pl rows n bo arr tx log buf msg fence first).
assert(MeterAt:forall cut,lower<=cut ->Earlier cut ->meter_steps head(cut+1) ->CacheAt(cut+1) ->meter_steps head cut/\CacheAt cut).
{ intros cut Le EarlierAt Advances Older.
assert(Prev:Yrc head(cut+1))by exact(YgBL head(cut+1) (YgBJ head Meter Aligned)Advances).
destruct(proj1(Steps cut Le EarlierAt)Prev)as(Cases&Pending).
assert(Next:YgEp start head cut bs tx).
{ intros x y Prefix On Run Active Time Bank Arena base credit Live Cap j Work Kind.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
- exact(Pending x y Prefix On Run Active Eq Bank Arena base credit Live Cap j Work Kind).
- destruct(Advances x y Prefix On Run Active ltac:(lia)base credit Live Cap)as(remaining& (Gas&Align) &Bound).
split;[exact Align|intros e _ _ _ _;exists remaining;auto]. }
assert(Cache:YgEq start head cut bs pl rows n bo arr tx log buf msg fence first).
{ destruct Cases as[Done|Rest].
- intros x y en u Prefix On Run Active Time.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+exact(Done x y en u Prefix On Run Active Eq).
+exact(Older x y en u Prefix On Run Active ltac:(lia)).
- rewrite Equal in B0,M,Root,Sys,Rest,U,P,EarlierAt,Workspaces|- *.
exact(Yh5r input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower Decl M B0 Sponge U P Le Prev Sys Path TimeSys Init Workspaces EarlierAt Rest). }
split;[|exact Cache].
assert(StepAt:YgBN start head cut).
{ assert(Block:forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut<clock x ->YgBW x).
{ intros x Pr On Time;destruct(EarlierAt x Pr On Time)as((_&Owned&_) &_).
exact(YgC3 x bs tx msg fence first Owned). }
rewrite Equal in B0,M,Root,Sys,Cache,Next,U,P,EarlierAt,Workspaces|- *.
exact(YgEN input ctxt s0 k head cut Decl M Root Block(YgER input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo Decl M Root Sponge U P Le EarlierAt(YgEb input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo Decl M Sys Path TimeSys Sponge U P Le EarlierAt(YgEf(set_clock k s0)head cut bs pl rows n bo arr tx log buf address msg fence first lo M Root EarlierAt(YgEm input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo Decl M B0 Sys Path TimeSys U P Journal After EarlierAt(YgEr input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo Decl M B0 Sys Path TimeSys U P EarlierAt Cache Next)))))). }
pose proof(YgBO start head lower cut M B0 Root U P Le(fun x Pr On Time=>proj1(proj2(EarlierAt x Pr On Time)))StepAt)as Transition.
exact Transition. }
intros cut Le EarlierAt.
assert(Go:forall d c,clock head<=c+d ->cut<=c ->meter_steps head c/\CacheAt c).
{ induction d as[|d IH]using N.peano_ind;intros c Span High.
- split.
+intros x y Prefix On Run Active Time.
pose proof(Yay _ _ _ _(Ycl head y(Qbq.prefix_next head x y Prefix On Run)));lia.
+intros x y en u Prefix On Run Active Time.
pose proof(Yay _ _ _ _(Ycl head y(Qbq.prefix_next head x y Prefix On Run)));lia.
- destruct(IH(c+1)ltac:(lia)ltac:(lia))as(Adv&Cache).
refine(MeterAt c ltac:(lia)_ Adv Cache).
intros x Prefix On Time;exact(EarlierAt x Prefix On ltac:(lia)). }
exact(YgBL head cut(YgBJ head Meter Aligned) (proj1(Go(clock head)cut ltac:(lia) (N.le_refl _)))).
Qed.
Theorem Yh63 lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped start ->base_addr start=n2w sourceBase ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (exists n,YAo 1 head=Some n/\n<=30000002) -> (forall ev,YF head ev ->YdK head ev) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n YG<=w2n bs -> (exists ws item,Yb0 head bs ws item/\Ya6 start ws) ->Yh61 lower ->YgE8 start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge Seed[Direct|Steps];[exact Direct|].
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
intros cut Le EarlierAt.
pose proof(Yh62 lower input ctxt s0 k sys Decl Equal M B0 Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge Seed Steps cut Le EarlierAt)as Past.
destruct(proj2(Steps cut Le EarlierAt)Past)as(Packet&Finish&Dispatch).
split;[|split].
2:{ intros a b At Done Run Time Origin Other Go Live.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
- exact(Finish a b At Done Run Eq Origin Other Go Live).
- exact(Yh5x cut a b EarlierAt Origin ltac:(lia)). }
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y(Qbq.prefix_next head x y Prefix On Eval)Active ltac:(lia))as(Sep&Buf&_);exact(conj Sep Buf). }
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(Yh5v(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC&pc&b&Pc&Fetch&Range&Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank|- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(YgDH input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(Yh5c input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(Yh5Y(dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank|- *.
exact(Yh5Z input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia)Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No&pc&b&Pc&Fetch&NE&NS&Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_&Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(YrF x(dec_clock x)Bound eq_refl))_ Bad).
- intros a b op At Fetch Run Time Origin Live No A D B C Self.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
2:{ destruct(Yh5x cut a b EarlierAt Origin ltac:(lia))as(Ix&Warm).
split;intros;assumption. }
pose proof Origin as(pre&next&Prefix&On&_&_&Frame&_&_&Strict).
destruct(YrF pre a(Past pre Prefix On ltac:(lia))Frame)as(Copy&_&Safe).
assert(Not60:w2n op<>60)by(intro H;exact(C H Copy)).
assert(Classify:YgE5 a(w2n op) ->List.In(w2n op)Yh5s).
{ intros[W|(_&Bad)];[exact(Yh5t _ W A B Not60 D)|exfalso;exact(Safe _ Bad)]. }
destruct(classical_dec(160<=w2n op<=164/\log_ready a bs tx msg fence first))as[(Range&Ready)|Other].
{ destruct(YgD8 start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b op M B0 U P Root Le EarlierAt Past At Fetch Run Time Origin Live Range Ready)as(I&W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Eq Origin Live No A D B Not60 Self(fun Range Ready=>Other(conj Range Ready)))as(I&W).
split;[intros Ar H J K L R;exact(I Ar H J K L(Classify R))|intros Ix Ar H J K L R;exact(W Ix Ar H J K L(Classify R))].
Qed.
End JointSteps.
End Qbrn.
Module Qbro.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QDp QEg QoP Qas QYJ Qbq Qa4 QaR QaH QJ QZ.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import QN Qab.
Local Opaque evaluate Yi guestAst.
Lemma layout_head_cache(start x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:FLOOKUP(globals x)Yeu=Some(ValWord kb) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YO2 start(Yj x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Key(ws&item&L&Work&_&Placed&_&Prefix&Gap&_)k K.
change(FLOOKUP(globals x)Yeu=Some(ValWord k))in K;rewrite Key in K;injection K as<-.
exists ws,item;split;[exact Work|split].
2:{ exact(YcT x(Yj x)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl Prefix). }
intros b len[(-> & ->)|Seg].
- destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&Slot&End&_).
pose proof(proj1 Prefix)as(hp&_&_&_&_&_& (_&Ptr) &_&Below&_).
unfold Yl in Ptr;rewrite Slot in Ptr;injection Ptr as ->;left;lia.
- destruct(Gap bs 80 b len(or_introl(conj eq_refl eq_refl))Seg);[now right|now left].
Qed.
End Qbro.
Module Qbrp.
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
Import QZ QT Qag QU QSA Qf6 QJO Qck QaF QbK Qao QaG QaU QQ Qbd Qaz Qbm Qcn QJ Qab QgH QN QKi QbFX Qap Qa3 Qf3 Qc2 QfN.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
  Lemma Yh64 {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->empty_word x ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur(empty&Empty)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycn _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl x ev 64)as[reg]eqn:R;destruct(Yl x ev 192)as[spill]eqn:S;destruct(Yl x ev 184)as[spent]eqn:P.
pose proof(Ye4 x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Ye4 x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybn;rewrite R,S.
exact(YayQ x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Lemma Yh65 {F} (op:N) (Kind:List.In op YfZK)main(start a out:state 64 F)ev rec:Ya7 a ev rec ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->let Q:=fun y:state 64 F=>spendable y ev<=spendable a ev/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Yvs op))h ->Yj h=Yj a ->evaluate(Yh(Yvs op),h)=(r,y) ->Yah r ->spendable y ev<=spendable a ev) ->evaluate(Yz,a)=(None,out) ->YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\spendable out ev<=spendable a ev.
Proof.
intros Live Site Fetch M Fe Gap Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[unfold spendable,Ybn,Yl;now rewrite(f_equal(@memory 64 _)SF:memory y=memory x)|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yvs op))h ->Yj h=Yj a ->evaluate(Yh(Yvs op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvs op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvs op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en z op _ _ ret(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en z op _ _ exn(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&Cz&_);exact(conj Ez(conj Cz Wz)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ez|].
split;[rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Cz|].
change(spendable(Yj out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _(Yh64 entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec)Qz).
Qed.
End Qbrp.
Module Qbrq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QbSX QlR Qep QZ Qgz Qhw Qem Qc5 Qaa Qao QbN QaG Qbz QoS QN Qjs Qa3 Qf3 Qio.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
  Theorem launch_credit {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:nested_frames origin stack((ev,rec)::tail) ->YaH s ev rec tail ->YF t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->YH child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->kind<>n2w 0 ->Yjk t fresh ev rec kind msg ->YdK t ev ->YdK t child ->Yei s t ev rec ->Ygv s ev rec=1 ->spendable t ev+spendable t child+2<=spendable s ev ->YDz s base n ->YCo t base/\exists next,Ye5 t next/\next<=n.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Frame Room Below NZ Link Parent Child Obs On Drop(Input&e&r&A&C&Al&Ch&Kind).
unfold YF in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as<-;rewrite Rs in C;injection C as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
split.
- destruct(YgBa s t base ev rec Gap Ch Kind Obs)as(Old&Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _(proj1(proj2 Link))Parent Old).
unfold Yl;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:YWN tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaL _ _ _ Old)as(G&_);exact(YbUT parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yg1 t tail=Yg1 s tail).
{ apply(Y6W s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yqt s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yg1 s((ev,rec)::tail)).
{ apply(YE6 s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
exists(Yg1 t((child,fresh)::(ev,rec)::tail));split.
+exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
+rewrite N.
change(spendable t child+1+Ygv t child fresh+ (spendable t ev+1+Ygv t ev rec+Yg1 t tail)<=spendable s ev+1+Ygv s ev rec+Yg1 s tail).
assert(Bit:forall f q,Ygv t f q<=1)by(intros;unfold Ygv;destruct(_&&_)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
Qed.
End Qbrq.
Module Qbrr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSX QlR Qbrq Qep QbSf QcI Qgz QbW Qem Qc5 QaF Qcp FrameIterationWork Qa4 Qao QbT Qam QbN QaG QbE QaR QQ QbM Qbz Qb6 Qbd Qac Qaz QlQ QJ Qab QVQ QN QG Qap Qf3 Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Definition Yms {F}(s t:state 64 F)ev rec:Prop:=Yei s t ev rec/\YdK t ev/\ ((YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev) \/exists child fresh kind msg,YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\ YH child/\w2n fresh+104<=w2n child/\w2n child+280<=w2n rec/\ kind<>n2w 0/\Yjk t fresh ev rec kind msg/\YdK t child/\ spendable t ev+spendable t child+2<=spendable s ev).
Lemma Yh66 {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yb9 s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YbZ start s ->YZ s ->YDz s base credit ->credit<=30000002 ->source_work YE YR(dec_clock s)=Some j ->~YbH(dec_clock s)t j ->eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yae s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaH s ev rec tail ->YaC s ev rec ->YdK s ev ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->Yms en u ev rec) ->YCo t base/\YFZ s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfe s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Ykn _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YlZ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdK s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybj(YaX(dec_clock s))pc)in*.
pose proof(Ykn _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
assert(Result:Yms s t ev rec).
{ change(Yms en(Yj t)ev rec);rewrite End.
exact(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call). }
destruct(YDb(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&msg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
- split.
+exact(YgBb s t base credit ev rec Meter E R Gap Obs Et Rt(or_intror Len)).
+intros _ _ _ _ _;exact(YgCC s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)Pay(proj1 Meter)).
- destruct(launch_credit s t ev rec tail root stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Meter)as(Align&Next).
split;[exact Align|intros _ _ _ _ _;exact Next].
Qed.
End Qbrr.
Module Qbrs.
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
Import Q4B Qbrp Qbrr QT QU Qd5 Qf6 Qgz Qub Qem QaF Qaa QbK Qao QaG Qfo QQ Qbd Qaz QJ Qab Qa9B QgH QN QKi Qap Qf3 QfN.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma Yh67 op:List.In op[240;241;242;244;245;250] ->exists n,Yge(n2w op)dispatcher=Some(n,Some(handler_leaf(Y03 op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;reflexivity. Qed.
Definition Yr1 {F}(a z:state 64 F)ev rec:Prop:=YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word z/\Yei a z ev rec/\YdK z ev/\spendable z ev<=spendable a ev.
Theorem Yh68 {F} op main(start a out:state 64 F)ev rec:List.In op[240;241;242;244;245;250] ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->Yms a y ev rec) -> (forall h y exn,reached main start(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Yr1 a y ev rec) ->evaluate(Yz,a)=(None,out) ->Yms a out ev rec.
Proof.
intros Kind Site Fetch M Fe Gap Success Failed Call.
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN0 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNr op Valid))as Fn.
destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(YAR main start en z op _ _ rv(Yh67 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(Yms a(Yj z)ev rec);rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(YAQ main start en z op _ _ exn(Yh67 op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Bad:Yr1 a z ev rec)by(change(Yr1 a(Yj z)ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval)).
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
change(Yms a(Yj out)ev rec);rewrite End.
pose proof(proj1(proj2 Fe))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split.
+intros p Hit;rewrite<- (Obs p Hit);apply Words;split;[|exact(proj2 Hit)].
intros i I;apply YUS;[exact(Ydz6 ev rec p Gap(proj1 Hit))|lia|cbn[List.In]in I;lia].
+split.
*refine(YsK z u ev Len _);apply Words.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia.
*left;change(YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\spendable u ev<=spendable a ev).
unfold YF;rewrite !Keys by(cbn;auto).
exact(conj Ez(conj Cz(N.le_trans _ _ _(Yh64 entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec)Pay))).
Qed.
End Qbrs.
Module Qbrt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlR Qbrs Qbrr Qep QcI QT QbW Qem QaF Qcp FrameIterationWork Qa4 QbT Qam QbN Qfo QbE QaR QQ QbM Qbz Qbd Qac Qaz QJ Qab QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Theorem Yh69 {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yb9 s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YbZ start s ->YZ s ->YDz s base credit ->credit<=30000002 ->source_work YE YR(dec_clock s)=Some j ->~YbH(dec_clock s)t j ->eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) ->List.In(w2n b)[240;241;242;244;245;250] -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yae s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaH s ev rec tail ->YaC s ev rec ->YdK s ev ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->forall h y r,reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->evaluate(Yh(Yax(w2n b)),h)=(r,y) ->clock t<=clock y ->match r with|Some(panSem.Return _) =>Yms en y ev rec|Some(Exception tag _) =>tag=strlit "EvmErr" ->Yr1 en y ev rec|_=>True end) ->YCo t base/\YFZ s t credit.
Proof.
intros M At On Run Bank Arena Meter Limit Work NC Pc Fetch Kind Rule.
refine(Yh66 start s t base credit j pc b M At On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
specialize(Rule en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call).
refine(Yh68(w2n b)Yz en en u ev rec Kind(reached_root _ _)Fe(path_mapped _ _ _ _ M Caller)Fr Gap _ _ Call).
- intros h y r Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Reach Call Eval))).
- intros h y exn Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Reach Call Eval))eq_refl).
Qed.
End Qbrt.
Module Qbru.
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
Import QtO QLz QzC Qas QU Qod Qem QbM Qbd QjI QVg Qlz Q73 QgL QFG Qbh3 Qm2 QbgK QZ QT Qky Qan Qaa Qah QqO Qgo QaU QsY QdH QdD QQ Qw1 Qa9 Qbz Qac Qai QJ QY QN Qkl QG QLm QdJ Qab.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem Yh6A input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_selfbalance)h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yb8 h tx ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev aa ak ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->rj_inv h ev rec tail l bs tx msg fence first h ->Yex h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (YcG bs target \/Ycj h bs tx msg fence first target) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YdK h ev ->rj_inv h ev rec tail l bs tx msg fence first t/\Yik h t ev rec.
Proof.
intros D start main Sys AtH Time Order Fields Linked N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys AtH)as Root.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Live0:Yid h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YsC,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as<- <-;split;[apply(Yue h mid h root stack ev rec tail l bs tx msg fence first YsC 2 _ eq_refl Ms N Live Fee)|apply(YEA YsC h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee)];destruct o;exact Good||contradiction. }
pose proof(Yue h mid h root stack ev rec tail l bs tx msg fence first YsC 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(YEA YsC h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(YrN YsC h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YI _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yl mid ev 112=Word cm).
{ unfold Yl;rewrite(YfZG h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184/\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yl mid cm 32=Word target).
{ unfold Yl;rewrite(YfZG h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yo ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YGy]balance_tail)in*.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YGy])as[vs|]eqn:Args in Run;[|injection Run as<- <-;contradiction].
pose proof(YfZH mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY|+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with|-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YGy](Yh guestFn_get_account)(FEMPTY|+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY|+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(_&&_)%bool in Run;[|injection Run as<- <-;contradiction].
pose proof(YkI mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Yj0 mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya8 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
assert(LL:Ydh en bs pl rows n bo arr tx log builder msg fence first ev aa ak).
{ exact(proj2(Yhl mid en ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl(Ytm YsC h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Ms Fr(conj(proj1 IS)Linked)Fee Logic.I))). }
assert(Get:rj_inv h ev rec tail l bs tx msg fence first z/\ forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q).
{ destruct TK as[Sep|TK].
{ assert(Mode:Yem en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YpT en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo)|now left]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1(proj2 ISe))))Mode)as(Kp&Kb).
split.
- exact(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1 LL)Sponge target Kp Kb Ka Spen SpLo SpRec).
- intros addr0 QLo QHi;exact(Y5F input ctxt s0 k en z v addr0 sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Root GetAt)(proj1 LL)target Kp Ka Spen QHi QLo U P Body ltac:(lia)). }
pose proof(proj2 IS)as Ix0.
assert(Eq:Yj en=Yj mid)by reflexivity.
assert(FieldsE:Yb8 en tx).
{ apply(Yih h en tx Fields).
intros spec I;pose proof(YDe spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yub YsC h mid ev rec 2%nat None eq_refl Ms Fr(proj1(proj1(proj1 Live)))Fee Logic.I))).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:Yfm h en bs tx msg fence first).
{ apply(Yvp h mid en _ _ _ _ _ Eq).
apply(YgM7 YsC h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr(proj1 IS)Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(proj2 ISe)as Ix.
pose proof(YT1 h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlY en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Ygj1 input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys(reached_trans _ _ _ _ _ _ AtH GetAt)U P Time Sponge Order Ix Ka Kp Kb FieldsE Fr LL Spen ltac:(lia)Body)as(Iz&LinkedZ&_&Protected&Pass&Marks&Words).
pose proof(Ygla en z h root stack ev rec tail l bs tx msg fence first sp N Ien Spen SpLo SpRec Protected Pass Words)as Jz.
exact(conj Jz(proj1(Protected sp Spen))). }
destruct Get as(Lz&High).
assert(Z:Yik h z ev rec).
{ apply(YqF h en z ev rec(YnH h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold Yl.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply Yo;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
apply High;rewrite O;lia. }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as<- <-.
split.
{ eapply(Yj0 fin _ h root stack ev rec tail l bs tx msg fence first N);[reflexivity|].
apply(Yue last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 _ eq_refl(YI _ _ _ _ Body Mm)N(Yj0 z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction. }
refine(YnH h fin _ ev rec eq_refl _).
pose proof(YnH h z last ev rec eq_refl Z)as Last.
apply(YHr h last fin ev rec Last).
apply(YEA balance_tail last fin ev rec 3 o selfbalance_tail_checked(YI _ _ _ _ Body Mm)Fr Gap(proj1 Last)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good||contradiction.
- injection Run as<- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yis(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End Qbru.
Module Qbrv.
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
Import Qzq Qgx QLz QXW Qas QT Qky Ql9 Qan Qem QaF QqO QbT8 QaU Qxf QsY QQ QbM Qbz Qbd Qac Qai QJ QY QN QG Qf3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import Qx3 Qbru QgL Qm2 Q73 QdJ Qa9 QdH QdD QZ Qab.
Theorem Yh6B input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yb8 s tx ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (YcG bs target \/Ycj s bs tx msg fence first target) ->rj_inv s ev rec tail l bs tx msg fence first s ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YdK s ev ->YdO s t ev rec/\YdK t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys SiteS TimeSys Order Fields Links N Lim Ptr Tgt Key Live IS Sponge U P Fetch Run Low Al.
pose proof(reached_trans _ _ _ _ _ _ Sys SiteS)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Fn:FLOOKUP Yi YgEB=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YPQ _ _ s t _ _ _ QbT8.Yai0 Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 71))))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 71))=(r,z) ->Yah r ->YdO s z ev rec/\Yik s z ev rec).
{ intros z r Step Good.
refine(YzY(YaY s(n2w 71))z _ _ _(fun x=>YdO s x ev rec/\Yik s x ev rec)r QbT8.Yai0 QbT8.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq(B&C);exact(conj(Ysj s x y ev rec Eq B)(YnH s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh&Ch&_).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:Yex h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(YkI s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
assert(K:YcG bs target \/Ycj h bs tx msg fence first target).
{ destruct Key as[A|A];[now left|right].
refine(YT1 s h bs tx msg fence first target _ A).
apply(Yvp s s h _ _ _ _ _ eq_refl);intros owns H;exists owns;auto. }
assert(F:Yb8 h tx).
{ apply(Yih s h tx Fields);intros;reflexivity. }
pose proof(proj2(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl(conj(proj1 IS)Links)))as L.
destruct(Yh6A input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak D Sys(reached_trans _ _ _ _ _ _ SiteS Hit)TimeSys Order F L N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al)as((X&_&Obs) &Meter).
exact(conj(conj(proj1 X)Obs)Meter). }
split;[exact(Y7U s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_&L) &B).
exact(conj L B).
Qed.
End Qbrv.
Module Qbrw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlR Qnd Qgx Qep QcI Qas QZ Qky Qgz Qan Qem QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qcm Qbq QaR QQ QbM QaH Qbz Qb6 Qbd Qai Qaz QJ Qab QY QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import QmK Qbrv Qpq Qbrn QgL Q73 Qm2 Qzy Qos QdJ.
Section Boundary.
Context(start head:state 64 HostMemory.HostMemory) (cut:N) (bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Definition Yh6C(x:state 64 HostMemory.HostMemory):Prop:=Yb8 x tx/\ forall ev,YF x ev ->exists cm target,Yl x ev 112=panSem.Word cm/\Yl x cm 32=panSem.Word target/\ (YcG bs target \/Ycj x bs tx msg fence first target) /\ (cm=msg \/w2n ev+280<=w2n(cm+n2w 32)%w).
Definition Yh6D:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEo(dec_clock x)y j bs tx -> (forall pc,eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq<>Some(ValWord(n2w 71))) \/YbH(dec_clock x)y j ->YCo y base/\YFZ x y credit.
Theorem Yh6E input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut+1<clock x ->Yh6C x) ->Yh6D ->Yh5y start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W&Bad)];[apply Other;now right|].
destruct(classical_dec(eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 71))))as[F71|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as<-;exact No. }
rewrite Fetch in F71;rename F71 into Code.
pose proof(Ycl head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Path Loop)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full&C) &_) &_&Joint).
destruct(Targets x Prefix On ltac:(lia))as(Fields&TargetsX).
refine(YgEO start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Yj0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(YpP bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame Joint)as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(TargetsX ev(proj1(proj1 Live)))as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcG bs target \/Ycj en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YT1 x en bs tx msg fence first target _ A).
apply(Yvp x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
assert(F:Yb8 en tx).
{ apply(Yih x en tx Fields);intros;unfold Yl;now rewrite Mem. }
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
rewrite Equal in Caller,M,Sys,U,P.
pose proof(YfP input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
pose proof(eq_trans Fe Code)as Fee.
exact(Yh6B input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold Yl;rewrite Mem;exact Ptr)ltac:(unfold Yl;rewrite Mem;exact Tgt)Key(conj Xa(conj Ca(fun _ _=>eq_refl))) (conj St Ix)Sponge U P Fee Call ltac:(lia)ltac:(change(YdK(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End Boundary.
End Qbrw.
Module Qbrx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qgx Qas Qgz Qan Qem FrameIterationWork Qa4 Qbq QaR QQ QbM QaH Qbz Qb6 Qbd Qai QJ Qab QN QG.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import Qbrn.
Import Qbrw QeQ QoP.
Section Funding.
Context(start head:state 64 HostMemory.HostMemory) (bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=YBa start head bs pl rows n bo arr tx log buf address msg fence first lo.
Definition Yh6F(Extra:state 64 HostMemory.HostMemory->Prop)cut:Prop:=forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->cut<clock z ->Extra z/\Yh6C bs tx msg fence first z/\ YO2 start(Yj z)bs pl rows n bo arr tx log builder msg fence first.
Definition Yh6G(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->Earlier cut ->Yrc head cut ->Yh6F Extra cut/\ (Yh6F Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh6D start head prev bs tx) /\ Yh5w start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ Yh5u bs pl rows n bo arr tx log builder msg fence first head cut).
Theorem Yh6H Extra lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yh6G Extra lower ->Yh60 start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Steps cut Le Before.
split.
- intro Meter.
assert(Older:Earlier(cut+1)).
{ intros z Pr On High;exact(Before z Pr On ltac:(lia)). }
destruct(Steps(cut+1)ltac:(lia)Older Meter)as(Heads&Next).
split.
+left;intros x y en u Pr On Run Active Time Site Fetch Call Later.
destruct(Yfe x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
exact(proj2(proj2(Heads x Pr On ltac:(lia)))).
+exact(Yh6E start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge U P Le Before(fun z Pr On High=>proj1(proj2(Heads z Pr On High))) (proj1(Next Heads)cut eq_refl Le)).
- intro Meter;destruct(Steps cut Le Before Meter)as(Heads&Next).
exact(proj2(Next Heads)).
Qed.
End Funding.
End Qbrx.
Module Qbry.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QlR Qep Qem QaG Qao Qow QDy Qub Qgz QZ.
Open Scope N_scope.
Import QbSX Qc5.
Theorem Yh6I {F}(s t:state 64 F)base credit ev rec parent prev kind msg:YDz s base credit ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent prev kind msg ->kind<>n2w 0 ->YF t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->Yei s t parent prev ->Yl t parent 32=Yl s parent 32 ->YCo t base.
Proof.
intros(_&e&r&A&C&Al&Ch&Kind)E R(Parent&Prev&Tag&_)Nonzero At Rt Keep Same.
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
assert(P0:Yl s rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Parent).
destruct Ch as[|rec ev p v _ _ _ Gap _ P V L Tail].
- rewrite Kind in Tag;injection Tag as Eq;exfalso;apply Nonzero;symmetry;exact Eq.
- rewrite P0 in P;injection P as<-;rewrite Prev in V;injection V as<-.
exists parent,prev;split;[exact At|split;[exact Rt|split]].
+exact(YsK s t parent L Same).
+exact(YgBa s t base parent prev Gap Tail Kind Keep).
Qed.
End Qbry.
Module Qbrz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgz Qhw Qaa QbN QaG Qbz QoS QN Qjs Qa3 Qf3 Qio.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import Qbry QlR Qep QZ Qc5 Qvy.
  Theorem Yh6J {F}(s t:state 64 F)child top ev rec tail origin stack base n:nested_frames origin stack((ev,rec)::tail) ->YaH s child top((ev,rec)::tail) ->YDz s base n ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yei s t ev rec ->Yl t ev 32=Yl s ev 32 ->spendable t ev<=spendable s ev+spendable s child ->YCo t base/\YFZ s t n.
Proof.
intros Nest(Es&Rs&Stack)Meter Et Rt Obs Len Drop.
assert(Links:exists kind msg,Yjk s top ev rec kind msg/\kind<>n2w 0/\ spill_chain s ev rec((ev,rec)::tail)).
{ inversion Stack;subst.
match goal with H:spill_chain s ?p ?r((ev,rec)::tail) |- _=>destruct(Qvy.spill_head s p r _ H)as(rest&E);injection E as A B C;subst end.
do 2 eexists;split;[eassumption|split;assumption]. }
destruct Links as(kind&msg&Link&Nonzero&Spill).
split;[exact(Yh6I s t base n child top ev rec kind msg Meter Es Rs Link Nonzero Et Rt Obs Len)|].
intros _ _ _ _ _.
destruct(YaL _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YWN tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaL _ _ _ Old)as(G&_);exact(YbUT parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Yg1 t tail=Yg1 s tail).
{ apply(Y6W s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yqt s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Yg1 s((child,top)::(ev,rec)::tail)).
{ apply(YE6 s);[exact(proj1 Meter)|exists child,top,((child,top)::(ev,rec)::tail);auto 8]. }
assert(P:Ye5 t(Yg1 t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(Yg1 t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+Ygv t ev rec+Yg1 t tail<=spendable s child+1+Ygv s child top+(spendable s ev+1+Ygv s ev rec+Yg1 s tail)).
assert(Bit:Ygv t ev rec<=1)by(unfold Ygv;destruct(_&&_)%bool;lia).
lia.
Qed.
End Qbrz.
Module Qbs0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgz Qaa QbN QaG Qbz QN Qa3 Qf3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import QlR Qep QZ.
Import Qbrz Qui QcI Qao Qad Qub.
Lemma Yh6K {F}(start s en t:state 64 F)child top ev rec tail base n:YbZ start s ->YaH s child top((ev,rec)::tail) ->YDz s base n ->YkR s en ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yei en t ev rec ->Yl t ev 32=Yl en ev 32 ->spendable t ev<=spendable en ev+spendable en child ->YCo t base/\YFZ s t n.
Proof.
intros(c&r&frames&root&stack&Live&Nest&Ch&_)Current Meter(High&_)Et Rt Watch Len Paid.
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(Ymx s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(proj1(YaL _ _ _ Nest)))as Child.
pose proof(proj1 Child)as Start.
inversion Nest;subst.
match goal with Old:nested_frames _ _((ev,rec)::tail) |- _=>pose proof Old as Parents end.
destruct(YaL _ _ _ Parents)as((Parent&Gap&_) &_).
pose proof(proj1 Parent)as Lo;pose proof(proj1(proj2 Parent))as Hi.
change scratchEnd with 2965299200 in Hi.
change(w2n Yy)with scratchStart in High.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:forall p,YH p ->forall i,i<=192 ->Yl en p i=Yl s p i).
{ intros p(A&B&_)i I;change scratchEnd with 2965299200 in B.
unfold Yl;apply High;rewrite Yo by lia;lia. }
assert(Spend:forall p,YH p ->spendable en p=spendable s p).
{ intros p Fp;unfold spendable,Ybn;rewrite(Cells p Fp 64 ltac:(lia)),(Cells p Fp 192 ltac:(lia));reflexivity. }
refine(Yh6J s t _ _ _ _ _ _ _ base n Parents Current Meter Et Rt _ _ _).
- intros a(Obs&Diff);rewrite(Watch a(conj Obs Diff));apply High.
destruct Obs as[(i&I& ->)|Above];[rewrite Yo by lia|];lia.
- rewrite Len;apply Cells;[exact Parent|lia].
- rewrite(Spend ev Parent),(Spend _ Child)in Paid;exact Paid.
Qed.
End Qbs0.
Module Qbs1.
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
Import QbgZ Qbbn Qb2 QZ Qgj Qag Qf6 Qhy Qgz Qub Qaa QbK QaG QQ Qb5 Qcn Qab QN QfN QaA Qao Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbgb Qa3 Qf3 Qbm QJO Qc2 QU QT.
Lemma Yh6L {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->empty_word x ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur(empty&Empty)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycn _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl x ev 64)as[reg]eqn:R;destruct(Yl x ev 192)as[spill]eqn:S;destruct(Yl x ev 184)as[spent]eqn:P.
pose proof(Ye4 x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Ye4 x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybn;rewrite R,S.
exact(YayQ x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Lemma Yh6M(s t:S)p r:mapped s ->Ya7 t p r ->YH p ->w2n r+104<=w2n p ->evaluate(YxM,s)=(None,t) ->Yl t p 32=Yl s p 32/\spendable t p<=spendable s p.
Proof.
intros Ms(Ev&Cur& (ew&Empty) &_)Fr Gap Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yays _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en p)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
split.
- destruct(YoY en u p r err rv[]eq_refl Ms E A C Fr Gap eq_refl Body)as(_&High).
unfold Yl;apply High;split.
+intros i I Eq;apply YdC in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in*;lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_).
change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Yh6L en u p r err rv Ms Fr Gap A C E eq_refl Body).
Qed.
Import Qbs0 Qui QcI Qep QlR QbN.
Theorem Yh6N(start s en z t:S)child top p r tail base n bs tx msg fence first:YbZ start s ->YaH s child top((p,r)::tail) ->YDz s base n ->YkR s en ->w2n msg+176<=scratchStart ->mapped z ->Ycr t -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(YxM,h)=(None,u) /\Yj t=Yj u) ->YJv en z p r bs tx msg fence first ->Yl z p 32=Yl en p 32 ->spendable z p<=spendable en p+spendable en child ->YCo t base/\YFZ s t n.
Proof.
intros Bank Current Meter Protection Low M St End Exit Len Paid.
destruct(Ygk0 en z t p r bs tx msg fence first Low M St End Exit)as((Live&Obs&_) &_).
pose proof Live as(A&C&_).
assert(Tail:Yl t p 32=Yl z p 32/\spendable t p<=spendable z p).
{ change(Yl(Yj t)p 32=Yl(Yj z)p 32/\ spendable(Yj t)p<=spendable(Yj z)p).
destruct End as[Eq|(h&u&H&Run&U)];[rewrite Eq;split;reflexivity|].
destruct St as(v&b&Fr&_&Gap&V&B&_);unfold YF in V,A.
rewrite A in V;injection V as<-;rewrite C in B;injection B as<-.
assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(L:Ya7 u p r)by(change(Ya7(Yj u)p r);now rewrite<-U).
rewrite U,<-H;exact(Yh6M h u p r Mh L Fr Gap Run). }
exact(Yh6K start s en t child top p r tail base n Bank Current Meter Protection A C Obs(eq_trans(proj1 Tail)Len)(N.le_trans _ _ _(proj2 Tail)Paid)).
Qed.
End Qbs1.
Module Qbs2.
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
Import QlR Qbs1 QbY1 QnK Qep QzT Qui Qbgb QXd QcI QZ Qgj Qe0 Qcu QlE Qcp FrameIterationWork Qa4 QaE QaR QQ Qbz Qb5 QJ Qab QN Qf3.
Import QfK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem Yh6O(x y:S)base credit j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YbZ start x ->YbZ start y ->YDz x base credit ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->YbH(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkR x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YJv en z p r bs tx msg fence first/\Yl z p 32=Yl en p 32/\ spendable z p<=spendable en p+spendable en child) ->YCo y base/\YFZ x y credit.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Next Meter Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpB x mid en(Ynr x mid Eq) (YpB mid ep en Prot(Ynr ep en Same)))as Protection.
destruct(Y0H start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(St:Ycr y).
{ destruct Next as(c&d&rest&rt&st&V&Nest&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exists c,d;exact(conj Fr(conj(YcS y c d V)(conj Gap(proj1 V)))). }
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_introl(ex_intro _ rv eq_refl)))as(Exit&Len&Pay).
exact(Yh6N start x en z y child rec p r tail base credit bs tx msg fence first Bank(proj1 Parent)Meter Protection Small(YI _ _ _ _ Call Me)St(or_introl(eq_trans End Back))Exit Len Pay).
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_intror(ex_intro _ exn eq_refl)))as(Exit&Len&Pay).
refine(Yh6N start x en z y child rec p r tail base credit bs tx msg fence first Bank(proj1 Parent)Meter Protection Small(YI _ _ _ _ Call Me)St _ Exit Len Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qbs2.
Module Qbs3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSX QlR Qep QbSf QcI Qas Qgz QbW Qem QaF Qcp FrameIterationWork Qa4 QbT Qam QbN QaG Qbq QaR QQ QbM QaH Qbz Qb6 Qbd Qac Qaz QlQ QJ Qab QVQ QN QG Qap Qf3 Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import QbE QbZd QdZ Qaa Qub Qao.
Lemma Yh6P {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yb9 s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YbZ start s ->YZ s ->YDz s base credit ->credit<=30000002 ->source_work YE YR(dec_clock s)=Some j ->~YbH(dec_clock s)t j ->eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yae s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaH s ev rec tail ->YaC s ev rec ->YdK s ev ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->en=Ybj(YaX(dec_clock s))pc -> (YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\ spendable u ev<=spendable en ev) /\ (forall watch,YMf ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Ye9 ev rec watch ->memory u watch=memory en watch)) ->YCo t base/\YFZ s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfe s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Ykn _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YlZ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdK s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybj(YaX(dec_clock s))pc)in*.
pose proof(Ykn _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call eq_refl)as((Eu&Ru&Pay) &Watch).
assert(Et:YF t ev)by(unfold YF;now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Live))as(e&r&V&K&_&Low&_).
rewrite R in K;injection K as<-;exact Low. }
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:Yei s t ev rec).
{ intros a(A&D);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
assert(Band:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct A as[(i&I& ->)|Hi];[rewrite Yo by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;rewrite Yo in Band by lia;lia. }
split.
- refine(YgBb s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(YsK s t ev Aligned);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yo;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia]];intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !Yo in Eq by lia;lia.
- intros _ _ _ _ _.
destruct(YDb(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCC s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Qbs3.
Module Qbs4.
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
Import Q4B QbNE QT QU QaF Qao QaU QQ Qbd Qaz Qcn QJ Qab Qaj QgH QN QKi Qap Qau Qf6 Qfs QfN QaG QZ QJO Qbm Qa3 Qf3 Qc2.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,Yge(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yh6Q {F}(x z:state 64 F)ev rec err rv:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ya7 x ev rec ->Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap(Ev&Cur& (empty&Empty) &_)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Ycn _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yl x ev 64)as[reg]eqn:R;destruct(Yl x ev 192)as[spill]eqn:S;destruct(Yl x ev 184)as[spent]eqn:P.
pose proof(Ye4 x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Ye4 x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybn;rewrite R,S.
exact(YayQ x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.
Lemma Yh6R {F} main(start a out:state 64 F)ev rec:reached main start Yz a ->eval a Yaq=Some(ValWord(n2w 85)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached main start(Yh guestFn_op_sstore)h ->Yj h=Yj a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->Ya7 y ev rec/\spendable y ev<=spendable h ev) ->evaluate(Yz,a)=(None,out) ->YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\ spendable out ev<=spendable a ev.
Proof.
intros Site Fetch M Fe Gap Body Call.
set(en_d:=YaY a(n2w 85)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yj y=Yj x ->Ya7 x ev rec/\spendable x ev<=spendable a ev ->Ya7 y ev rec/\spendable y ev<=spendable a ev).
{ intros x y SF(St&Mem);split;[exact(YiI x y ev rec(f_equal(@Yx _)SF)St)|].
unfold spendable,Ybn,Yl;now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->Ya7 z ev rec/\spendable z ev<=spendable a ev).
2:{ destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as((V&R&_) &B);exact(conj V(conj R B)).
- destruct(Transfer z _ Run eq_refl)as(Stack&Az).
pose proof(YI _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Stack as(Ev&Cur&Empty&_).
destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Empty Ev Cur Fe Gap Arg Act)as(Keys&_).
split;[unfold YF;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ev|].
split;[rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Cur|].
change(spendable(Yj out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _(Yh6Q entry u ev rec err v Mz Fe Gap Stack Arg Act)Az). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);change(Ya7 y ev rec/\spendable y ev<=spendable(Yj en_d)ev);rewrite<-Eq;exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);change(Ya7 y ev rec/\spendable y ev<=spendable(Yj en_d)ev);rewrite<-Eq;exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End Qbs4.
Module Qbs5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QDD Qao Qb9 QgY QaU QVd QQ QJ QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QzC QU Qa3 Qem Q4c QJq Qa9M Qf3 QZ QaG QbL QdK QfP QbM QzB Qab.
Import SourceSemantics.
Import list.
Lemma Yh6S {F}(s:state 64 F)f xs p ls rt:code s=Yi ->(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->QJ.entry_call s f xs p ls rt ->exists amount,Ya(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names(vs&Args&L&Tick).
assert(Fn:exists b,FLOOKUP Yi f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(Yh guestFn_credit_state_gas_refund)|exists(Yh guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:K in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in K as(_&K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _[]_|- _=>inversion H;subst end.
match goal with H:_=shape_of ?arg|- _=>destruct(YfD arg(eq_sym H))as[w ->];exists w;reflexivity end.
Qed.
Lemma Yh6T {F}(x z:state 64 F)ev f args p ls rt r:mapped x ->YH ev ->YF x ev -> (f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Kind En Run Flow.
pose proof(proj1 M)as C.
destruct(Yh6S x f args p ls rt C Kind En)as(w&A).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yl en ev 64)as[reg]eqn:R;destruct(Yl en ev 72)as[bank]eqn:B;destruct(Yl en ev 192)as[spill]eqn:S.
pose proof(YaMf en ev M Fr)as Dom.
destruct Kind as[->| ->].
+assert(Q:YeZ(strlit "credit_state_gas_refund")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Q En Run Flow)as(v& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YfXq)as ->.
exact(Yayc en z ev reg bank spill w v C Ev A Dom(conj R(conj B S))Run).
+pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QVd.charge_lookup)as ->.
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
*exact(YbOS en z ev reg bank spill w ret C Ev A Dom(conj R(conj B S))Run).
*change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(YbOe en z _ C Run)as Eq.
unfold spendable,Ybn,Yl;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
Qed.
Import Qcn QbI8 Qaq SiteTracker.
Lemma Yh6U {F}(x z:state 64 F)ev rec site f args p ls rt r:mapped x ->YH ev ->Ya7 x ev rec ->YdB(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->YN site f args ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Stack Name Here En Run Flow.
assert(Cases:(YAm f=true \/f=strlit "charge_gas") \/ (f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas")).
{ apply Ym0 in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left;left|left;right|left;left|right;left|right;right];reflexivity. }
destruct Cases as[[T| ->]|T].
- pose proof(proj2(YfJv site x ev rec(spendable x ev)M Fr site f args T Here x p ls rt r z(reached_root _ _) (conj Stack eq_refl)En Run Flow))as Eq;now rewrite Eq.
- exact(YffJ x z ev args p ls rt r M Fr(proj1 Stack)En Run Flow).
- exact(Yh6T x z ev f args p ls rt r M Fr(proj1 Stack)T En Run Flow).
Qed.
End Qbs5.
Module Qbs6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QbUs QbUu QbVN QbVO Qh1 QT Qao QaI Qb9 QaU Qbn QpN QQ QbM Qac QdK Qcn Qaq QJ Qab Qaj QfM QN SiteTracker.
Import QbUt QbaJ QEv Qaa Qbs5 QbI8 Qa3 Qf3 QZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma Yh6V {F}(h x z:state 64 F)ev q r watch:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YKp q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaZ r ->watch<>(ev+n2w 96)%w ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ymw(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qaj.Ymw Qab.Ymw];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygp _ NoCalls q Read x z r(Ydb _ _ _ _ C At)Run)as Eq.
unfold spendable,Ybn,Yl;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Ywn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.
Theorem Yh6W {F}(h t:state 64 F)ev rec r lower sp:YmG sp(globals h) ->mapped h ->YH ev -> (forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f YXB ->lreach opcode h site x ->YN site f args ->Ya7 x ev rec ->YmG sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya7 z ev rec/\memory z watch=memory x watch) ->Ya7 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Ya7 t ev rec/\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Write Init Run Good Time.
set(P:=fun x:state 64 F=>YmG sp(globals x) /\Ya7 x ev rec/\spendable x ev<=spendable h ev).
enough(P t)by exact(proj2 H).
refine(YEz opcode h P YKp YgIh M _ _ _ YgIi r t(conj Ptr(conj Init(N.le_refl _)))Run _).
- intros x y Mx Eq D B(Sx&St&Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(YiI x y ev rec Eq St)|unfold spendable,Ybn,Yl;now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L(Sx&Px&Old)Body Flow.
split;[rewrite(proj1(YgIj h x z ev q o(proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(YgJS h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px)|].
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply(Yh6V h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yo in E by lia;lia. }
rewrite(YO4 x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L(Sx&Px&Old)En Body Flow.
unfold P.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgIh in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(YiI x z ev rec Eq Px)|unfold spendable,Ybn,Yl;now rewrite(f_equal fst Eq:memory z=memory x)].
+split;[rewrite(proj1(Y0M x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow));exact Sx|].
split;[|exact(N.le_trans _ _ _(Yh6U x z ev rec site f args body ls rt o Mx Fr Px Gas Here En Body Flow)Old)].
exact(YgJR x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+apply Ym0 in W.
pose proof((proj1(List.forallb_forall _ _))YgIk f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(YgUI x z sp f args body ls rt v Mx W Sx En Body)|].
assert(Keep:forall i,i=64 \/i=192 ->Ya7 z ev rec/\Yl z ev i=Yl x ev i).
{ intros i I;destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
exact(Write(ev+n2w i)%w ltac:(lia)ltac:(lia)site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)). }
destruct(Keep 64 ltac:(auto))as(Stack&Reg);split;[exact Stack|].
rewrite(YO4 x z ev Reg(proj2(Keep 192 ltac:(auto))));exact Old.
- destruct r;exact Good||contradiction.
Qed.
End Qbs6.
Module Qbs7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbVN QbVP Qbs6 Qa3 Qf3 QbIP QZ QT Qw6 Qaa Qao QgY QaU QQ Qbb Qcn Qaq QJ QN SiteTracker Qay Qby.
Import QEv.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yh6X {F}(h t:state 64 F)ev rec r lower kb bs sp:YmG sp(globals h) ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YD bs)+52<=scratchStart -> (forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs))) -> (forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f YgJU ->lreach opcode h site x ->YN site f args ->Ya7 x ev rec ->YmG sp(globals x) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya7 z ev rec/\memory z watch=memory x watch) ->Ya7 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Ya7 t ev rec/\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Key Fit Room Sk Write Init Run Good Time.
refine(Yh6W h t ev rec r lower sp Ptr M Fr _ Init Run Good Time).
intros watch High Level site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(YD bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (YdV x z(w2n kb)32 \/YdV x z(w2n(YD bs))52) \/Ya7 z ev rec/\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(Yxk guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Ydb _ _ _ _(proj1 M)L)as C.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YJ2)as ->.
destruct(YLP(set_locals ls(dec_clock x))z v(YD bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write watch High Level site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(YgJQ x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yo;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yl;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qbs7.
Module Qbs8.
Import Qb9f Qno.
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
Import QbUv QEg Qjo QLN QbNO QgL Qbhk Qbhd Qhc QbZl QzC QbNN Qyu QbTy QzT QbhI QbhS QbhZ QbhT Qb3 Qui QbOH QbUW QbUX Qba0 QbVG QbUe QbO0 QFj QbNw QbFL Qro QbTz Qh1 Qas QZ QT Qag QYJ FirstDirectRows QSn Qw6 Qayw Qayv Qan Qvx QaF Qao QaG Qzy QgY QaE QaxN QdH QQ Qac Qai Qaf Qc4 QJ QaV QbX Qeh Qab Qaj QY QaxM QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QaG Qbs4 Qbs7 Qf3 Qbhl.
Theorem Yh6Y input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygm s tx ->Yb2 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Yr9 ev cm kb ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Ycj s bs tx msg fence first target ->Ya6 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Ylc pl bs msg cache ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Yh6R main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yci s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)as Created.
destruct(proj2(YlY h bs tx msg fence first target Created(Yd1 s h bs tx Eq Reads)))as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(BlockKey:Yhe h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q)))))).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
refine(Yh6X h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yaa _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(Ygmg h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfx7 x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))Fr Px Tables(Sk _ _(Yaa _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
destruct Tables as(Rx&_&Links).
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfYj(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yaa _ _ _ _ At))Order Call watch High).
- destruct(Ygmh h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YXA h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YN3 x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(Ygmd input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yrh x c ev rec eq_refl Px) (YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yio x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(Ygmf input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yio x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- assert(Ix:Yb2 x bs tx).
{ destruct(YNb h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIm h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache YpR u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Ch Gh Rh(Yd1 s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(Yd1 end0 x bs tx Close).
exact(proj2(Ygmv input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target YpR read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgnL input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YoP s h ws bs Eq Placed)Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
- destruct(Ygn3 input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Created PW(YoP s h ws bs Eq Placed)Loc(proj2(YgV s h tx msg Eq)Marks)Gh Rh(Yd1 s h bs tx Eq Reads)Eval End At Here)as((Gx&Rx&Ix&_) &Pre).
destruct(YS4 h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcX x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(Yci h c bs tx msg fence first target(Yfc h x c bs tx msg fence first(Pre(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)) (Ya4 x c bs tx msg fence first eq_refl))Created)as Kc.
exact(YgnH input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YDc c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Kc(Yd1 x c bs tx eq_refl Ix)Addr KeyArg Call Bound(YgHL x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)Fr(Yrh x c ev rec eq_refl Px)Sx BelowSp High).
Qed.
End Qbs8.
Module Qbs9.
Import Qb9f Qno QcY Qd1.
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
Import QbUv QEg Qjo QLN Qhc Qba1 QbZl Qba2 QzC QbNN Qyu QbTy QbZi QzT Qui Qba7 QbaI QbOH QbUW QbUX Qba0 QbUd QbVG QbUG QbUe QbO0 QbaM QFj QbNw QbFL Qro QbTz Qh1 Qas QZ QT Qag QYJ FirstDirectRows QSn Qw6 Qayw Qayv Qan Qvx QaF Qao QaG Qzy QgY QaE QaxN QdH QQ QtS Qn9 Qb9j Qac Qai Qaf Qc4 QJ QaV QbX Qeh Qab Qaj QY QaxM QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaG Qbs4 Qbs7 Qf3.
Theorem Yh6Z input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygm s tx ->Yb2 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Yr9 ev cm kb ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya6 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Ylc pl bs msg cache ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Yh6R main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(ArgsKeys:forall x,Yj x=Yj s ->Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yb2 x bs tx ->account_key_phase true x tx target/\Yfn x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YgUF x bs pl rows n bo arr tx log builder msg fence first target(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx) (proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(Yd1 s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
refine(Yh6X h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yaa _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgIQ h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfx7 x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))Fr Px Tables(Sk _ _(Yaa _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
destruct Tables as(Rx&_&Links).
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfYj(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yaa _ _ _ _ At))Order Call watch High).
- destruct(YgIR h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YXA h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YN3 x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgHK input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yrh x c ev rec eq_refl Px) (YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiX x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgTS input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiX x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- assert(Ix:Yb2 x bs tx).
{ destruct(YNb h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIm h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache YpR u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Ch Gh Rh(Yd1 s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(Yd1 end0 x bs tx Close).
exact(proj2(YgTo input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target YpR read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgTp input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YoP s h ws bs Eq Placed)Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
- destruct(YgUM input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Position PW(YoP s h ws bs Eq Placed)Loc(proj2(YgV s h tx msg Eq)Marks)Gh Rh(Yd1 s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix&_).
destruct(YS4 h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcX x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target/\Yfn c bs target).
{ pose proof(Yd1 x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YgUF c bs pl rows n bo arr tx log builder msg fence first target(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc) (proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase&Block).
destruct(YgTq input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YDc c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgHn h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgTx en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(destruct Position;[left;lia|now right])A K T(WidthLookup(WidthQuery(YgHL x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Fr(Yrh mid en ev rec Frame(KeepQuery ev rec Fr(Yrh x c ev rec eq_refl Px)))Update)as(St&Words).
split;[exact(Yrh fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qbs9.
Module QbsA.
Import Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlR Qnd Qgx Qep QcI Qas QZ Qgz Qan Qem QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qcm Qbq QaR QQ QbM QaH Qbz Qb6 Qbd Qai Qaz QJ Qab QY QN QG Qap Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import Qpq Qbrn QgL Q73 Qm2 Qos.
Import Qbrw Qbs3 QDp QbWT QzT Qui Qro QLN QbZl Qbs8 Qbhl Qbs9 QbaN QYJ Qaa Qao QzC Qd3 Qay QaE Qaw.
Section Boundary.
Context(start head:state 64 HostMemory.HostMemory) (cut:N) (bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Definition Yh6a(x:state 64 HostMemory.HostMemory):Prop:=Ygm x tx/\ (exists cell dir floor packet stop,Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ w2n log<=floor) /\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yeu=Some(ValWord kb) /\ storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.
Definition Yh6b:Prop:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->forall j,source_work YE YR(dec_clock x)=Some j ->YgEo(dec_clock x)y j bs tx -> (forall pc,eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq<>Some(ValWord(n2w 71))) \/YbH(dec_clock x)y j -> ( (forall pc,eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq<>Some(ValWord(n2w 85))) \/YbH(dec_clock x)y j) ->YCo y base/\YFZ x y credit.
Theorem Yh6c input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo(cut+1) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut+1<clock x ->Yh6C bs tx msg fence first x/\Yh6a x) ->Yh6b ->Yh6D start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W&Bad)];[apply Other;now right|].
destruct(classical_dec(eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(n2w 85))))as[F85|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as<-;exact No. }
rewrite Fetch in F85;rename F85 into Code.
pose proof(Ycl head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Path Loop)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfe x On)as(w&G&Pos&Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_&_&Joint).
destruct(Targets x Prefix On ltac:(lia))as((_&TargetsX) &Marks& (cell&dir&floor&packet&stop&Gx&Low) &kb&Kpl&KeyX&Layout).
refine(Yh6P start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call _.
destruct(YpP bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame Joint)as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E.
pose proof St as(E' &R' &_).
rewrite<-(f_equal(@globals 64 _)Frame:globals en=globals x)in E,R;unfold YF in E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(TargetsX ev(proj1(proj1 Live)))as(cm&target&Ptr&Tgt&TK&Place).
assert(Safe:Yr9 ev cm kb).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;change(w2n hp<=scratchStart)in Hi.
destruct Place as[->|High];unfold Yr9;[rewrite Yo by(pose proof(w2n_lt hp);lia)|];lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcG bs target \/Ycj en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YT1 x en bs tx msg fence first target _ A).
apply(Yvp x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Frame Gx)as Ge.
pose proof(proj2(YgV x en tx msg Frame)Marks)as Me.
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Frame Layout)as(ws&cache&items&Work0&PW&Placed&Location&Init&Sep&Rows).
assert(Align:Yid en ev rec).
{ change(Yid(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
rewrite<-(f_equal(@globals 64 _)Frame:globals en=globals x)in KeyX.
unfold Yl in Ptr,Tgt;rewrite<-Mem in Ptr,Tgt.
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
pose proof(eq_trans Fe Code)as Fee.
rewrite Equal in M,Sys,U,P,Nib,Work0.
pose proof(Yka input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct Key as[Position|Position];split.
- exact(Yh6Z input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(YgUO input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
- exact(Yh6Y input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(YgnM input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
Qed.
End Boundary.
End QbsA.
Module QbsB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qgx Qas Qgz Qan Qem FrameIterationWork Qa4 Qbq QaR QQ QbM QaH Qbz Qbd Qai QJ Qab QN QG.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import Qbrn.
Import Qbrw QeQ QbsA Qbrx Qd3 Qay QaE.
Section Funding.
Context(start head:state 64 HostMemory.HostMemory) (bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=YBa start head bs pl rows n bo arr tx log buf address msg fence first lo.
Definition Yh6d(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->Earlier cut ->Yrc head cut ->Yh6F start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6F start head bs pl rows n bo arr tx log buf msg fence first Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh6b start head prev bs tx) /\ Yh5w start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\ Yh5u bs pl rows n bo arr tx log builder msg fence first head cut).
Theorem Yh6e(Extra:state 64 HostMemory.HostMemory->Prop)lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall z,Extra z ->Yh6a start head bs pl rows n bo arr tx log buf address msg fence first lo z) ->Yh6d Extra lower ->Yh60 start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Extract Steps.
refine(Yh6H start head bs pl rows n bo arr tx log buf address msg fence first lo Extra lower input ctxt s0 k sys D Equal M Sys Path TimeSys ltac:(lia)U P _).
intros cut Le Prev Past.
destruct(Steps cut Le Prev Past)as(Heads&Next).
split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter&Rest);split;[|exact Rest].
intros prev Eq Bound;subst cut.
refine(Yh6c start head prev bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Bound Prev _(Meter prev eq_refl Bound)).
intros x Pr On Time;destruct(Heads x Pr On Time)as(X&T&_).
exact(conj T(Extract x X)).
Qed.
End Funding.
End QbsB.
Module QbsC.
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
Import QlR Qbs1 QnK Qep QzT Qui Qbgb QXd QcI QZ Qgj Qcu QlE Qcp FrameIterationWork Qa4 QaE QaR QQ Qbz Qb5 QJ Qab QN Qf3.
Import QfK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbs2 QbsA Qbrn QmI QbWX Qnd Qbq Qb6 Qap Qaz QbT Qam QaF Qar Qb5 Qgp.
Import ListNotations.
Import QbsB Qbrx QeQ Qas.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yh6f(x:S):Prop:= (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en ->mapped en ->G en ->YkR x en ->YsA x en child rec p r kind m tail ->evaluate(Qcu.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YJv en z p r bs tx msg fence first/\Yl z p 32=Yl en p 32/\ spendable z p<=spendable en p+spendable en child).
Definition Yh6g:list N:=[240;241;242;244;245;250;255].
Definition Yh6h cut:Prop:= (forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->Yln x ->YbH(dec_clock x)y j ->Yh6f x) /\ (forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> ~YsF(dec_clock x)b ->~Yss(dec_clock x)b ->List.In(w2n b)Yh6g ->YCo y base/\YFZ x y credit).
Theorem Yh6i cut:w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YBa start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (cut+1) ->Yh5w start head(cut+1)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->cut+1<clock x ->mapped x/\G x/\YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) -> (forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->Yln x ->YbH(dec_clock x)y j ->Yh6f x) -> (forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> ~YsF(dec_clock x)b ->~Yss(dec_clock x)b ->List.In(w2n b)Yh6g ->YCo y base/\YFZ x y credit) ->Yh6b start head cut bs tx.
Proof.
intros Fit Small Before After Low Addr Earlier Pack Heads Finish Writers x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf NoStore.
destruct Pending as[Clean|(NC&pc&b&Pc&Fetch&NE&NS&Bytes&_)].
- destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Earlier x Pr On ltac:(lia))as(Sep&_).
assert(Paid:Yln x)by(exists base,credit;auto).
pose proof(proj2(Pack x y j Pr On Run Next Time Paid(YXv start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x Sep)Bank Work(or_introl Clean)(fun H=>proj1 H Clean)(fun H=>proj1 H Clean)))as By.
destruct(Heads x Pr On ltac:(lia))as(M&Gx& (_&Active) &_).
assert(L:Live x).
{ destruct Bank as(ev&rec&tail&root&stack& ((E&_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
exact(Yh6O start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y base credit j M Gx L Fit Small Before After Low Addr Bank By Meter Run Next Clean(Finish x y j Pr On Run Next Time Paid Clean)).
- refine(Writers x y j Pr On Run Next Time Bank Arena base credit Meter Cap Work NC pc b Pc Fetch NE NS _).
destruct NoSelf as[Self|C];[|contradiction].
destruct NoStore as[Store|C];[|contradiction].
destruct Bytes as[A|[A|Rest]];[exfalso;apply(Self pc Pc)|exfalso;apply(Store pc Pc)|exact Rest];rewrite Fetch;unfold w2w;now rewrite<-A.
Qed.
Definition Yh6j(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yrc head cut ->Yh6F start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6F start head bs pl rows n bo arr tx log buf msg fence first Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh6h prev) /\ Yh5w start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yh5u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem Yh6k(Extra:S->Prop)lower:w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (forall x,Qbq.driver_prefix head x ->Extra x ->mapped x/\G x/\YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->Yh6j Extra lower ->Yh6d start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Extra lower.
Proof.
intros Fit Small Before After Low Addr Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter&Pack&Read);split;[|exact(conj Pack Read)].
intros prev Eq Bound;subst cut.
destruct(Meter prev eq_refl Bound)as(Finish&Writers).
refine(Yh6i prev Fit Small Before After Low Addr Earlier Pack _ Finish Writers).
intros x Pr On Time;exact(Extract x Pr(proj1(Heads x Pr On Time))).
Qed.
End Cleanup.
End QbsC.
Module QbsD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QgS QAV QbI8 Qbs5 Qh1 QZ QT Qck QDD Qaa Qao QaI Qb9 QaG QgY QaU QBC Qbn QzL QpN QQ QbM QfP Qac QlM QdK Qaq QJ Qab Qaj QlW QfM QN SiteTracker Qa3 Qf3 Qe8 Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yh6l {F}(h x z:state 64 F)ev q r watch:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YMw q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaZ r ->watch<>(ev+n2w 104)%w ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ymw(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qaj.Ymw Qab.Ymw];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygp _ NoCalls q Read x z r(Ydb _ _ _ _ C At)Run)as Eq.
unfold spendable,Ybn,Yl;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Ywn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.
Lemma frame_credit {F}(x z:state 64 F)ev f args body ls rt o:mapped x ->YH ev ->YF x ev ->YdB(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(o,z) ->Yah o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Name En Run Flow.
pose proof(proj1 M)as C.
apply Ym0 in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.YeVe)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+destruct(YDO en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YFR en z ev sp rv Ev Sp Run)as(_&_&Words).
unfold spendable,Ybn,Yl;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
+pose proof(YQ0 en z tag exn C Run)as Eq.
unfold spendable,Ybn,Yl;now rewrite(f_equal fst Eq:memory z=memory en).
- exact(YffJ x z ev args body ls rt o M Fr Ev En Run Flow).
- assert(D:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
assert(Q:YeZ(strlit "pc_add")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Q En Run Flow)as(v& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(spendable z ev<=spendable en ev).
unfold spendable,Ybn,Yl;rewrite !(fun i I J=>proj1(YaT0 en z ev v i I J Ev Run))by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
- exact(Yh6T x z ev _ args body ls rt o M Fr Ev(or_introl eq_refl)En Run Flow).
- exact(Yh6T x z ev _ args body ls rt o M Fr Ev(or_intror eq_refl)En Run Flow).
Qed.
Theorem Yh6m {F}(h t:state 64 F)ev r lower:mapped h ->YF h ev ->YH ev -> (forall site f args x body ls rt v z,List.In f YOo ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->spendable t ev<=spendable h ev.
Proof.
intros M Ev Fr Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 L))Ev). }
refine(YEz opcode h(fun u=>spendable u ev<=spendable h ev)YMw YA9 M _ _ _ destruct_checked r t(N.le_refl _)Run _).
- intros x y _ Eq _ _;unfold spendable,Ybn,Yl;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply(Yh6l h x z ev q o _ C Active Fr Check L Body Flow).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->| ->];discriminate. }
rewrite(YO4 x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YA9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
unfold spendable,Ybn,Yl;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+exact(frame_credit x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow).
+apply bool_decide_spec in Mask;subst f.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl en ev i).
{ intros i I;unfold Yl;apply(proj2(Yxl en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));rewrite Yo by lia;lia. }
rewrite(YO4 en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
+apply Ym0 in W.
pose proof((proj1(List.forallb_forall _ _))YgPq f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
pose proof(Write site f args x body ls rt v z W L Here En Body ltac:(lia))as Keep.
rewrite(YO4 x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- destruct r;exact Good||contradiction.
Qed.
End QbsD.
Module QbsE.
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
Import QjI Qjc QbZ5 QAV QbsD QbYR Qbi7 QzY Qbi0 QbYI QbZg QbZ1 QbZV QbYJ Qb8R QFG QbiD Qbi9 Qbi8 QbiB QdA QbZU Qb3 QJD QbiE QDp Qro Qh1 Qas QZ QT QU QqA Qaw Qan QaF Qaa QfC QaG Qah Qm2 Qgo QaU QQ QbM Qa9 Qbz Qn9 Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qf3 Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yh6n input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached main start Yz o ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,w2n ev<=w2n p ->scratchStart<=w2n p/\w2n ev<=w2n p/\ forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YUK q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D) (Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YvQ boot o lower M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaL _ _ _ N)as(((Pf&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgQ0 input ctxt initial k h p lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
Theorem Yh6o input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f YOo ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last.
destruct(YaL _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(Yh6n input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgT5 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YVk h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpT y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygr y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgT7 y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(Ygni input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(Ygny input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)Mx Tc key(YgL x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(Ygnx input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
Theorem Yh6p input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Ykq s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->spendable t ev<=spendable h ev/\Yl t ev 32=Yl h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(YfyU base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOo ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh6o input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDT h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG9 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTP input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Ygo6 input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y2q input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSQ s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
refine(YgoC h t ev r lower(ev+n2w 32)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w 32)%w ltac:(lia)). }
refine(Yh6m h t ev r lower(path_mapped _ _ _ _ M Hit)Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbsE.
Module QbsF.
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
Import Qjc QbsE Qbrp QbY2 Qb8R QbiD QbiJ QdA QJD QDp Qro Qas QZ QT Qgz Qan QaF Qaa QaG QQ Qa9 Qbz Qac Qai QJ QaV Qab QN QG Qf3.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Yh6q input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Ykq s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) -> (YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\ Yl t ev 32=Yl s ev 32/\Yei s t ev rec.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
pose proof(Yh6p input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log)as Pay.
pose proof(proj1(proj1(proj1(proj1(proj2 B)))))as St.
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
split.
- refine(Yh65 255(or_intror(or_introl eq_refl))main start s t ev rec St Site Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached main start(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(Yj s)ev);rewrite<-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+refine(proj2(YgPJ 255(or_intror(or_introl eq_refl))main start s t ev rec(ev+n2w 32)%w St Site Fetch Ms Fr Gap _ _ Run)).
*pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia.
*intros h y r Hit Eq Eval Good.
change(reached main start(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
change(Yl y ev 32=Yl(Yj s)ev 32);rewrite<-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+destruct(YgoN input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_&_&_&Saved).
destruct(Ygo9 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)as(_&_&_&High).
intros p([(i&I& ->)|Hi] &Diff).
*apply Saved;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
*exact(High p Hi).
Qed.
End QbsF.
Module Q57.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSX QlR Qep QbSf QcI QZ Qgz QbW Qem QaF Qcp FrameIterationWork Qa4 QbT Qam QbN QaG QbE QaR QQ QbM Qbz Qb6 Qbd Qac Qaz QlQ QJ Qab QVQ QN QG Qap Qf3 Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YAT.
Import SourceSemantics.
Import ListNotations.
Lemma Yh6r {F}(start s t:state 64 F)base credit j pc(b:word 8):mapped start ->reached QG.entry_call start Yb9 s ->Yan Yar s=true ->evaluate(YR,dec_clock s)=(None,t) ->YbZ start s ->YZ s ->YDz s base credit ->credit<=30000002 ->source_work YE YR(dec_clock s)=Some j ->~YbH(dec_clock s)t j ->eval(dec_clock s)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock s))pc)Yaq=Some(ValWord(w2w b)) -> (forall en u root stack ev rec tail,reached QG.entry_call start Yz en ->reached YR(dec_clock s)Yz en ->Yae s ev ->Yj en=Yj s ->clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaH s ev rec tail ->YaC s ev rec ->YdK s ev ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) -> (YF u ev/\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\ spendable u ev<=spendable en ev) /\ Yl u ev 32=Yl en ev 32/\Yei en u ev rec) ->YCo t base/\YFZ s t credit.
Proof.
intros M At On Run(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(Yfe s On)as(w&G&Pos&Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YR(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Ykn _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(YlZ(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdK s ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
set(en:=Ybj(YaX(dec_clock s))pc)in*.
pose proof(Ykn _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya8 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call)as((Eu&Ru&Pay) &Len&Watch).
assert(Et:YF t ev)by(unfold YF;now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Obs:Yei s t ev rec).
{ intros a H;rewrite(f_equal(@memory 64 _)End:memory t=memory u);exact(Watch a H). }
split.
- refine(YgBb s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(YsK s t ev Aligned);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
exact Len.
- intros _ _ _ _ _.
destruct(YDb(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YgCC s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yj t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Q57.
Module QbsG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qui QcI QbN QaG Qbz QoS Qbm QN Qjs Qa3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma Yh6s {F}(start s en:state 64 F)child top tail:YbZ start s ->YaH s child top tail ->scratchStart<=w2n top ->YkR s en ->YaH en child top tail/\YjY child top tail.
Proof.
intros(c&r&frames&root&stack&Live&Nest&Ch&_)Current Lo(High&Keys&_).
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(Ymx s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(YaL _ _ _ Nest))as Geo.
split;[|exact Geo].
destruct Current as(Act&Cur&Old).
split;[rewrite Keys by(cbn;tauto);exact Act|split;[rewrite Keys by(cbn;tauto);exact Cur|]].
change(w2n Yy)with scratchStart in High.
refine(Yay5 s en _ _ _ _ Old _ High).
intros f I;exact(proj2(YbUT _ _ _ _ Geo Lo f I)).
Qed.
End QbsG.
Module QbsH.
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
Import QH5 QZ QT QU Qaa Qao QaG QQ QuO QN Qa3 Qf3 QJq Qa6.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Lemma Yh6t {F}(s t:state 64 F)ev:mapped s ->YH ev ->YF s ev ->evaluate(Yqz,s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[Yqz evaluate_body]in Run.
destruct(eval s _)as[[[w]|v|k i]|];try discriminate Run.
destruct(negb _)eqn:B in Run.
2:{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;reflexivity. }
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(r&z&Body& ->).
set(en:=unary_entry s(strlit "amount")(n2w 183600))in*.
destruct(Yl en ev 64)as[reg]eqn:R;destruct(Yl en ev 72)as[bank]eqn:K;destruct(Yl en ev 192)as[spill]eqn:S.
exact(Yayc en z ev reg bank spill(n2w 183600)r(proj1 M)Ev eq_refl(YaMf en ev M Fr)(conj R(conj K S))Body).
Qed.
Lemma Yh6u {F}(s t u:state 64 F)parent child:mapped s ->YH parent ->YF s parent ->Ya s(strlit "child")child ->w2n child+280<=w2n parent ->evaluate(YWO,s)=(None,t) ->evaluate(Yqz,t)=(None,u) ->spendable u parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Ev Kid Gap E Refund.
pose proof(YI _ _ _ _ E M)as Mt.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLG parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fn:FLOOKUP(code s)(strlit "incorporate_child_on_error")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH s t _ _(Var Local(strlit "child"))child _ Fn Kid E)as(r&z&B& ->).
set(en:=unary_entry s(strlit "child")child)in*.
assert(K:Ya en(strlit "child")child)by reflexivity.
destruct(YaLH en z parent child r Ev K Sep B)as(Gl&Add&Keep).
assert(Ez:YF z parent)by(unfold YF;rewrite Gl;exact Ev).
refine(N.le_trans _ _ _(Yh6t(set_locals(locals s)z)u parent Mt Fr Ez Refund)_).
change(spendable z parent<=spendable en parent+spendable en child).
destruct(Add 64(or_introl eq_refl))as(p&c&P&C&T).
assert(S:Ybn z parent 192=Ybn en parent 192).
{ unfold Ybn,Yl;rewrite Keep;[reflexivity|intros i I];intro Eq;apply(proj1(Qa6.YdC parent 192 i ltac:(vm_compute;reflexivity)ltac:(destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)))in Eq;destruct I as[<-|[<-|[<-|[]]]];discriminate Eq. }
unfold spendable;rewrite S.
assert(L:Ybn z parent 64<=Ybn en parent 64+Ybn en child 64)by(unfold Ybn;rewrite T,P,C;apply YayK).
lia.
Qed.
End QbsH.
Module QbsI.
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
Import QeU Q9e Qbis Qas QgP QZ QT QBm QC5 Qyh Qaa Qao QaG QqO QaU QaY QQ QWx QzF QdM Qej QuO Qcn QJ QCf QbEA QmL QN Qa3 Qf3 QR7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yh6v(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->Yg8 s ev ->w2n rec+104<=w2n ev ->Yl3 s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)Bound(Fit&Side)Width Run Flow i Small.
specialize(Side base cap B Cap);unfold Yi5,Ybn in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yl;apply(Y0z s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
unfold YmA;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YRt s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Yh6w(s t:S)args ev rec r:mapped s ->YH ev ->Ya7 s ev rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEj s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Yh6v en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Yh6v en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
Section Result.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Theorem Yh6x(s t:S)p ev rec r: (p=YBc \/p=YuW) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yl t ev 32=Yl s ev 32/\spendable t ev=spendable s ev.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq YpF(YAl p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqv YpF(YAl p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YfRg s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:Yl3 u ev rec).
{ apply(YAq s u ev rec);[|exact Bank].
intros i I;unfold Yl;apply Scratch.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl s ev i).
{ intros i Small;transitivity(Yl u ev i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZ3 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZ3 1],u)=(r,t))in Push];eapply(Yh6w u t _ ev rec r Mu Fr(proj1 Iu)Gap Bu);eassumption.
- unfold Yl;apply Scratch.
+rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|].
unfold spendable,Ybn;rewrite !Keep by auto;reflexivity.
Qed.
End Result.
End QbsI.
Module QbsJ.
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
Import QbsH QbsI Qbgb Qbiu Q9e Qbis Qas Qb0 QH5 QZ QT QBm QVc QU QC5 Qaa Qao QaG QbE QqO Qos QQ QuO Qaz QN Qap Qa3 Qf3 QPy QUX QR7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Theorem Yh6y(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Ykj,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->w2n child+280<=w2n parent ->YJv u t parent previous bs tx msg fence first/\ Yl t parent 32=Yl u parent 32/\spendable t parent<=spendable u parent+spendable u child.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow Above.
split.
{ exact(YgpZ s u t child parent previous r bs pl rows n bo arr tx log buf msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow). }
assert(Valid:Yzp u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqv Yiw _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaB YE Yiw u)as(k&W).
destruct(Yf6M s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqv YWO _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqv Yqz _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydf1 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf64 a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yl c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNF a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Word:forall q,scratchStart<=w2n q ->YB9 parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YNF a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:Yl3 c parent previous).
{ apply(YAq u c parent previous);[|exact Bank].
intros i J;unfold Yl;apply Word.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
destruct(Yh6x bs pl rows n bo arr tx log builder msg fence first c t YBc parent previous r(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)as(Len&Pay).
rewrite Len,Pay;split.
{ unfold Yl;apply Word.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code u)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH u a _ _(Var Local(strlit "child"))child _ Fn Name Roll)as(ret&last&Body& ->);exact Name. }
assert(Keep:forall p,YH p ->spendable a p=spendable u p).
{ intros p(Lo&Hi&_);change(w2n p+280<=2965299200)in Hi.
unfold spendable,Ybn,Yl;rewrite !High by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
now rewrite Mem. }
pose proof(Yh6u a b c parent child Ma Fr Act Na Above Merge Refund)as H.
now rewrite(Keep parent Fr),(Keep child Fc)in H.
Qed.
End QbsJ.
Module QbsK.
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
Import QZ QBm Qag QU Qck QsL Qyh Qmo Qaa Qao Qb9 QbA QaG QK6 QQ QzF QuO QJ QN QBx QSd Qcs QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64).
Context(Gap:w2n prev+104<=w2n parent).
Context(Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yl t parent i=Yl s parent i) ->Good s ->Good t).
Lemma Yh6z(s t:S):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->YxU s scratchStart(w2n prev) ->evaluate(Ytj,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yde9 s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
apply(KeepGood s t);[|exact Gi].
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
intros i I;unfold Yl;apply K;right;destruct I as[<-|[<-|[<-|[]]]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh70(s t:S)r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(YjE,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
apply(KeepGood s t);[|exact Gi].
intros i I;unfold Yl;apply HK;destruct I as[<-|[<-|[<-|[]]]];rewrite Off by lia;lia.
Qed.
Lemma Yh71 root(start s t:S)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo s ->YH parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=Ykj \/p=YlU) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxU u scratchStart(w2n prev))) ->evaluate(YjG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxU _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->YxU u scratchStart(w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Ykj u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlU u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(Yh6z u t Fr(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Yno Ytj ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem Yh72 root(start s t:S)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo s ->YH parent ->YF s parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=Ykj \/p=YlU) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxU u scratchStart(w2n prev))) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Yh71 root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq YjG YjE,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh70 u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End QbsK.
Module QbsL.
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
Import QbsK QZ Qta Qag QU QXw Qck QsL Qyh Qao QaG QK6 QQ QuO Qab QN QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yl t parent i=Yl s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yj t=Yj s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma failed_creation_choice(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160<>panSem.Word(n2w 0) -> (forall x u,Yj x=Yj s ->Ya x(strlit "child")child ->evaluate(Ykj,x)=(o,u) ->Good u) ->evaluate(YjG,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YVg=Some(ValWord(n2w 1)))by(unfold YVg;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[YjG Yeo]iota beta zeta in(match YjG with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YVg YbOI other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbOI,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbOJ,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlD 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlD 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlD 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(YmF _ _ _ _(QU.Ybg x _ _(n2w 160)Cx)E)as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite T in Choice.
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Choice)].
Qed.
Theorem Yh73(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160<>panSem.Word(n2w 0) ->YH parent ->YF s parent -> (forall x u o,Yj x=Yj s ->Ya x(strlit "child")child ->evaluate(Ykj,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(YjG,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(failed_creation_choice s u child empty o K Ch Empty Flag(fun x z E C R=>Arms x z o E C R F)B F). }
change(evaluate(Seq YjG YjE,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh70 parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End QbsL.
Module QbsM.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPa QPO Qoz Qtb QbL Qao QBG.
Import list.
Import QQ Qcu QsL QU5 QE6 Qa4 Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qbm Qao QbN.
Import lemmas.
Import QE6.
Import ProtectedGlobal Qa3D QbN.
Import QH5 Q9K.
Lemma Yh74 {F} state_fee op args(s t:state 64 F)r:evaluate(Y6Y(YbOf state_fee)(Panop op args),s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists amount,eval s(Panop op args)=Some(ValWord amount).
Proof.
intros E Good;set(arg:=Panop op args:exp 64).
assert(A:exists v,eval s arg=Some v).
{ unfold Y6Y in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;fold arg in E.
destruct(eval s arg)as[v|]eqn:R;[eauto|injection E as<- <-;destruct Good as[Bad|[x Bad]];discriminate Bad]. }
destruct A as(v&R);assert(Word:exists w,v=ValWord w).
{ unfold arg in R;cbn[eval]in R;destruct(extra.OPT_MMAP _ _)in R;[|discriminate R];destruct(EVERY _ _)in R;[|discriminate R].
destruct(pan_op _ _)in R;[injection R as<-;eauto|discriminate R]. }
destruct Word as[w ->];exists w;exact R.
Qed.
Theorem Yh75 {F}(s t:state 64 F)fee op args ev rec tail r:mapped s ->YaH s ev rec tail ->YjY ev rec tail ->evaluate(Y6Y(YbOf fee)(Panop op args),s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)<=Yg1 s((ev,rec)::tail).
Proof.
intros M Ch G Run End;destruct(Yh74 fee op args s t r Run End)as(amount&A).
destruct(YbOi s t fee _ amount ev rec tail r M Ch G A Run End)as(C&W);split;[exact C|lia].
Qed.
End QbsM.
Module QbsN.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ.
Open Scope N_scope.
Import asm.
Import QPa QPO Qoz Qtb QbL Qao QBG Qaj.
Import list.
Import QQ Qcu QsL QU5 QE6 Qa4 Qaj Qab.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qbm Qao QbN.
Import lemmas.
Import QE6 Qxn.
Import ProtectedGlobal Qa3D QbN.
Import QH5 QbsM Q9K Qb8x Q86 Qaj QcZ Qab.
Definition Yh76 {F} ev rec tail(p:prog 64):=forall(s t:state 64 F)x,mapped s ->YaH s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")x),t) ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)<=Yg1 s((ev,rec)::tail).
Lemma Yh77 {F}(s t:state 64 F)ev rec tail:Yx t=Yx s ->YaH s ev rec tail ->YaH t ev rec tail/\Yg1 t((ev,rec)::tail)<=Yg1 s((ev,rec)::tail).
Proof. intros Same Ch;destruct(Yte s t ev rec tail Same Ch);split;auto;lia. Qed.
Lemma Yh78 {F} ev rec tail k sh e q:@Yh76 F ev rec tail q ->@Yh76 F ev rec tail(Dec k sh e q).
Proof.
intros H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(q,_))as[r u]eqn:B in E;injection E as -> <-.
destruct(Yte s(set_var k v s)ev rec tail eq_refl Ch)as(Ce&W).
destruct(H(set_var k v s)u x M Ce B)as(Cu&Less).
lazymatch goal with|-YaH ?last _ _ _/\_=>destruct(Yte u last ev rec tail eq_refl Cu)as(Ct&Wt)end;split;[exact Ct|lia].
Qed.
Lemma Yh79 {F} ev rec tail p q:Ymw no_reads p=true ->@Yh76 F ev rec tail q ->@Yh76 F ev rec tail(Seq p q).
Proof.
intros Check H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:P.
- injection E as -> ->;exact(Yh77 s t ev rec tail(Ygp _ YhH p Check _ _ _(proj1 M)P)Ch).
- destruct(Yte s u ev rec tail(Ygp _ YhH p Check _ _ _(proj1 M)P)Ch)as(Cu&Wu).
destruct(H _ _ _(YI _ _ _ _ P M)Cu E)as(Ct&Less);split;[exact Ct|lia].
Qed.
Lemma Yh7A {F} ev rec tail name key sh args q: @Y4n F name ->@Yh76 F ev rec tail q ->@Yh76 F ev rec tail(DecCall key sh name args q).
Proof.
intros Pure H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite(proj1 M)in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[o|]z]eqn:B;[destruct o as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[r u]eqn:Q in E;injection E as -> <-.
lazymatch type of Q with evaluate(_,?st)=_=>destruct(Yte s st ev rec tail(Pure _ _ _ _ L(set_locals ls(dec_clock s))_ _(proj1 M)B)Ch)as(Ce&We);destruct(H st u x(YI _ _ _ _ B M)Ce Q)as(Cu&Less)end.
lazymatch goal with|-YaH ?last _ _ _/\_=>destruct(Yte u last ev rec tail eq_refl Cu)as(Ct&Wt)end;split;[exact Ct|lia].
- injection E as -> -> <-;eapply Yh77;[|exact Ch];exact(Pure _ _ _ _ L(set_locals ls(dec_clock s))_ _(proj1 M)B).
Qed.
Lemma Yh7B {F} ev rec tail fee op args q:YjY ev rec tail ->@Yh76 F ev rec tail q -> @Yh76 F ev rec tail(Seq(Y6Y(YbOf fee)(Panop op args))q).
Proof.
intros Geo H s t x M Ch E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Y6Y(YbOf fee)(Panop op args),s))as[[r|]u]eqn:P.
- injection E as -> ->;exact(Yh75 s t fee op args ev rec tail _ M Ch Geo P(or_intror(ex_intro _ x eq_refl))).
- destruct(Yh75 s u fee op args ev rec tail _ M Ch Geo P(or_introl eq_refl))as(Cu&Wu).
destruct(H _ _ _(YI _ _ _ _ P M)Cu E)as(Ct&Less);split;[exact Ct|lia].
Qed.
Theorem Yh7C {F} ev rec tail:YjY ev rec tail ->@Yh76 F ev rec tail(Yh guestFn_create_finish).
Proof.
intro Geo;apply Yh78,Yh78,Yh79;[reflexivity|].
apply Yh79;[reflexivity|].
apply Yh7A;[exact(YbTM(strlit "words_of")eq_refl)|].
apply(Yh7B _ _ _ false);[exact Geo|].
apply(Yh7B _ _ _ true);[exact Geo|].
intros s t x M Ch E;exact(False_rect _(Yf1Z s t x(proj1 M)E)).
Qed.
End QbsN.
Module QbsO.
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
Import Qxw QZ QT QbsN Qd5 QbN QQ Qbm QN Qjs Qa3 Qf3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yh7D {F}(en z:state 64 F)child rec tail err:mapped en ->YaH en child rec tail ->YjY child rec tail ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->spendable z child<=spendable en child.
Proof.
intros M Ch Geo Run.
pose proof(proj2(Yh7C child rec tail Geo en z err M Ch Run))as Bound.
destruct(YgkD en child z err M(proj1 Ch)Run)as(_&_&_&Keep).
pose proof(proj1(Yaz7 _ _ _ Geo))as Roof.
destruct Geo as(Fr&Gap&Old).
assert(Same:Yg1 z tail=Yg1 en tail).
{ apply(Y6W en z tail _ Old).
intros a(Sep&_);apply Keep;intros i I;apply YUS;[exact Sep|exact Roof|cbn in I;lia]. }
assert(Bit:Ygv z child rec=Ygv en child rec).
{ unfold Ygv,Ybn,Yl.
rewrite !Keep;[reflexivity| |].
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !YwQ in Eq by lia;lia. }
change(spendable z child+1+Ygv z child rec+Yg1 z tail<=spendable en child+1+Ygv en child rec+Yg1 en tail)in Bound.
lia.
Qed.
End QbsO.
Module QbsP.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Q34 QH5 QZ QT QU Q7N Qqx QJO QW4 Qao QaN QaI Qam QaG Qsy QQ Qbm QN Qa3 Qf3 QJq Qc2 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.
Theorem Yh7E {F}(s t:state 64 F)child:mapped s ->YH child ->YF s child ->evaluate(YgkF,s)=(None,t) ->spendable t child<=spendable s child.
Proof.
intros M Fr Ev Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&p&ls&sh&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "refill_frame_state_gas")=Some([],(Yh guestFn_refill_frame_state_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Yl en child 64)as[reg]eqn:R;destruct(Yl en child 192)as[spill]eqn:S.
pose proof(Ye4 en child 64 reg Ev(Ycn en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(Ye4 en child 192 spill Ev(Ycn en child 192 M Fr ltac:(lia)eq_refl)S)as D.
change(spendable z child<=spendable en child).
rewrite(Yayb en child reg spill R S);exact(YayL en z child reg spill rv Ev G D Body).
Qed.
Theorem Yh7F {F}(s t:state 64 F)child err:mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->evaluate(YgkG,s)=(None,t) ->spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Run.
assert(Fn:FLOOKUP(code s)(strlit "frame_halt")=Some([(strlit "err",One)],(Yh guestFn_frame_halt,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH s t _ _(Var Local(strlit "err"))err _ Fn Err Run)as(rv&z&Body& ->).
set(en:=unary_entry s(strlit "err")err)in*.
destruct(Yl en child 64)as[reg]eqn:R;destruct(Yl en child 184)as[spent]eqn:S.
pose proof(Ye4 en child 64 reg Ev(Ycn en child 64 M Fr ltac:(lia)eq_refl)R)as G.
pose proof(Ye4 en child 184 spent Ev(Ycn en child 184 M Fr ltac:(lia)eq_refl)S)as D.
change(spendable z child<=spendable en child).
destruct(Yahj en z child spent reg err rv Ev eq_refl D G Body)as(Zero&_).
pose proof(YayM en z child spent reg err rv Ev eq_refl D G Body)as Spill.
unfold spendable,Ybn;change(memory z(child+n2w 64)%w)with(Yl z child 64)in Zero;rewrite Zero,Spill,R;cbn;lia.
Qed.
Theorem Yh7G {F}(s t:state 64 F)child err empty:mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(YgkL,s)=(None,t) ->spendable t child<=spendable s child.
Proof.
intros M Fr Ev Err Empty Run.
destruct(YM7 _ _ _ _ Run)as(v&Refill&End).
destruct(YM7 _ _ _ _ End)as(w&Halt&Clear).
destruct(YgkJ s v child M Fr Ev Refill)as(Gv&Wv).
assert(Ev':YF v child)by(unfold YF;now rewrite Gv).
assert(Errv:Ya v(strlit "err")err).
{ unfold Ya;rewrite(Ymy _ YgkF eq_refl _ _ _ Refill Logic.I);exact Err. }
destruct(YgkK v w child err(YI _ _ _ _ Refill M)Fr Ev' Errv Halt)as(Gw&Flag&Ww).
assert(Ew:YF w child)by(unfold YF;now rewrite Gw,Gv).
assert(EmptyW:FLOOKUP(globals w)(strlit "evm_empty")=Some(ValWord empty))by(now rewrite Gw,Gv).
destruct(YM7 _ _ _ _ Clear)as(z&A&B).
destruct(Ybm _ _ _ _ A)as(_&G).
destruct(Ybm _ _ _ _ B)as(_&J).
assert(Ez:YF z child)by(unfold YF;rewrite G;exact Ew).
destruct(YbQ _ _ _ _ _ _(YdJ _ _ _ 120 Ew) (EmptyW:eval w(Var Global(strlit "evm_empty"))=_)A)as(_&_&X).
destruct(YbQ _ _ _ _ _ _(YdJ _ _ _ 128 Ez) (eq_refl:eval z(panLang.Const(n2w 0))=_)B)as(_&_&Y).
pose proof(Yh7E s v child M Fr Ev Refill)as A1.
pose proof(Yh7F v w child err(YI _ _ _ _ Refill M)Fr Ev' Errv Halt)as A2.
assert(Keep:spendable t child=spendable w child).
{ unfold spendable,Ybn,Yl;rewrite !Y,!X by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity. }
lia.
Qed.
End QbsP.
Module QbsQ.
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
Import Qbgf QbXH QnK QzT QbsO QbsP Qas QZ QT QU QPW Q7N QDP QW4 Qaa Qao Qxn QbN QaG Qsy QaE QQ Qbm Qab Qaj QN Qa3 Qf3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem Yh7H(s en z h last t:state 64 F)child err empty rec tail:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last ->YaH s child rec tail ->YjY child rec tail ->spendable t child<=spendable s child.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Chain Geo.
destruct(YgkO s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(YgkQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(YgkR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM7 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YgkP h u Mh Restore)as(e&w&E&W&T).
destruct(YgN2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1w eq_refl _ _ _ Restore Logic.I);exact Err).
pose proof(Yh7G u last child err empty Mu Fr Au Erru Eu Tail)as Deb.
assert(U:spendable u child=spendable h child).
{ unfold spendable,Ybn,Yl;destruct Fr as(L&Roof&_).
change(w2n child+280<=2965299200)in Roof.
pose proof(proj1 High)as Hhi;change(forall a,scratchStart<=w2n a ->memory u a=memory h a)in Hhi;rewrite !Hhi by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Pre;exact M).
assert(Eq:Yx en=Yx s)by(change(Yx(Yj en)=Yx(Yj s));now rewrite Pre).
pose proof(proj1(Yte s en child rec tail Eq Chain))as Ce.
pose proof(Yh7D en z child rec tail _ Me Ce Geo Run)as R.
change(spendable(Yj t)child<=spendable(Yj s)child).
rewrite End,<-Pre.
change(spendable last child<=spendable en child).
change(spendable u child=spendable(Yj h)child)in U;rewrite Caught in U.
change(spendable u child=spendable z child)in U;lia.
Qed.
End Handler.
End QbsQ.
Module QbsR.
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
Import QbsQ QbXI Qbgg Qbgh QnK QzT Qas QZ QU QjD Qcu Qaa Qao QbN QaG QaE QQ Qbm QJ QN Qa3 Qf3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem Yh7I(s en mid:state 64 F)child message empty rec tail:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcE en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcE,en)=(None,mid) ->YaH en child rec tail ->YjY child rec tail ->returned_deposit s en mid child message \/spendable mid child<=spendable en child.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Chain Geo.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgN5 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)as((Gm&Pres) & (High&Keys&_) &Replay&Records&Pass).
pose proof High as Hhi.
change(forall a,scratchStart<=w2n a ->memory mid a=memory en a)in Hhi.
destruct Fr as(L&Roof&_);change(w2n child+280<=2965299200)in Roof.
unfold spendable,Ybn,Yl;rewrite !Hhi by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(YgkX _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(Yh7H head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en d done h last mid child err empty rec tail Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Chain Geo).
Qed.
End Prefix.
End QbsR.
Module QbsS.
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
Import QLN Qbgd Qbgi QbsR Qbgh QnK QzT Qbgc QbQu Q5m Q63 Qb3 Qui Qbgb QbgZ QXd Qas QZ QU QjD Qcu QsL Qaa Qxn QbN QaG QaE QQ QP8 Qbm QJ Qab Qaj Qbu QN Qf3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition Yh7J(s z:S)child rec parent prev message result:Prop:=exists en mid,reached finish_body s YcE en/\Yj en=Yj s/\ Ya en(strlit "kind")(n2w 2) /\Ya en(strlit "child")child/\Ya en(strlit "msg")message/\ evaluate(YcE,en)=(None,mid) /\Live en/\G en/\ (~YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->spendable mid child<=spendable s child/\G mid/\YgkT en mid child/\YfW en mid tx msg/\Yl mid child 160<>panSem.Word(n2w 0) /\ Ycb en mid bs tx msg fence first/\YrV en mid bs tx msg/\ exists u last,reached finish_body s Yeo u/\ Ya u(strlit "child")child/\ Ya u(strlit "kind")(n2w 2) /\ Ya u(strlit "msg")message/\ Yj u=Yj(YfO mid parent prev) /\ evaluate(Yeo,u)=(Some result,last) /\ Yj last=Yj z/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\ YJv s u parent prev bs tx msg fence first).
Theorem Yh7K(before s z:S)child rec parent prev message result rest:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(finish_body,s)=(Some result,z) ->YaH s child rec((parent,prev)::rest) ->YjY child rec((parent,prev)::rest) ->Yh7J s z child rec parent prev message result.
Proof.
intros M Gs Ls Fit Before After Low Ord(J&ev&r&p&pr&k&m& (_&_& (empty&Empty) &_) &_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Flow Run Chain Geo.
destruct(creation_cut s z child rec parent prev message result(proj1 M)Flow Cur A Link Run)as(en&mid&Path&Frame&K&Ch&Ms&Pre&Next).
pose proof(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge _)))))))).
intro Fail.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
assert(Ae:YF en child)by(change(YF(Yj en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal(@globals _ _)Frame:globals en=globals s);exact Empty).
assert(Eq:Yx en=Yx s)by(change(Yx(Yj en)=Yx(Yj s));now rewrite Frame).
pose proof(proj1(Yte s en child rec _ Eq Chain))as Ce.
split.
{ destruct(Yh7I head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en mid child message empty rec _(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre Ce Geo)as[Normal|Pay].
- exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))).
- change(spendable mid child<=spendable(Yj s)child);rewrite<-Frame;exact Pay. }
destruct(YgkZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en mid child message empty(proj1 M)Me Ge Le Fit Before After Low Ord Fc Ae Ee Path K Ch Ms Pre)as[Normal|(Gm&High&Records&Flag&Pres&Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
refine(conj Gm(conj High(conj Records(conj Flag(conj Pres(conj Replay _)))))).
assert(Hi:forall a,scratchStart<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(proj1 High a H(YMZ child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yl mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yl;apply Hi;rewrite Yo by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
exists u,last;refine(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _))))))))).
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yo by lia;lia.
- refine(Yfc s en u _ _ _ _ _(Ya4 _ _ _ _ _ _ _ Frame)_).
refine(Yfc en mid u _ _ _ _ _ Pres _).
exact(Yfc _ _ _ _ _ _ _ _(proj1(Ygjs mid parent prev bs tx msg fence first)) (Ya4 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yl;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
pose proof(YRR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
exact(proj2(Replay(proj1(Yz1 s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yl;rewrite Mu0;apply Hi;rewrite Yo by lia;lia.
Qed.
End Switch.
End QbsS.
Module QbsT.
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
Import Qbiv Qbgi QbsJ QbsL QbsS Qbgc QbQu Q63 Qui Qbgb Q9e Qbis QXd Qas QZ Qaa QaG QbE QqO Qos QQ QLb QP8 Qcn Qab QaQ QN Qa3 Qf3 QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh7L(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->Yl3 s parent prev ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh7J head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YJv s z parent prev bs tx msg fence first/\ Yl z parent 32=Yl s parent 32/\ spendable z parent<=spendable s parent+spendable s child.
Proof.
intros M0 B0 E0 R0 F0 T0 N0;split.
{ refine(proj1(Ygpa before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M0 B0 E0 R0 F0 _ N0)).
destruct T0 as(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed).
exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(fun H=>proj2(Failed H)))))))))). }
revert M0 B0 E0 R0 F0 T0 N0.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(Ygka s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMZ child a Fc(or_intror L)))).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygkc s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAX s en mid bs tx msg(Yz1 s en bs tx msg Frame)Replay(YRR s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfk bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygkd s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygkd s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
set(Credit:=fun y:S=>Yl y parent 32=Yl s parent 32/\spendable y parent<=spendable s parent+spendable s child).
change(Credit(Yj z));rewrite<-End;change(Credit last).
refine(Yh73 parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,Ybn;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yae x parent).
{ apply(Yjs mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Yl3 x parent prev).
{ apply(YAq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Yh6y mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Above)as(_&Len&Pay).
unfold Credit;split.
- rewrite Len;unfold Yl;rewrite MemX;apply Slot;lia.
- assert(P:spendable x parent=spendable s parent).
{ unfold spendable,Ybn;rewrite<-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold Yl;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,Ybn,Yl;now rewrite MemX).
lia.
Qed.
End QbsT.
Module QbsU.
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
Import Qlk Q97 QIr QZ QT QbAW QbAT QU QDE QD7 Q8K Qmo Qaa Qao QfC QaG QqO QUD QQ Q3Z QRo QB6 QwD Qac QgC Qaz QX4 Qbm Q8U QJ Qbu Q4E QeC QY QN QBx QbRR Qap Qa3 Qf3 QPy Qae Qba Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Definition Yh7M(parent a:word 64):Prop:=a=(parent+n2w 88)%w \/a=(parent+n2w 64)%w \/a=(parent+n2w 192)%w.
Theorem Yh7N {F}(s t:state 64 F)parent child hp:let P:=Yh7M parent in mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->a<>(parent+n2w 96)%w) ->Yjl s parent P ->YvD s P ->evaluate(Ydm,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros P M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbO4 Ydm s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaB YE Ydm s)as(k&W).
destruct(YBE _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(en:=YaxV s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof Ev as Evc;change(YF en parent)in Evc.
assert(Ch0:Ya en(strlit "child")child)by reflexivity.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLG parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YbNy en z parent child rv(proj1 Me)Evc Ch0 Sep)as(u&last&Cut&Back&Cu&Credit&At&Prefix).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycn en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(Yf6h en u parent P Fr Prefix Own)as Owned.
pose proof(Yg7V s u last parent hp rv P M Fr Ev Hp Hi Band Pub Away Union(reached_trans _ _ _ _ _ _ Visit At)Owned Cut)as Keep.
assert(Same:spendable z parent=spendable u parent).
{ unfold spendable,Ybn,Yl;rewrite Back,(Keep _(or_intror(or_introl eq_refl))),(Keep _(or_intror(or_intror eq_refl)));reflexivity. }
change(spendable z parent<=spendable en parent+spendable en child);rewrite Same;exact Credit.
Qed.
Theorem Yh7O {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,t) ->spendable t parent<=spendable u parent+spendable u child.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run.
destruct(YB5 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(P:=Yh7M parent).
assert(Where:forall a,P a ->w2n parent<=w2n a/\w2n a<>w2n parent+96).
{ intros a[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->a<>(parent+n2w 96)%w).
{ intros a A Eq;specialize(Where a A);subst a;rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab&kk&nn&oo&cc&sz&st&Htab&Ready&Order0&OwnLog&Bound&Later&Clear).
pose proof Order0 as(_&O0&N0&K0&Tb).
assert(Log:Yjl u parent P).
{ destruct OwnLog as(l&data&count&cap&Slot&Vec&Ll&Top&Pos&Fit&Span&Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
intros a A[(j&J& ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- lia. }
assert(Union:YvD u P).
{ pose proof(Yf8F u parent previous(Yfi u parent previous Pk))as Own0.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yl in Htab;now rewrite Htab).
assert(D0:QbAW.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf87 u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf88 u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfQd u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A.
exact(YfGj u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yf7y u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf7t u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:Ynq en tab kk nn oo cc sz st).
{ refine(YVc u en tab kk nn oo cc sz st Ready(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n Yy)with scratchStart;lia|unfold YFd,YtG;lia]. }
exact(Yh7N u t parent child hp Mu Fr Above(proj1(proj1 I))Ch Ptr Limit(fun a A=>or_intror(High a A)) (or_introl eq_refl)Away Log Union Run).
Qed.
End QbsU.
Module QbsV.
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
Import QzT QbsU QbsI Qbgb Q9e Qbis Qbiz QbOU Q97 Qas QZ QBm QU QC5 Qyh Qmo Qao QfC QqO QQ QzF QX4 QeC QN Qf3 Q8T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7P(head u v:state 64 HostMemory.HostMemory)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(YlU,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YJv u v parent previous bs tx msg fence first/\ Yl v parent 32=Yl u parent 32/\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
split.
{ exact(Ygpg head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok). }
unfold YlU in Arm.
destruct(Yqv Ydm YuW _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfz0 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yl c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YBp;cbn;tauto);exact Zero).
assert(Bc:Yl3 c parent previous).
{ apply(YAq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
destruct(Yh6x bs pl rows n bo arr tx log builder msg fence first c v YuW parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)as(Len&Pay).
rewrite Len,Pay;split;[apply Fields;unfold YBp;cbn;tauto|].
exact(Yh7O u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ).
Qed.
End QbsV.
Module QbsW.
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
Import QbsJ QbsK QzT Qbgc Qb3 QbsV Qbgb Qbiw QbgZ Q9e Qbit Qbis Qbgj QXd Q97 Qb2 Qas QZ Qcu QfC QaG QbE QqO QQ QLb QbRf QP8 QzF QuO QX4 QJ Qab QsB QeC QN QSd Qds Qa3 Qf3 QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh7Q(head before s t:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop child rec parent previous kind message rest result:YsA before s child rec parent previous kind message rest ->kind<>n2w 2 ->Yl3 s parent previous ->mapped s ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YDE bs pl rows n bo arr tx log buf msg fence first s -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(finish_body,s)=(Some result,t) ->YJv s t parent previous bs tx msg fence first/\ Yl t parent 32=Yl s parent 32/\ spendable t parent<=spendable s parent+spendable s child.
Proof.
intros Head Kind Bank M Pl Bo Gs Ready Flow Run.
pose proof Head as(C&L&_&_&_&_&Ahead&_&_&A&R&EnLink).
set(builder:=BuilderKeyBuffer buf)in*.
set(G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
destruct Ready as(Joint&e&r&p0&prev&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&Floor&Rlog).
pose proof Stack as(Ev0&Cur0&_);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&P16&P40).
pose proof EnLink as(L0&L8&L16&L40).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
rewrite L16 in P16;injection P16 as<-;rewrite L40 in P40;injection P40 as<-.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Z s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)EnLink Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yex u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YR2 s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGm;[exact Chain| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(BankU:Yl3 u parent previous).
{ apply(YAq s u parent previous);[intros;unfold Yl;now rewrite Mem|exact Bank]. }
assert(Initial:YJv s u parent previous bs tx msg fence first).
{ refine(conj Ev(conj Cur(conj _(conj _(conj _ _))))).
- intros a H;now rewrite Mem.
- exact(Yfc s(YfO s parent previous)u _ _ _ _ _(proj1(Ygjs s parent previous bs tx msg fence first)) (Ya4 _ _ _ _ _ _ _ Frame)).
- intros;unfold Yl;now rewrite Mem.
- intros;unfold Yl;now rewrite Mem. }
set(Credit:=fun z:S=>Yl z parent 32=Yl s parent 32/\ spendable z parent<=spendable s parent+spendable s child).
assert(Arms:forall p v o,(p=Ykj \/p=YlU) ->reached finish_body s p u ->evaluate(p,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) -> (YJv s v parent previous bs tx msg fence first/\ Credit v) /\(o=None ->YxU v scratchStart(w2n previous))).
{ intros p v o Which LocalSite Arm Ok;split.
2:{ intro Eq;subst o;exact(Ygpb head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
assert(H:YJv u v parent previous bs tx msg fence first/\ Yl v parent 32=Yl u parent 32/\ spendable v parent<=spendable u parent+spendable u child).
{ destruct Which as[->| ->].
- exact(Yh6y s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu BankU Zero View Arm Ok Above).
- exact(Yh7P head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu BankU Zero Pl Bo Gu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Ok).
}
destruct H as(Out&Len&Pay);split;[exact(YgpX s u v _ _ _ _ _ _ _ Initial Out)|].
unfold Credit;unfold spendable,Ybn,Yl in Len,Pay|- *;rewrite Mem in Len,Pay;auto. }
assert(SizeP:w2n parent+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- refine(Ygjz s last t _ _ _ _ _ _ _(eq_sym End)_).
refine(Ygkl s bs tx msg fence first parent previous Low Gap Limit finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
intros p v o W J E F;destruct(Arms p v o W J E F)as((H&_) &D);auto.
- change(Credit(Yj t));rewrite<-End.
change(Credit last).
refine(Yh72 parent previous Gap Credit _ finish_body s u last kind result Mu Ki Kind At Fr Ev SizeP _ Flow Dispatch).
+intros x y Same;unfold Credit,spendable,Ybn;rewrite !Same by(cbn;tauto);auto.
+intros p v o W J E F;destruct(Arms p v o W J E F)as((_&H) &D);auto.
Qed.
End QbsW.
Module QbsX.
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
Import Qbc7 QzT QbsU QbsI Q9e Qbis QbOU Q97 Qas QZ QBm QU QC5 QXw Qmo Qaa Qao QfC QaG QqO QQ QX4 Qcn QeC QN Qa3 Qf3 Q8T Qbc6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_result_slots(s t:S)ev rec r:mapped s ->YH ev ->Ya7 s ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,List.In i[32;64;192] ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr(Act&Cur& (empty&Emp) &Stack)Low Gap Bank Run Flow.
destruct(YgY9 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAq s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
intros i I;unfold Yl;rewrite(f_equal(@memory _ _)End:memory t=memory z).
fold(Yl z ev i);rewrite(Yh6w x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Gap Bk Push Flow i ltac:(cbn in I;lia)).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia.
Qed.
Theorem Yh7R(head u v:state 64 HostMemory.HostMemory)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yl3 u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(YAx,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Yl v parent 32=Yl u parent 32/\spendable v parent<=spendable u parent+spendable u child.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqv Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfz0 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Yl3 c parent previous).
{ apply(YAq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
pose proof(creation_result_slots c v parent previous o(YI _ _ _ _ Succ Mu)Fr(proj1 Ic)Low Gap Bc Tail Ok)as Slots.
split;[rewrite Slots by(cbn;tauto);apply Fields;unfold YBp;cbn;tauto|].
pose proof(Yh7O u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)as Pay.
unfold spendable,Ybn in Pay|-*;rewrite !Slots by(cbn;tauto);exact Pay.
Qed.
End QbsX.
Module QbsY.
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
Import QbsK QZ Qta Qag QU QXw Qck QsL Qyh Qao QaG QK6 QQ Qab QN QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yl t parent i=Yl s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yj t=Yj s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma normal_creation_choice(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160=panSem.Word(n2w 0) -> (forall x u,Yj x=Yj s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(YAx,x)=(o,u) ->Good u) ->evaluate(YjG,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YVg=Some(ValWord(n2w 1)))by(unfold YVg;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[YjG Yeo]iota beta zeta in(match YjG with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YVg YbOI other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbOI,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbOJ,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlD 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlD 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlD 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(YmF _ _ _ _(QU.Ybg x _ _(n2w 160)Cx)E)as Cell.
change(Yl s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(YAx,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.
Theorem Yh7S(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160=panSem.Word(n2w 0) ->YH parent ->YF s parent -> (forall x u o,Yj x=Yj s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(YAx,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(YjG,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag(fun x z E C Emp R=>Arms x z o E C Emp R F)B F). }
change(evaluate(Seq YjG YjE,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh70 parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End QbsY.
Module QbsZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q86 Qxw QXE QH5 QZ QT QU Qzs QbR5 Qao Q9K Qbj QaG Qsy QQ Qac QQo QbsM QJ QBA Qaj Q4c QN Qa3 Qf3 QaA.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import extra.
Local Opaque evaluate Yi.
Lemma Yh7T {F} fee op args(s t:state 64 F)ev:mapped s ->YH ev ->YF s ev ->evaluate(Y6Y(YbOf fee)(Panop op args),s)=(None,t) ->spendable t ev<=spendable s ev.
Proof.
intros M Fr Ev Run.
destruct(Yh74 fee op args s t None Run(or_introl eq_refl))as(amount&A).
pose proof(gas_fee_lookup fee)as Fn;rewrite<-(proj1 M)in Fn.
destruct(YXH s t _ _ _ _ _ Fn A Run)as(ret&z&Call& ->).
set(en:=unary_entry s(strlit "amount")amount)in*.
change(spendable z ev<=spendable en ev).
assert(Amt:Ya en(strlit "amount")amount)by reflexivity.
destruct fee.
- destruct(Yl en ev 64)as[reg]eqn:R;destruct(Yl en ev 72)as[bank]eqn:B;destruct(Yl en ev 192)as[spill]eqn:S.
exact(YbOS en z ev reg bank spill amount ret(proj1 M)Ev Amt(YaMf en ev M Fr)(conj R(conj B S))Call).
- pose proof(YfJt en z ev amount ret M Fr Ev Amt Call);lia.
Qed.
Theorem Yh7U {F}(s t:state 64 F)child message ret:YH child ->mapped s ->YF s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists n c last,reached body s YEU c/\Ya c(strlit "n")n/\w2n n<=65536/\ Yl s child 128=panSem.Word n/\Ya c(strlit "msg")message/\YF c child/\ spendable c child<=spendable s child/\YTX s c child/\evaluate(YEU,c)=(Some(panSem.Return ret),last) /\ Yx last=Yx t.
Proof.
intros Fr M A Kid Msg Run.
destruct(Yg6U s t child ret Kid Run)as(n&x&u&Length&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YTX s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.Qxw.Move s child s x M Same Dx(Qbj.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcRJ in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbTM(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YTX s a child)by(exact(ProofBatch0100.Qxw.Move s child x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest a _ _(Ynh q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest b _ _(Ynh q eq_refl)Fees')as(c&Bank&Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qxw.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qxw.fee_fields s child q eq_refl b None c(YI _ _ _ _ Reg Ma)Pb Bank I)as Pc end.
assert(Visit:reached body s YEU c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymy(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymy(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymy(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymy(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
pose proof(Yh7T false _ _ a b child Ma Fr Aa Reg)as Pay1.
pose proof(Yh7T true _ _ b c child(YI _ _ _ _ Reg Ma)Fr(proj2 Pb)Bank)as Pay2.
assert(Eq:spendable a child=spendable s child).
{ change(spendable z child=spendable s child);unfold spendable,Ybn,Yl.
rewrite(f_equal fst Read:memory z=memory x),(f_equal fst Same:memory x=memory s);reflexivity. }
assert(Pay:spendable c child<=spendable s child)by lia.
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj(proj2 Pc)(conj Pay(conj(proj1 Pc)(conj Install End))))))))).
unfold Ya;rewrite McSlot;exact Msg.
Qed.
End QbsZ.
Module Qbsa.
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
Import QLN Qxw Qbgh QbsZ Qbj9 QbjB QnK QzT Q5m Qb3 Qui QbjD Qas QZ QT QU Qcu Qaa Qao Qbj QaG QaE QQ Qac QJ Qab Qaj QY QaQ QN Qa3 Qf3 Qae Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
  Theorem Yh7V {F}(s en mid:state 64 F)child message hp:YH child ->mapped en ->YF en child ->Yn en hp ->w2n hp<=w2n Yy ->returned_deposit s en mid child message ->exists c x y rv n key,reached finish_body s(Yh guestFn_set_code)x/\ spendable x child<=spendable en child/\mapped c/\mapped x/\YTX en c child/\ Yl en child 128=panSem.Word n/\w2n n<=65536/\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")n/\Ya x(strlit "addr")key/\ Yl x message 32=panSem.Word key/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame c x hp(Yab hp(n+n2w 8)%w) /\ globals x=globals c|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w)) /\ (forall a,scratchStart<=w2n a ->memory x a=memory c a) /\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\ Yx mid=Yx y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros Fr M A H Cap(_&d&done&ret&At&Ch&Ms&Pre&Run&End).
assert(Md:mapped d)by(change(mapped(Yj d));rewrite Pre;exact M).
assert(Ad:YF d child)by(change(YF(Yj d)child);rewrite Pre;exact A).
destruct(Yh7U d done child message ret Fr Md Ad Ch Ms Run)as(n&c&last&Visit&Narg&Small&Size&Msg&Active&Pay&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:YTX en c child)by(change(YTX(Yj d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 C);exact H).
destruct(Ygpu c last hp n ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Heap&Globals&Body&Close& (m&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
assert(Deb:spendable x child<=spendable en child).
{ change(spendable c child<=spendable(Yj d)child)in Pay;rewrite Pre in Pay.
assert(Same:spendable x child=spendable c child).
{ destruct Fr as(Lo&Roof&_);change(w2n child+280<=2965299200)in Roof.
unfold spendable,Ybn,Yl;rewrite !High by(change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
now rewrite Same. }
split;[exact(reached_trans _ _ _ _ _ _ At Enter)|split;[exact Deb|]].
refine((conj Mc(conj(path_mapped _ _ _ _ Md Enter) (conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(Yl(Yj d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
rewrite(f_equal(@Yx _)End:Yx mid=Yx done),<-Back, (f_equal(@Yx _)Close:Yx last=Yx y).
split;[reflexivity|split].
+rewrite(f_equal(@memaddrs _ _)End:memaddrs mid=memaddrs done),D, <-(f_equal(@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+rewrite(f_equal(@be _ _)End:be mid=be done),B, <-(f_equal(@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.
Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem Yh7W(s en mid:state 64 F)child message:mapped en ->YF en child ->YH child ->G en ->Live en ->returned_deposit s en mid child message ->exists x y rv hp len key,reached finish_body s(Yh guestFn_set_code)x/\ spendable x child<=spendable en child/\table_heap_frame en x hp(Yab hp(len+n2w 8)%w) /\mapped x/\G x/\Live x/\YF x child/\ Yn x(Yab hp(len+n2w 8)%w) /\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\ Yl x message 32=panSem.Word key/\w2n len<=65536/\w2n hp+w2n len<=w2n Yy/\ Ycb en x bs tx msg fence first/\YfW en x tx msg/\YrV en x bs tx msg/\ YgkT en x child/\Yl x child 160=panSem.Word(n2w 0) /\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\ Yx mid=Yx y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp&os&fs&ws&H&Al&Cap&_).
destruct(Yh7V s en mid child message hp Fr M A H Cap Ret)as(c&x&y&rv&len&key&At&Pay&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZI en c x child _ _ Fr Fee Heap)as Step.
destruct(Ygpw head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yab hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx&Lx).
destruct(Ygpq en x bs pl rows n bo arr tx log builder msg fence first _ _ Step(Yqg en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P&C&R).
destruct(Ygpr en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Pay|split;[exact Step|]]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step) (conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Back)))))))))))))))))).
Qed.
End Install.
End Qbsa.
Module Qbsb.
Import QcY Qd1.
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
Import QbjF QgL Qbsa Qbgh QnK QzT QdA Q63 Qbj5 Qbjm QbjE Qbjn QZ QT Qcu Qan Qaa Qao QaE QQ Qa9 Qai QJ QY QN QG Qa3 Qf3 Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7X input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YCH en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first en child ->Yl en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->returned_deposit s en mid child message ->spendable mid child<=spendable en child.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Fr Rlo Gap Sp Low Ret.
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(Yh7W head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Pay&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Back&Dom&Byte).
assert(Sep:Yct bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yl x message 32=Yl en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yl;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YMZ _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yci en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(Ygqq start x y rv Map Base(reached_trans _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YCH x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(Ygkc en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Ygkd en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
pose proof(Ygqp input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key Yc1 Yc0 YG rv D Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(Effect&Wxy).
pose proof Effect as(Gy&Ly&_).
pose proof(Ygq3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)y mid(YI _ _ _ _ Body Mx)Gy Ly Back Dom Byte)as End.
destruct(Ygpy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y mid Effect End)as(Gm&Lm&Prot&Pr&Ca&Rep).
pose proof(Ygpl x mid child rec bs tx msg Fr Prot Rep Cx)as Cm.
destruct(Prot sp ltac:(rewrite(proj2 Safe)by(cbn;tauto);exact Sp))as(W&K&Dt&Grow).
assert(Same:spendable mid child=spendable x child).
{ unfold spendable,Ybn,Yl.
destruct Fr as(_&Roof&_);assert(B:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite !W by(rewrite Yo by lia;lia);reflexivity. }
now rewrite Same.
Qed.
End Qbsb.
Module Qbsc.
Import QcY Qd1.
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
Import HostMemory.
Import asm.
Import extra.
Import QtN QLN Qbgi Qbjp Qbsb Qbgh Q34 QnK QzT Qbgc QbQu QdA Q63 Qb3 Qui Qbgb QbgZ QXd Qbj5 QbgI QbgJ Qas QZ QT QU QjD Qcu QsL Qan Qaa QaG QaE QQ QP8 Qa9 Qac Qai QJ Qab QaS Qbu QY QN QG Qf3 Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7Y input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yvi s child rec ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->exists mid u last,spendable mid child<=spendable s child/\(exists sn,reached finish_body s YcE sn/\Yj sn=Yj s/\ Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\ evaluate(YcE,sn)=(None,mid) /\returned_deposit s sn mid child message) /\ YFO s mid bs tx msg fence first/\ memaddrs mid=memaddrs s/\(forall low,YaK low(globals s) ->YaK low(globals mid)) /\ G mid/\Live mid/\YCH mid child rec bs tx msg/\Yl mid child 160=panSem.Word(n2w 0) /\ mapped mid/\YfW s mid tx msg/\YrV s mid bs tx msg/\ (forall a,w2n rec<=w2n a ->YgkH child a ->memory mid a=memory s a) /\ (forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\ reached finish_body s Yeo u/\ Ya u(strlit "child")child/\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message/\ Yj u=Yj(YfO mid parent prev) /\ evaluate(Yeo,u)=(Some result,last) /\Yj last=Yj z/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\ YJv s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_) (J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link) (en&mid&Site&Frame&Kind&Ch&Ms&Pre&Le&Ge&Ret&Next).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YCH s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(Ygpl s en child rec bs tx msg Fc(YM9 s en(Ynr s en Frame)) (Yz1 s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcC bs tx msg fence first en child)by exact(YfA bs tx msg fence first s en child Frame Loc).
pose proof(Yh7X input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as Pay.
destruct(Ygqs input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as(Kept&Dm&Grow&Gm&Lm&Cm&Zero&Pres&Records&Replay&High&Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(High a H(YMZ child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yl mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yl;apply Hi;rewrite Yo by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
exists mid,u,last.
split;[change(spendable mid child<=spendable(Yj s)child);rewrite<-Frame;exact Pay|].
split. { exists en;do 6(split;[assumption|]);exact Ret. }
split.
{ refine(Ygiz s en mid bs tx msg fence first(Ya4 _ _ _ _ _ _ _ Frame)_ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal(@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj(YI _ _ _ _ Pre Me) (conj(Yho s en mid tx msg(YgV s en tx msg Frame)Records) (conj(YAX s en mid bs tx msg(Yz1 s en bs tx msg Frame)Replay) (conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yo by lia;lia.
- refine(Yfc s en u _ _ _ _ _(Ya4 _ _ _ _ _ _ _ Frame)_).
refine(Yfc en mid u _ _ _ _ _ Pres _).
exact(Yfc _ _ _ _ _ _ _ _(proj1(Ygjs mid parent prev bs tx msg fence first)) (Ya4 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yl;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(Yz1 s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yl;rewrite Mu0;apply Hi;rewrite Yo by lia;lia.
Qed.
End Qbsc.
Module Qbsd.
Import QcY Qd1.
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
Import HostMemory.
Import asm.
Import extra.
Import QtN QbsX Qbj2 Qbgi QnK QbsY Qbjr Qbsc QzT Qbgc QbQu QdA Q63 QJD Qbgb Q9e Qbis QXd Qb2 Qas QZ QT Qcu Qan Qaa QaG QqO QaE QQ QLb QP8 Qa9 Qai QJ Qab QaS QsB QaQ QN Qds QG Qa3 Qf3 Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7Z input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yvi s child rec ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YJv s z parent prev bs tx msg fence first/\ Yl z parent 32=Yl s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow.
split.
{ exact(proj1(normal_finish input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow)). }
destruct(Yh7Y input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMZ child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Zero. }
set(Credit:=fun y:state 64 HostMemory.HostMemory=>Yl y parent 32=Yl s parent 32/\spendable y parent<=spendable s parent+spendable s child).
change(Credit(Yj z));rewrite<-End;change(Credit last).
refine(Yh7S parent prev Gap Credit _ u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
{ intros a b Same;unfold Credit,spendable,Ybn;rewrite !Same by(cbn;tauto);auto. }
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Yl3 x parent prev).
{ apply(YAq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply Yv2;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(Ygjz s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ygpi s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(Yfz3 x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
destruct(Yh7R head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok)as(Len&Pay).
unfold Credit;split.
- rewrite Len;unfold Yl;rewrite MemX;apply Slot;lia.
- assert(EqParent:spendable x parent=spendable s parent).
{ unfold spendable,Ybn;rewrite<-(Slot 64 ltac:(lia)),<-(Slot 192 ltac:(lia));unfold Yl;now rewrite MemX. }
assert(C:spendable x child=spendable mid child)by(unfold spendable,Ybn,Yl;now rewrite MemX).
lia.
Qed.
End Qbsd.
Module Qbse.
Import QcY Qd1.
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
Import HostMemory.
Import asm.
Import extra.
Import QLN Qbgi QnK Qbsd QzT Qbgc QdA Qb3 Qui Qbgb Q9e QXd QcI QZ QT Qcu Qan Qaa QaG QaE QQ Qa9 Qai QJ QN QG Qf3 Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7a input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkR before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first ->YcC bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YJv s z parent prev bs tx msg fence first/\ Yl z parent 32=Yl s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcC bs tx msg fence first s child).
{ refine(YghT bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(Yh7Z input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qbse.
Module Qbsf.
Import QcY Qd1.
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
Import HostMemory.
Import asm.
Import extra.
Import QLN Qbgi QbsG QbsT QnK QbsW QbsS Qbse QzT Qbgc QdA Qb3 Qui Qbgb Q9e QXd QcI QZ QT Qcu Qan QaE QQ Qa9 Qai QJ QN QG Qf3 Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7b input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkR before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first -> (kind=n2w 2 ->YcC bs tx msg fence first before child/\Yl before child 112=panSem.Word message) ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->Yl3 s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YJv s z parent prev bs tx msg fence first/\ Yl z parent 32=Yl s parent 32/\spendable z parent<=spendable s parent+spendable s child.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ exact(Yh7Q head before s z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop child rec parent prev kind message rest result Return Other Room M Pl Bo Gs Parked Flow Run). }
destruct(classic(YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(Yh7a input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Target Msg Parked Return Normal Room Pl Bo Flow).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh6s start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(Yh7L before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M Room Parked Return Flow _ Fail).
exact(Yh7K head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qbsf.
Module Qbsg.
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
Import QkL Qbgi Qb4k Qb97 QnK Qqq QbRv QmI QbQy QzT QbRb Qbgc Qb3 Qui Qbbi Q9e QXd Qb8g QcI Qas Qb0 QZ QfK QlE Qaa FrameIterationWork QaJ QaE Qos QQ Qac QJ Qab QCf QaQ QN Qa3 Quv Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pop.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64).
Theorem Yh7c(start head pre x ep en:S)cell dir floor packet stop child0 rec0 p0 prev0 k0 msg0 tail:mapped(dec_clock pre) ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre) ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbZ start pre ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) -> (forall rec p,Yyu pre rec p ->YgWK pre bs tx msg fence first p rec) ->reached YR(dec_clock pre)Ybo x ->Yj x=Yj pre ->evaluate(epilogue_call,x)=(None,ep) ->Yj en=Yj ep ->eval ep YlL=Some(ValWord(n2w 0)) ->YsA pre en child0 rec0 p0 prev0 k0 msg0 tail ->Yl3 en p0 prev0/\YDE bs pl rows n bo arr tx log buf msg fence first en/\ Ycb pre en bs tx msg fence first/\ YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en.
Proof.
intros Mp Gp Lp Fit Before After Low Addr Pl Bo Sep Buffer Joint Old Site X Epi Same Test HeadParent.
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock pre)x X Gp)as Gx.
pose proof(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre x X Lp)as Lx.
assert(Cut:clock x<=clock pre)by(pose proof(Yay _ _ _ _ Site)as P;change(clock x<=clock pre-1)in P;lia).
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi M)).
pose proof(YpB x ep en High(Ynr ep en Same))as Hentry.
pose proof(Yt9 start pre x X Cut Buffer)as Bank.
pose proof HeadParent as(Chain&Link0&_&Fc&_&_&Above&Fp&Gap&Child&Cont&EnLink).
pose proof(proj1(proj2 Chain))as Cur0.
split.
{ pose proof(YfEB start pre child0 rec0 p0 prev0 tail(proj1(proj1(proj1 Sep)))Chain)as Bk.
destruct(proj1(YcNo pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))as((base&sp&cap&B&_&K&_&_&Side) &Room).
assert(Slot:forall i,i<=232 ->Yl en p0 i=Yl pre p0 i).
{ intros i Small;unfold Yl;rewrite(proj1 Hentry).
- now rewrite(f_equal(@memory _ _)X:memory x=memory pre).
- destruct Fp as(LowP&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold Yi5,Ybn;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as<-.
rewrite Slot,K in Ac by lia;injection Ac as<-;exact Side. }
assert(Reservations0:Ycb pre en bs tx msg fence first).
{ exact(Yfc _ x _ _ _ _ _ _(Ya4 _ _ _ _ _ _ _ X) (Yfc x ep en _ _ _ _ _ Pres(Ya4 _ _ _ _ _ _ _ Same))). }
split.
2:{ split;[exact Reservations0|exact(Ygke head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep en M Lx Before After Low Addr Epi Same)]. }
pose proof(Old rec0 p0(ex_intro _ child0(ex_intro _ rec0(ex_intro _((p0,prev0)::tail) (conj Chain(or_introl eq_refl))))))as Ready.
destruct(YA0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
assert(Saved:Ygk1 bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Current Link.
pose proof(proj1(proj2 Current))as Rc.
pose proof(f_equal(@memory _ _)X:memory x=memory pre)as Mem.
rewrite(f_equal(@globals _ _)X:globals x=globals pre),Cur0 in Rc;injection Rc as<-.
pose proof(proj1 Link)as P;rewrite Mem,(proj1 Link0)in P;injection P as<-.
destruct Ready as(L&O&R).
split;[exact(Yox _ _ _ _ Mem L)|split;[now rewrite Mem|]].
split;[exact(Ys3 _ _ _ _ _ _ _ _ X R)|].
intros b len Seg;left;exact(packet_journal x p0 bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len(All child rec0 _ Current p0 prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(YAX x ep en bs tx msg Replay(Yz1 ep en bs tx msg Same))as Ext.
pose proof(Yqg en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfc x ep en bs tx msg fence first Pres(Ya4 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf0l x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg8P bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf26 x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
exact(Ygk2 bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(Yerh x ep en log Same Pass)Seed Saved).
Qed.
End Pop.
End Qbsg.
Module Qbsh.
Import QcY Qd1.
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
Import HostMemory.
Import asm.
Import extra.
Import QLN Qbm5 QbsC Qbbo Qbju Qbsf Qbsg QnK QzT Qbfu Qui QT Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yh7d input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Ye2 bs tx msg fence first pre ->Yh6f head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp(Sep&Bank&Joint)Ready mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
destruct(Yh7c bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Ygqw bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(Yho pre mid en tx msg(YgV pre mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
refine(Yh7b input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgX1 pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qbsh.
Module Qbsi.
Import Qno.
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
Import QlR QbsC Qnd Qbrx Qbsh Qbrn QnK QbWX QeQ Qep QzT Qbfu QcI Qas QT Qaw Qan QaF Qcp FrameIterationWork Qa4 QbT Qam Qcm QaE Qbq QaR QQ QaH Qa9 Qb6 Qai Qaz Qb5 QJ QY QN Qgp QG Qap Qd3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yh7e cut:Prop:= (forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> ~YsF(dec_clock x)b ->~Yss(dec_clock x)b ->List.In(w2n b)Yh6g ->YCo y base/\YFZ x y credit).
Definition Yh7f(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yrc head cut ->Yh6F start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6F start head bs pl rows n bo arr tx log buf msg fence first Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh7e prev) /\ Yh5w start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yh5u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem Yh7g(Extra:S->Prop)lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (forall x,Extra x ->G x/\Ye2 bs tx msg fence first x/\ YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->Yh7f Extra lower ->Yh6j start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address Extra lower.
Proof.
intros D Equal main M Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble Order Fit Low Addr Pl Bo Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers&Rest);split;[|exact Rest].
intros prev Eq Bound;split;[|exact(Writers prev Eq Bound)].
intros x y j Pr On Run Again TimeY Meter Clean.
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
pose proof(Earlier x Pr On Above)as Boundary.
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx&Read& (_&Active) &_).
assert(L:Live x).
{ destruct Boundary as(_& (ev&rec&tail&root&stack& ((E&_) &_) &_) &_).
destruct(Active ev E)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
rewrite Equal in M,Sys,Unp,P,Nibble,Boundary.
exact(Yh7d input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D M(Qaw.Yac guestAst _ s0 D)Sys Iter Unp P Time PL Before After Output Array Floor Sponge Nibble(Yka input ctxt s0 k sys driver head D Sys Path)Order Fit Low Addr Pl Bo Gx L Boundary Read).
Qed.
End Cleanup.
End Qbsi.
Module Qbsj.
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
Import Qjc QlR QbsC Qnd Qbrx QbsF Q57 Qbrn Qb8R QnK QbWY QbWX QeQ Qep QzT Qbfu QDp QbWT Qbsi QcI Qas QT Qan QaF Qcp FrameIterationWork Qa4 QbT Qam QaG Qcm QaE Qos Qbq QaR QQ QaH Qa9 Qb6 Qac Qai Qaz Qb5 QJ QY QN Qgp QG Qap Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition Yh7h cut:Prop:= (forall x y j,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->clock y=cut+1 ->YbZ start x ->YZ x ->forall base credit,YDz x base credit ->credit<=30000002 ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->forall pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) -> ~YsF(dec_clock x)b ->~Yss(dec_clock x)b ->List.In(w2n b)[240;241;242;244;245;250] ->YCo y base/\YFZ x y credit).
Definition Yh7i(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yrc head cut ->Yh6F start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\ (Yh6F start head bs pl rows n bo arr tx log buf msg fence first Extra cut -> (forall prev,cut=prev+1 ->lower<=prev ->Yh7h prev) /\ Yh5w start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yh5u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem Yh7j(Extra:S->Prop)lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Yal bs tx -> (forall x,Extra x ->G x/\Ye2 bs tx msg fence first x/\ YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb) ->Yh7i Extra lower ->Yh7f start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Writers&Rest);split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(N.eq_dec(w2n b)255)as[Kind|Other].
2:{ refine(Writers prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS _).
unfold Yh6g in Bytes;cbn[List.In]in Bytes|-*;intuition congruence. }
destruct(Yfe x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as((((_&X) &CR) &_) &_&Joint).
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx&Read&Old&kb&Layout).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Pr))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
refine(Yh6r start x y base credit j pc b M(reached_trans _ _ _ _ _ _ Sys Visit)On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)x eq_refl Joint)as(Ix& (child&r&aa&ak&Fr&Small&Gap&St&L) &_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(E' &R' &_).
change(YF x child)in E';change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord r))in R'.
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Bal:Yck en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en).
{ apply(Ygq en x en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Frame).
refine(conj Nest(conj(conj Xs(conj(CR ev rec tail Cs)_))(conj(conj(proj1(proj1 Xs))L)Ix))).
intros p _;now rewrite(f_equal(@memory 64 _)Frame:memory en=memory x). }
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x en Frame Old)as Good.
destruct(Yog bs tx msg fence first x en Frame Read)as(Loc&Marks&_).
pose proof(proj1(proj1(proj1(proj1(proj1(proj2 Bal))))))as Act.
unfold w2w in Fe;rewrite Kind in Fe.
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
rewrite Equal in Sys,U,P.
exact(Yh6q input ctxt s0 k main sys en u start address(w2n packet+96)kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Sys U P Ms(reached_trans _ _ _ _ _ _ Iter Inside)Fe Bal(Loc ev Act)Order ltac:(lia)Time(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout) (Y8B msg tx x en(f_equal(@memory 64 _)Frame) (proj1(proj2 Gx)))Marks(proj1(proj1 Good)ev Act)Call).
Qed.
End Cleanup.
End Qbsj.
Module Qbsk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7I QT QkX Qe0 QbW Qan Qah Qyl QQ Qa9 QeY Qac Qai Qaq QJ Qly QY QN QbH0 QG Qak.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yh7k input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n rec+104<=w2n ev ->YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgX YgC _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
intros a Bound.
exact(Yfd1 input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
End Qbsk.
Module Qbsl.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbo QaM Qa5u QJ Qab QN.
Open Scope N_scope.
  Section Relation.
Context {F:Type} (rel:state 64 F->state 64 F->Prop).
Definition Yh7l(s t:state 64 F):=rel(Yj s)(Yj t).
Hypothesis path_refl:forall s,Yh7l s s.
Hypothesis path_trans:forall s u t,Yh7l s u->Yh7l u t->Yh7l s t.
Definition Yh7m root(start:state 64 F)f:=forall s args p ls rt t v,entry_call s f args p ls rt ->reached root start p(set_locals ls(dec_clock s)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->Yh7l s t.
Local Opaque evaluate Yi.
Lemma Yh7n root(start:state 64 F)allow(env:forall f,allow f=true ->Yh7m root start f)p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->Yh7l s t.
Proof.
induction p;cbn[straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as<-;apply path_refl.
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
eapply path_trans;[eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run]|eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E]].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as<-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
eapply(env m H s l body ls rt u _ Enter);[eapply reached_child;[exact R|eapply called_run;exact Enter]|exact Run].
Qed.
Lemma Yh7o root(start:state 64 F)allow(env:forall f,allow f=true ->Yh7m root start f)mark target u p s:caller_path mark target u p s ->prefix_gas mark allow p=true ->reached root start(before_mark mark p)s ->Yh7l s u.
Proof.
induction 1;intros Checked R;[apply path_refl| | |].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as[A B].
eapply path_trans;[eapply Yh7n;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0]|eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]]].
- cbn[before_mark]in R;cbn[prefix_gas]in Checked;rewrite H in Checked,R;apply Bool.andb_true_iff in Checked as[A B].
pose proof(env _ A _ _ _ _ _ _ _ H0(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ H0))H1)as Step.
assert(Rest:Yh7l(set_var k v(set_locals(locals s)mid))u)by(eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]]).
exact(path_trans s mid u Step Rest).
Qed.
End Relation.
End Qbsl.
Module Qbsm.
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
Import Qlk Qpm QU Qsu QCe Qao Qam QkN Qaz QJ Qab QN Qa1 Qap Qk5 QmO QaA.
Open Scope N_scope.
Theorem Yh7p {F}(s t:state 64 F)ev empty flag gas:Ya s(strlit "gas")gas ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybl,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->flag=ValWord(n2w 0) /\exists u last,Ya u(strlit "gas")gas/\reached Ybl s YR8 u/\ evaluate(YR8,u)=(Some(panSem.Return flag),last) /\Yj t=Yj last/\globals u=globals s/\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run Nonone.
pose proof(reached_root Ybl s)as Root;rewrite begin_generic_shape in Run;change(reached Ybl s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YF7(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yap6)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YdA _ _ _ _ _(Ynh YF7 eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNJ x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(QkN.YTn _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YWZ(snd YyH),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YWZ,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(Yap9 _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(YapZ _ _ _ Guard)|].
unfold YWZ in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YyH)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
assert(Loc:locals y=locals x).
{ destruct(YaB YE YF7 x)as(k&W).
destruct(YBE x y _ _ k Clear W)as(vs&p&ls&sh&rv&post&j&Args&Lookup&Call&_& -> &_).
reflexivity. }
exists u,last;split.
{ unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YyH))YR8 panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qbsm.
Module Qbsn.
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
Import asm.
Import Qlk QeU QaD QbsH Qbsm QZ QU Qsu QCe Ql9 QbW Qao QaN Qam QaG Q62 QbDs QaY Qqh QQ QuO Qac Qaz QbCx Qcn QJ Qab QN Qap Qa3 Qf3 Qk5 Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yh7q {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya7 s ev rec ->evaluate(YKe,s)=(Some(panSem.Return rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return rv),t))in Run.
destruct(YaE(discard "stack_push" args)_ _ _ _ eq_refl Run)as(u&Push&Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;injection Ret as _<-.
destruct(YaB YE(discard "stack_push" args)s)as(k&W).
destruct(YBE s _ _ _ k Push W)as(vs&p&ls&sh&value&z&j&Args&Lookup&Body&_& -> &_).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(YEj s args p ls sh(proj1 M)Enter)as(-> &Width).
exact(YfJs(set_locals ls(dec_clock s))z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.
Lemma Yh7r {F}(s t:state 64 F)ev rec rv gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ya s(strlit "gas")gas ->evaluate(YR8,s)=(Some(panSem.Return rv),t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:YdO s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YaE(Yvo 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE(Yvo 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaE Yqz _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfx9 s u s ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfx9 u v s ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfxA v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yh7q w t ev rec rv(YI _ _ _ _ Cond Mv)Fr(proj1(proj1 Iw))Push).
refine(N.le_trans _ _ _(Yh6t v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond)_).
destruct(YapA _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(YapA _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybm _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Ya in Gas,Amt;rewrite Gas in Amt;injection Amt as<-.
unfold spendable,Ybn,Yl in*.
rewrite Other,Other,(Keep(ev+n2w 192)%w)by(intro E;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite Total,Reg;pose proof(YayK reg gas);lia.
Qed.
Theorem Yh7s {F}(s t:state 64 F)ev rec flag gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ya s(strlit "gas")gas ->evaluate(Ybl,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Sx Gas Run Reject.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(Yh7p s t ev empty flag gas Gas(proj1 M)Ev Empty Run Reject)as(_&u&last&Amount&At&Branch&End&Gl&Mem).
assert(Iu:YdO s u ev rec).
{ apply(Yfx8 s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykh List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->Yl u ev i=Yl s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
change(spendable(Yj t)ev<=spendable s ev+w2n gas);rewrite End.
refine(N.le_trans _ _ _(Yh7r u last ev rec flag gas(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Amount Branch)_).
unfold spendable,Ybn;rewrite !Keep by auto;lia.
Qed.
End Qbsn.
Module Qbso.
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
Import asm.
Import QeU QaD Qbrr QbI6 Qbsn QNz QfX QH5 QZ QT QU Qsu QCe Qgz Ql9 QbW Qem Qcl Qao QaN Qam QaG QFI Q62 QbDs Qbn Qqh QQ QzB Qff QuO Qac Qbm Qaq QJ QbD Qab Qaj Qa60 QbDp QN Qf3 Qk5 Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Lemma Yh7t {F}(s t:state 64 F)ev:mapped s ->YH ev ->YF s ev ->evaluate(Yqz,s)=(None,t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Ev Run.
rewrite evaluate_eqn in Run;cbn[Yqz evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YXH s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycn s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yaya entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybt entry ev 64)(Ybt entry ev 72)(Ybt entry ev 192)Call)as(_&_&_&Other).
unfold Yl;apply Other;intro E;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma Yh7u {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(YR8,s)=(Some(panSem.Return rv),t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:YdO s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YaE(Yvo 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE(Yvo 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaE Yqz _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(Yfx9 s u s ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfx9 u v s ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfxA v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yff2 YKe w t ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap(proj1 Iw)Push Logic.I).
rewrite(Yh7t v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond).
destruct(YapA _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(YapA _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybm _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yl;rewrite Other,Keep by(intro E;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
Theorem Yh7v {F}(a s t:state 64 F)ev rec flag gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ya s(strlit "gas")gas ->Yei a s ev rec ->YdK s ev ->spendable s ev+w2n gas<=spendable a ev ->evaluate(Ybl,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->Yms a t ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject.
destruct(YfxD s t ev rec flag M Fr Gap Sx Run Reject)as(_& ((Et&Rt&_) &_) &Keep).
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split.
- apply(YsK s t ev Len).
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfQq s t ev empty flag(proj1 M)Ev Empty Run Reject)as(_&u&last&At&Branch&End&Gl&Mem).
assert(Iu:YdO s u ev rec).
{ apply(Yfx8 s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykh List.In]in In|-*;tauto. }
rewrite(f_equal(@memory 64 _)End:memory t=memory last).
transitivity(Yl u ev 32).
+exact(Yh7u u last ev rec flag(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Branch).
+apply Mem;intros i I E;cbn[List.In]in I;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia.
- left;exact(conj Et(conj Rt(N.le_trans _ _ _(Yh7s s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget))).
Qed.
Lemma Yh7w {F}(s t o:state 64 F)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YdO o s ev rec ->evaluate(QFI.after_started,s)=(r,t) ->YaZ r ->YdO o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>YdO o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E _ _ B;exact(Ysj o x y ev rec E B)).
assert(Calls:forall site f args,YcP f=true ->YN site f args ->YcR QFI.after_started s Q site f args)by(intros site f args Se Here;exact(YkU QFI.after_started s o ev rec site f args M Fr Gap Se Here)).
exact(Yvj QFI.after_started s Q Transfer _(Yp0 QFI.after_started s Q Transfer YcP Calls M 1)M QFI.after_started started_tail_checked s r t(reached_root _ _)Qs Run Flow).
Qed.
Theorem Yh7x {F}(a s t post fin y:state 64 F)ev rec flag gas value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ya s(strlit "gas")gas ->Yei a s ev rec ->YdK s ev ->spendable s ev+w2n gas<=spendable a ev ->evaluate(Ybl,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->Yj post=Yj t ->mapped post ->evaluate(QFI.after_started,post)=(Some(panSem.Return value),fin) ->Yj y=Yj fin ->Yms a y ev rec.
Proof.
intros M Fr Gap Sx Gas Obs Len Budget Run Reject Fp Mp Tail Fy.
destruct(Yh7v a s t ev rec flag gas M Fr Gap Sx Gas Obs Len Budget Run Reject)as(Watch&Al&_).
pose proof(proj1(proj2(YfxD s t ev rec flag M Fr Gap Sx Run Reject)))as St.
assert(B:YdO a post ev rec)by(change(YdO a(Yj post)ev rec);rewrite Fp;exact(conj St Watch)).
destruct(Yh7w post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E&R&_) &_) &W).
change(Yms a(Yj y)ev rec);rewrite Fy.
split;[exact W|split].
- refine(YsK post fin ev _(Yff2 _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap(proj1 B)Tail Logic.I)).
change(YdK(Yj post)ev);rewrite Fp;exact Al.
- left;refine(conj E(conj R _)).
assert(Static:Yeh(effect_function YAm 1)QFI.after_started=true)by reflexivity.
pose proof(proj2(YfJw _ _ _ ev rec _ _ Static Mp Fr(proj1(proj1 B))Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
change(spendable(Yj post)ev<=spendable a ev);rewrite Fp.
exact(N.le_trans _ _ _(Yh7s s t ev rec flag gas M Fr Gap Sx Gas Run Reject)Budget).
Qed.
End Qbso.
Module Qbsp.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbrr Qbso Qcx Qey QAD QjP QT QU Qgz QbW Qem Qao QEZ Qfo QFI QaM QQ Qjy Qax Qac Qaz Qqp QJ Qab Qaj Qly Qa5 QN Qf3 Qk5.
Open Scope N_scope.
Import ListNotations.
Import finite_map.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Definition YIw:exp 64:=RField 1(Var Local(strlit "mcg")).
Lemma Yh7y {F}(s:state 64 F)args vs p ls rt:List.nth_error args 0=Some YIw ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->exists gas,eval s YIw=Some(ValWord gas) /\FLOOKUP ls(strlit "gas")=Some(ValWord gas).
Proof.
intros First Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdE2 in Types.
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
destruct v0 as[[gas]| |];try discriminate ty0.
destruct(Qey.mmap_nth _ _ _ _ _ Eval First)as(rv& [= <-] &Arg).
exists gas;split;[exact Arg|reflexivity].
Qed.
Theorem Yh7z {F} op(a h t:state 64 F)ev rec ret:let p:=Yh(Yax op)in(op=244 \/op=250) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->evaluate(p,h)=(Some(panSem.Return ret),t) -> (forall site pre gas,caller_path YgC(Y6Q p)site p h ->evaluate(Ydw p,h)=(None,pre) ->Yx pre=Yx site ->eval site YIw=Some(ValWord gas) ->YaC site ev rec/\Yei a site ev rec/\YdK site ev/\ spendable site ev+w2n gas+2<=spendable a ev) -> (forall en mid gas,reached p h Ybl en ->Ymv en ->Ya en(strlit "gas")gas ->YaC en ev rec ->Yei a en ev rec ->YdK en ev ->spendable en ev+w2n gas+2<=spendable a ev ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yms a mid ev rec) ->Yms a t ev rec.
Proof.
intros p Kind M Fr Gap Run Prefix Launched.
assert(Actual:fst(Ylp p)=fst(Ylp(Ypv op)))by(unfold p;destruct Kind as[->| ->];reflexivity).
assert(Cut:prefix_target YgC[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp p))QFI.after_started))by(unfold p;destruct Kind as[->| ->];reflexivity).
destruct(Yhd _ _ _ _ Cut _ _ _ _ _(reached_root p h)Run)as(site&last&Path&Site&_&Bind).
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yzj _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Ymv(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(YlT _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdE4 op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a0&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a0,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply YapC in Fn;subst b.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
assert(End:Yj t=Yj fin).
{ destruct(Ybc _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
assert(First:List.nth_error(fst(Ylp p))0=Some YIw)by(unfold p;destruct Kind as[->| ->];reflexivity).
rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
destruct(Yh7y site _ _ _ _ _ First Args Look)as(gas&Arg&Gas).
assert(Path0:caller_path YgC(Y6Q p)site p h).
{ unfold Y6Q,Ylp;rewrite Cut;exact Path. }
destruct(Prefix site pre gas Path0 Exec Data Arg)as(Live&Obs&Len&Pay).
set(en:=set_locals ls(dec_clock site))in*.
assert(Stack:YaC en ev rec)by exact(YeB site en ev rec eq_refl Live).
destruct(classical_dec(flag=ValWord(n2w 1)))as[->|Reject].
- assert(Same:fin=empty_locals post)by(apply(started_skip _ _ ret);[unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]).
change(Yms a(Yj t)ev rec);rewrite End,Same.
exact(Launched en mid gas R Q Gas Stack Obs Len Pay Body).
- exact(Yh7x a en mid post fin t ev rec flag gas ret(path_mapped _ _ _ _ M R)Fr Gap Stack Gas Obs Len(N.le_trans _ _ _(N.le_add_r _ 2)Pay)Body Reject eq_refl Mp Tail End).
Qed.
End Qbsp.
Module QGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qad Qae QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QVe QUQ QbY Qba QnM QaX QaR QGu.
Open Scope N_scope.
Import QoW QbH Qax Qae Q7Q QT0 QDW QagY Qdy Q4l Qa6A QaW Qbg QnM QaXJ Qa5 QkD Qbx Qbe QY.
Import extra.
Example ordinal_transaction_origin:forallb(cut_entry Ywh YQc(fun _=>true))(functions guestAst)=true/\ Yfu Ywh YQc(fun _=>true)QG.entry_call=true/\ Yfu Ywh YQc(fun _=>true)YcQ=false/\ YeM Ywh QG.entry_call=[Yaf].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yh80 {F} high(start callsite ret u:state 64 F)out:mapped start ->code ret=Yi ->reached QG.entry_call start YcQ callsite ->reached Yb4(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret)) (Store(YR6 high)(YXi high))u ->exists pub a arr n j,reached QG.entry_call start YjN a/\child_run Yul pub YjN a/\reached YjN a YcQ callsite/\ Ya a(strlit "rcs")arr/\Yn a(Yab arr(YHN n)) /\ (w2n arr<=w2n Yy ->w2n arr+w2n(YHN n)<=w2n(Yab arr(YHN n))<=w2n Yy) /\ reached QG.entry_call start Yul pub/\Ya pub(strlit "ntx")n/\Yn pub arr/\ (w2n arr<=w2n Yy ->w2n arr+w2n(YHN n)<=w2n Yy) /\ Ya u(strlit "index")(n2w j) /\j<=YaiK/\j<w2n n.
Proof.
intros M Cr Call At;destruct ordinal_transaction_origin as(Closed&Root&Bad&Only).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Call)as(p&en&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Mark)as In;rewrite Only in In;destruct In as[<-|[]].
destruct receipt_index_checks as(Ex&Check&Slot&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path eq_refl)as Way.
pose proof(Yazw _ _ _ _ _ _ Way Slot)as Name.
pose proof(YehM high(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret))u Cr At)as Name2.
cbn[set_var set_locals locals]in Name2;rewrite FLOOKUP_UPDATE in Name2.
destruct(YIM start en M Seen)as(init&head&j&ls&rv&last&Visit&Through&Past&On&Id&Cap&_).
destruct(YcpL start init M Visit)as(pub&P&Steps&Same).
pose proof Steps as View;cbn[YcpI spine_route Yul]in View.
destruct View as(q&a& [= <-] &Edge&Tail).
change(child_run(DecCall(strlit "rcs")One(strlit "alloc")[YcpA]YjN)pub YjN a)in Edge.
assert(Cp:=proj1(path_mapped _ _ _ _ M P)).
destruct(Yl0 _ _ _ _ _ _ _ _ pub a(proj1 array_loop_path)Cp Edge)as(body&ls0&rt&val&z& (vs&A&L&_) &Run&Caller).
destruct(YcpC _ _ A)as(n&Ntx& ->).
unfold lookup_code in L;rewrite Cp,YeA in L;destruct(_&&_)%bool in L; [injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdX st z(YHN n)val Cp eq_refl Run)as(arr&Ptr&Bound&Top&Val&_&G)end.
assert(Route:reached YjN a YcQ callsite).
{ eapply reached_trans;[exact(YdH _ _ _ _ _ Tail)|eapply reached_trans;[exact Through|exact Path]]. }
exists pub,a,arr,n,(N.of_nat j);split;[eapply reached_child;eassumption|split;[exact Edge|split;[exact Route|]]].
split;[rewrite Caller,Val;apply YaT|split;[rewrite Caller;unfold Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity|split;[auto|]]].
split;[exact P|split;[exact Ntx|split;[exact Ptr|split;[intros H;specialize(Bound H);lia|split;[unfold Ya;rewrite Name2,Name;exact Id|split;[exact Cap|]]]]]].
apply(YcpK start init head j n M Visit Past);[unfold Ya;rewrite Same;exact Ntx|exact On].
Qed.
Theorem Yh81 {F} high(start callsite ret u:state 64 F)out:mapped start ->code ret=Yi ->reached QG.entry_call start YcQ callsite ->reached Yb4(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret)) (Store(YR6 high)(YXi high))u ->exists pub arr n j,reached QG.entry_call start Yul pub/\Ya pub(strlit "ntx")n/\Yn pub arr/\ (w2n arr<=w2n Yy ->w2n arr+w2n(YHN n)<=w2n Yy) /\ Ya u(strlit "index")(n2w j) /\j<=YaiK/\j<w2n n.
Proof.
intros M Cr Call At;destruct(Yh80 high start callsite ret u out M Cr Call At)as(pub&a&arr&n&j&_&_&_&_&_&_&Fields).
exists pub,arr,n,j;exact Fields.
Qed.
Theorem Yh82 {F} high(start callsite ret u:state 64 F)out:mapped start ->code ret=Yi ->reached QG.entry_call start YcQ callsite ->reached Yb4(set_var(strlit "out")(ValWord out)(set_locals(locals callsite)ret)) (Store(YR6 high)(YXi high))u ->exists pub n j,reached QG.entry_call start Yul pub/\Ya pub(strlit "ntx")n/\ Ya u(strlit "index")(n2w j) /\j<=YaiK/\j<w2n n.
Proof.
intros M Cr Call At;destruct(Yh81 high start callsite ret u out M Cr Call At)as(pub&arr&n&j&P&Ntx&_&_&Id&Cap&Count).
exists pub,n,j;auto 8.
Qed.
End QGA.
Module Q2a.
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
Import QT QJ QbY Qac QQ Qc7 Qbg Qak QG.
Import alignment.
Import QVe QaR QaX QaW QGA Q7Q Q4l Qa5 QaM Qdy.
Import words alignment.
Import SourceSemantics Parameters.
Import QG QJ QT QQ Qac QbY Qab Qiz Qas QHm Qoy Qc4 Qa5 QaM Qdy Qak.
Open Scope N_scope.
  Lemma Yh83 {F}(m1 m2:prog 64->bool)(target:prog 64)(u:state 64 F)(p:prog 64)(s:state 64 F):caller_path m1 target u p s ->m2 target=true -> (forall q,List.In q(Qcf.subs p) ->m2 q=true ->m1 q=true) ->caller_path m2 target u p s.
Proof.
induction 1 as[Mk|k sh e b s v Mf Ev Sh R IH|a b s mid Mf Ev R IH|k sh f args q s pc ls rt v mid Mf En Ev S1 S2 R IH];intros M2 C.
- apply at_mark;exact M2.
- assert(N:m2(Dec k sh e b)=false).
{ destruct(m2(Dec k sh e b))eqn:E;[rewrite(C _(Qcf.Ydi9 _)E)in Mf;discriminate|reflexivity]. }
eapply after_dec;[exact N|exact Ev|exact Sh|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qcf.subs];right;exact I].
- assert(N:m2(Seq a b)=false).
{ destruct(m2(Seq a b))eqn:E;[rewrite(C _(Qcf.Ydi9 _)E)in Mf;discriminate|reflexivity]. }
eapply after_seq;[exact N|exact Ev|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qcf.subs];right;apply in_app_iff;right;exact I].
- assert(N:m2(DecCall k sh f args q)=false).
{ destruct(m2(DecCall k sh f args q))eqn:E;[rewrite(C _(Qcf.Ydi9 _)E)in Mf;discriminate|reflexivity]. }
eapply after_bind;[exact N|exact En|exact Ev|exact S1|exact S2|].
apply IH;[exact M2|intros q0 I;apply C;cbn[Qcf.subs];right;exact I].
Qed.
Lemma Y3i {F}(m:prog 64->bool)(target:prog 64)(u:state 64 F)(a b:prog 64)(s:state 64 F):caller_path m target u(Seq a b)s ->m(Seq a b)=false ->exists mid,evaluate(a,s)=(None,mid) /\caller_path m target u b mid.
Proof.
intros C Mf;remember(Seq a b)as p0 eqn:Ep.
destruct C as[Mk|k sh e b0 s0 v Mf0 Ev Sh R|a0 b0 s0 mid Mf0 Ev R|k sh f args q s0 pc ls rt v mid Mf0 En Ev S1 S2 R];try discriminate Ep.
- congruence.
- injection Ep as -> ->;exists mid;exact(conj Ev R).
Qed.
Lemma Yh84:Yaf=Seq Qc4.fresh_tx_call(Ydn false).
Proof. vm_compute;reflexivity. Qed.
Lemma Yh85:YQc(Seq Qc4.fresh_tx_call(Ydn false))=false.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh86:YnP YcQ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh87:List.forallb(fun q=>negb(YnP q)||YQc q)(Qcf.subs(Ydn false))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh88 q:List.In q(Qcf.subs(Ydn false)) ->YnP q=true ->YQc q=true.
Proof.
intros I B;pose proof(proj1(forallb_forall _ _)Yh87 q I)as X;cbv beta in X;rewrite B in X;exact X.
Qed.
  Theorem Yh89 {F}(start site:state 64 F):mapped start ->reached QG.entry_call start YcQ site ->exists en mid,reached QG.entry_call start Yaf en/\ evaluate(Qc4.fresh_tx_call,en)=(None,mid) /\ caller_path YnP YcQ site(Ydn false)mid.
Proof.
intros M Site.
destruct ordinal_transaction_origin as(Closed&Root&Bad&Only).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Site)as(p&en&Mark&Seen&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)Seen Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
destruct receipt_index_checks as(Ex&Check&_).
pose proof(binding_spine_path _ _ Ex _ Check _ _ _(proj1(path_mapped _ _ _ _ M Seen))Path eq_refl)as Way.
rewrite Yh84 in Way.
destruct(Y3i _ _ _ _ _ _ Way Yh85)as(mid&Ev&R).
exists en,mid;split;[exact Seen|split;[exact Ev|]].
exact(Yh83 YQc YnP _ _ _ _ R Yh86 Yh88).
Qed.
End Q2a.
Module Qbsq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlk Qbf3 Qa52 QXE Qa54 QZ QT QU QfD Qao Qam QaG Q2a QaM QQ QEe QkN Qdc Qaz QJ Qaj Qly QN Qap Qa3 Qf3 QHV Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh8A {F} mark target(u s:state 64 F)key sh f args b:mark(DecCall key sh f args b)=false ->caller_path mark target u(DecCall key sh f args b)s ->exists pc ls rt v mid,entry_call s f args pc ls rt/\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ caller_path mark target u b(set_var key v(set_locals(locals s)mid)) /\ reached(DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)).
Proof.
intros Off P;inversion P;subst;try congruence.
do 5 eexists;split;[eassumption|split;[eassumption|split;[eassumption|]]].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.
  Theorem Yh8B {F}(s site:state 64 F)target tail ev request:mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->caller_path YgC target site(Yaol tail)s ->exists next child,caller_path YgC target site tail next/\ FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]) /\ reached(Yaol tail)s tail next/\YF next ev/\spendable next ev+w2n child=spendable s ev.
Proof.
intros M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold Yaol in Path.
destruct(Yh8A YgC target site s(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")Yaoj(Seq Yaok tail)eq_refl Path)as(pc&ls&rt&v&mid& (vs&A&L&_) &Calc&More&Visit).
cbn[Yaoj OPT_MMAP]in A;change(eval s Yaoi)with(Some YKy)in A;change(eval s(loc "gw"))with(FLOOKUP(locals s)(strlit "gw"))in A;rewrite Gw in A.
destruct(eval s(Ybb(strlit "ev")64))as[val|]eqn:G;[|discriminate A].
destruct(YTn _ _ _ G)as([left] & ->);injection A as<-.
fold(ValWord left)in L;rewrite C in L;pose proof(Yaoo request left)as RL;rewrite RL in L;injection L as<- <- <-.
destruct(Yaop(dec_clock s)mid request left v C Calc)as(child& -> &Clamp&Frame).
unfold Yx in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc)as Cm;change(code mid=code s)in Cm.
set(cont:=set_var(strlit "mcg") (panSem.RStruct[ValWord child;ValWord child]) (set_locals(locals s)mid))in*.
destruct(Y3i _ _ _ _ _ _ More eq_refl)as(next&Charge&Rest).
destruct(YaB YE Yaok cont)as(j&W).
destruct(YBE cont next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&Args&Look&Pay&_& -> &_).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord child;ValWord child]))by(unfold cont;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval loc]in Args;rewrite Mcg in Args;injection Args as<-.
change(code cont)with(code mid)in Look;rewrite Cm,C,YaTE in Look;injection Look as<- <- <-.
exists(set_locals(locals cont)paid),child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YI _ _ _ _ Calc M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in*end.
split.
- destruct(Yaob _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(Yaoq entry paid ev before child rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+w2n child=spendable s ev).
rewrite(YfJt entry paid ev child rv Mid Fr E eq_refl Pay).
change(spendable mid ev=spendable s ev);unfold spendable,Qa3.Ybn,Yl.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qbsq.
Module Qbsr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlk QfI Qbsq Qa52 Qa2S QXE Qa54 QZ Q6Y QT QU QfD Qao QaG Qet Q2a QaM QQ Qac Qaz QJ Qaj QY QN Qap Qa3 Qf3 Qa53 QHV.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh8C {F} target(s site:state 64 F)ev access tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->caller_path Yun target site(Yaoe tail)s ->exists next,caller_path Yun target site tail next/\ reached(Yaoe tail)s tail next/\YF next ev/\spendable next ev+w2n access<=spendable s ev.
Proof.
intros M Fr Act A Path.
pose proof(proj1 M)as C.
unfold Yaoe in Path.
destruct(Yh8A Yun target site s(strlit "need")One(strlit "add_sat") [YJc "access_cost";RField 0(YJc "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YJc "need"])tail)eq_refl Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(YtZ 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yx in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args;change(eval s(YJc "access_cost"))with(FLOOKUP(locals s)(strlit "access_cost"))in Args;rewrite A in Args.
destruct(eval s(RField 0(YJc "x")))as[memory_cost|];[|discriminate Args];injection Args as<-.
assert(Found:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(YaL1 entry mid access val ltac:(unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee& -> &Bound)end.
set(entry:=set_var(strlit "need") (ValWord fee) (set_locals(locals s)mid))in*.
destruct(Y3i _ _ _ _ _ _ More eq_refl)as(next&Charge&Rest).
destruct(YaB YE(panLang.Call(Some(None,None))(strlit "charge_gas")[YJc "need"])entry)as(j&W).
destruct(YBE entry next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&V&Look&Pay&_& -> &_).
assert(Need:Ya entry(strlit "need")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[YJc eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as<-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,YaTE in Look;injection Look as<- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YI _ _ _ _ Call M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in*end.
split.
- destruct(Yaob _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(Yaoq debit paid ev before fee rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+w2n access<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YfJt debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qa3.Ybn,Yl.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.
Lemma Yh8D {F} target(s site:state 64 F)ev tail:mapped s ->YH ev ->YF s ev ->caller_path Yun target site(Y44 tail)s ->exists next,caller_path Yun target site tail next/\ reached(Y44 tail)s tail next/\YF next ev/\spendable next ev+100<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold Y44 in Path.
destruct(YWJ _ _ _ _ _ _ _ _ Path eq_refl)as(init& [= <-] &SeqPath).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
assert(First:reached(Y44 tail)s(Seq Yaof(Yaoe tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y3i _ _ _ _ _ _ SeqPath eq_refl)as(after&Step&Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(A:Yx after=Yx s/\exists fee,Ya after(strlit "access_cost")fee/\100<=w2n fee).
{
rewrite(evaluate_eqn Yaof)in Step;unfold Yaof at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as<-.
split;[reflexivity|exists(n2w 3000);split;[|vm_compute;discriminate]].
unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-.
split;[reflexivity|exists(n2w 100);split;[|vm_compute;discriminate]].
unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}
destruct A as(Same&fee&Bind&Floor).
assert(E:YF after ev)by(unfold YF;rewrite(f_equal snd Same:globals after=globals s);exact Act).
destruct(Yh8C _ _ _ _ _ _(path_mapped _ _ _ _ M Rafter)Fr E Bind Next)as(u&Walk&R&Eu&Paid).
exists u;split;[exact Walk|split;[exact(reached_trans _ _ _ _ _ _ Rafter R)|split;[exact Eu|]]].
unfold spendable,Qa3.Ybn,Yl in Paid|-*;rewrite(f_equal fst Same:memory after=memory s)in Paid;lia.
Qed.
End Qbsr.
Module Qbss.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaM.
Open Scope N_scope.
  Lemma YWk {F} (stop cut:prog 64->bool)target(site:state 64 F)body h first:caller_path stop target site body h ->prefix_target(fun p=>stop p||cut p) []body=Some first ->stop first=false ->exists x,caller_path cut first x body h/\caller_path stop target site first x.
Proof.
intros P;induction P;intros Check Before.
- destruct target;cbn[prefix_target]in Check;rewrite H in Check;injection Check as<-;congruence.
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Dec k sh e b))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply after_dec;eassumption].
+destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply after_dec;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(Seq a b))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply after_seq;eassumption].
+destruct(_&&_)%bool in Check;[|discriminate].
destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply after_seq;eassumption|exact B].
- cbn[prefix_target]in Check;rewrite H in Check;cbn[orb]in Check.
destruct(cut(DecCall k sh f args q))eqn:C.
+injection Check as<-;exists s;split;[apply at_mark;exact C|eapply after_bind;eassumption].
+destruct(IHP Check Before)as(x&A&B);exists x;split;[eapply after_bind;eassumption|exact B].
Qed.
End Qbss.
Module Qbst.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbsl QXE QT QU Qao QaG QaM QQ Qac QjF QJ Qa5 QN Qf3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Access.
Context {F:Type} (ev:word 64).
Definition Yh8E(s t:state 64 F):=YF s ev ->YF t ev/\spendable t ev<=spendable s ev.
Lemma Yh8F s:Yh7l Yh8E s s.
Proof. intros E;split;[exact E|reflexivity]. Qed.
Lemma Yh8G s u t:Yh7l Yh8E s u->Yh7l Yh8E u t->Yh7l Yh8E s t.
Proof. intros A B E;destruct(A E)as(Eu&I);destruct(B Eu)as(Et&J);split;[exact Et|eapply N.le_trans;eassumption]. Qed.
Lemma Yh8H root(start:state 64 F):mapped start->YH ev->Yh7m Yh8E root start(strlit "charge_gas").
Proof.
intros M Fr s args p ls rt t val(vs&Args&Look&Clock)R Run.
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(proj1 M)as Code.
assert(C:code s=Yi)by(change(code(set_locals ls(dec_clock s))=Yi);rewrite(YlT _ _ _ _ R);exact Code).
assert(D:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context[if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as[[amount]| |];try discriminate Ty;injection Look as<- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "amount")amount)by(change(FLOOKUP(FEMPTY|+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).
change(Yh8E s t);intros E.
destruct(YI6 entry t ev val E Run)as(G&_).
split;[unfold YF;rewrite G;exact E|].
pose proof(YfJt entry t ev amount val Me Fr E A Run)as Debit.
change(spendable t ev+w2n amount=spendable s ev)in Debit;lia.
Qed.
Definition Yh8I(f:mlstring):bool:=existsb(fun x=>bool_decide(x=f)) (List.map strlit["stack_pop";"to_address_masked";"extend_memory_cost2";"is_warm_address"]).
End Access.
End Qbst.
Module Qbsu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgS Qbsl QbI8 Qbst QZ QT QqB Qsz QDD Qaa Qao QaG QgY QQ Qac QjF Qab QN Qa3 Qf3 Qe8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yh8J {F} root(start:state 64 F)ev f:mapped start ->YH ev ->Yh8I f=true ->Yh7m(Yh8E ev)root start f.
Proof.
intros M Fr Name x args body ls rt z v En At Body.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 Mx)as C;change(code x=Yi)in C.
change(Yh8E ev en z);intro Ev.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En QDD.YeVe)as ->.
destruct(YDO en ev 16 Mx Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YFR en z ev sp v Ev Sp Body)as(G&_&Words).
split;[unfold YF;now rewrite G|].
unfold spendable,Ybn,Yl;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
- assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
split;[unfold YF;rewrite(proj1(Yxl en z ev v C Ev ltac:(lia)Body));exact Ev|].
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl en ev i).
{ intros i I;unfold Yl;apply(proj2(Yxl en z ev v(proj1 Mx)Ev ltac:(lia)Body));rewrite Yo by lia;lia. }
rewrite(YO4 en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(Yl en ev 32)as[len]eqn:R.
destruct(YSA en z ev len v C Ev R Body)as(W&G).
split;[unfold YF;now rewrite G|unfold spendable,Ybn,Yl;now rewrite W].
- assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Has:@YaXj F(Yh guestFn_htab_has)).
{ eapply(@YCb F _(fun s=>s) (fun f=>bool_decide(f=strlit "htab_find_leaf") ||bool_decide(f=strlit "memeq"))%bool);[|vm_compute;reflexivity].
intros f Good;apply Bool.orb_true_iff in Good as[G|G];apply bool_decide_spec in G;subst f.
- eapply(YafE _[(strlit "t",One);(strlit "key",One)]guestFn_htab_find_leaf One);[vm_compute;reflexivity|exact YzD].
- eapply(YafE _[(strlit "a",One);(strlit "b",One);(strlit "n",One)]guestFn_memeq One);[vm_compute;reflexivity|exact YZx]. }
assert(Warm:@YaXj F(Yh guestFn_is_warm_address)).
{ eapply(@YCb F _(fun s=>s) (fun f=>bool_decide(f=strlit "htab_has")));[|vm_compute;reflexivity].
intros f G;apply bool_decide_spec in G;subst f;eapply(YafE _[(strlit "t",One);(strlit "key",One)]guestFn_htab_has One);[vm_compute;reflexivity|exact Has]. }
pose proof(Warm en z _ C Body)as Eq.
change(Yj z=Yj en)in Eq.
change(YF(Yj z)ev/\spendable(Yj z)ev<=spendable en ev).
rewrite Eq;split;[exact Ev|reflexivity].
Qed.
End Qbsu.
Module Qbsv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnC Qbc QgS Q73 QCi QNq QN5 QbYY QBj QZ QT QqB QdZ Qcl Qaa Qao Qb9 Qbo QbE Qfs QsY Qqh QAe QQ Qjy QfP Qff Qac QJ Qaj Qbu QlW Qly QN Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition Y6q(p:prog 64):=match p with|Seq _(DecCall k _ _ _ _)=>bool_decide(k=strlit "dl") |_=>false end.
Definition Yh8K f0:=before_mark Y6q(Ydw(Yh f0)).
Definition Yh8L f:=YIQ f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked").
Lemma Yh8M f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yjp(fun _=>false)(effect_function Yh8L 5)(Yh8K f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylr o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeR ev rec a) (Hand:Ye9 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yae x ev/\YZ x).
Lemma Yh8N(e y:state 64 F)f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->Live e ->evaluate(Yh8K f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlS x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXk o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold YpI;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
refine(YBB _ e Live T _(Yp0 _ _ Live T Yh8L _ M 5)M(fun _=>false)_ _(Yh8M f0 Kind)e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yh8L in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;split.
*exact(YgQm o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
*exact(YgQm o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(Ywr _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMB o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
Qed.
End Prefix.
End Qbsv.
Module Qbsw.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc QgS Qbsv QzC QNz QBj QT QqB Qem Qcl Qaa Qao QaI Qb9 Qbn QsY Qqh QAe QQ Qjy QfP Qff Qac QJ Qaj Qbu QlW QN Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition YmP {F}(o:state 64 F)ev rec(x:state 64 F):=rjbL o ev rec x/\YdK x ev.
Lemma Yh8O {F} stmt(e y o:state 64 F)ev rec r:Yjp Yni(effect_function Yh8L 5)stmt=true ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YmP o ev rec e ->evaluate(stmt,e)=(r,y) ->YaZ r ->YmP o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=YmP o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _(I&L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(YsK x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(YBB _ e Q T _(Yp0 _ _ Q T Yh8L _ M 5)M Yni _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yh8L in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(YkU _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(Yff7 _ e ev rec M Fe Gap site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YSA(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybt _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact(conj Ix Len)].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
pose proof(YkU _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(Ywr _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(Yff7 _ e ev rec M Fe Gap site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxl(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
split.
2:{ apply(YsK x z ev Len);apply Mem;left;rewrite Yo by lia;lia. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
- intros q Sp x r0 z At(Ix&Len)Body Fl;destruct q;try discriminate Sp.
split;[exact(YfxF x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl)|].
apply(YsK x z ev Len).
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e0)as[[[dst]| |]|]eqn:A,(eval x e1)as[v|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sp Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Body))).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;cbn in In;destruct In as[<-|[<-|[]]];discriminate.
Qed.
Lemma YIY {F}(o x y:state 64 F)ev rec:Yx y=Yx x ->YmP o ev rec x ->YmP o ev rec y.
Proof.
intros E(I&L);split;[exact(rjbL_data o x y ev rec E I)|].
apply(YsK x y ev L);now rewrite(f_equal fst E:memory y=memory x).
Qed.
Lemma Yh8P {F}(h y o:state 64 F)ev rec f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YmP o ev rec h ->evaluate(Yh8K f0,h)=(None,y) ->YmP o ev rec y.
Proof.
intros Kind M Fr Gap H E.
assert(Check:Yjp Yni(effect_function Yh8L 5)(Yh8K f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8O _ h y o ev rec None Check M Fr Gap H E Logic.I).
Qed.
End Qbsw.
Module Qbsx.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaq QaM Qa5u QJ Qab QN.
Open Scope N_scope.
Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yj y=Yj x ->P x ->P y.
Definition Yh8Q root(start:state 64 F)f:=forall site s args p ls rt t v,YN site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->P t.
Local Opaque evaluate Yi.
Lemma Yh8R root(start:state 64 F)allow(env:forall f,allow f=true ->Yh8Q root start f)p:straight_gas allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn[straight_gas];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as<-;trivial.
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run;[discriminate|].
intro Ps;eapply IHp2;[exact B|eapply reached_child;[exact R|apply seq_right_run,Run]|exact E|].
eapply IHp1;[exact A|eapply reached_child;[exact R|apply seq_left_run]|exact Run|exact Ps].
- intros H s t R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ At E)|exact(IHp2 B _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate.
intros H s t R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0)eqn:Clock;[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate.
destruct(negb _)eqn:Shape;[discriminate|];injection E as<-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,Clock]]).
intro Ps;refine(Data u(set_locals(locals s)u)eq_refl(env m H _ s l body ls rt u _ _ R Ps Enter Run));split;reflexivity.
Qed.
Lemma prefix_price_sound root(start:state 64 F)allow(env:forall f,allow f=true ->Yh8Q root start f)mark target u p s:caller_path mark target u p s ->prefix_gas mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn[prefix_gas]in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply(Data s);[reflexivity|exact Ps]].
- cbn[prefix_gas]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply Yh8R;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn[prefix_gas]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply(Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End Qbsx.
Module Qbsy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbYf Qbbr QbWk Q7I QbcB QPb QYM Qbd3 QXm QbdY QbYd QSu QbYr Qas QT Q0w QDd Qe0 QbW Qao QaE QaU Qml QQ QeY Qac Qaq QJ Qab Qly QN QCI Qak QAR QbS4 Qar Qa6.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Yh8S(h:S)f0 ev rec:=forall site f args x p ls rt val z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->YN site f args ->reached(Ydw(Yh f0))h site x ->Live ev rec(ev+n2w 112)%w x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec(ev+n2w 112)%w z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Lemma Yh8T h f0 ev rec: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->YgRv s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Ygc5 bs pl rows n bo arr tx log buf msg fence first h f0 ev -> (forall site args x p ls rt v z,YaC x ev rec ->Ye0 x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydw(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGc bs tx(set_locals ls(dec_clock x)) ->(forall q,w2n rec<=w2n q ->memory z q=memory x q)) ->Yh8S h f0 ev rec.
Proof.
intros Kind H Before After Arena M Fr Gap Stack Init Safe Price Lookup.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(Ydw(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YGc bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygc7 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGu(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YfX opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgRX opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhu opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y82 x ev ls Fr(proj2(proj2 I0))).
exact(YgR0 opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YLl bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6N s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgRd x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|intros q Q;apply High;pose proof(YcS x ev rec(proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yq4 s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjt,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydw(Yh f0))h Yjt en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y4q en z val(fun y=>Live ev rec a y/\(forall q,w2n rec<=w2n q ->memory y q=memory x q))Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru);split.
-- exact(YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(YcS s ev rec Stack);lia].
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjt en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp).
Qed.
End Loss.
End Qbsy.
Module Qbsz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsw QCi Qbbr QzC QbWk Q7I QbcB QPb Qbsx Qbsy QI2 Qbst QbYd QSu QN5 QbYY Qxd Qas QNz QZ QT QbW Qem Qaa Qao QaE QaU QdH QaM QAe QQ Qa5u QJ Qab Qaj Qly QN Qa3 Qf3 QHV Qa6.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh8U h f0 ev rec target x u p:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh8S s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->reached(Ydw(Yh f0))h p x ->caller_path Yun target u p x ->prefix_gas Yun middle_calls p=true ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\ (forall o,YmP o ev rec x ->YmP o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YIa x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypk x0 z ev ->(Links ev x0/\Tables x0/\Ymq s x0 ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x0 z ev msg Saved(YSl x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\ (forall o,YmP o ev rec x ->YmP o ev rec y)).
refine(prefix_price_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E(Ly&Y&V);split.
+exact(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Ly).
+split;[|intros o View;exact(YIY o y z ev rec(f_equal(@Yx _)E)(V o View))].
change(spendable(Yj z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgQm s bs tx msg fence first ev rec a Fr Gap Cls(fun w=>Links ev w/\Tables w/\Ymq s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(Ywr _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(YkU _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Ywr _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(Yff7 _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh8H ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIZ _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yo;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybn,Yl;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(YsK y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
End Loss.
End Qbsz.
Module Qbt0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsv QCi Qbbr QbWk Q7I QbcB QPb QI2 QbYd QSu QN5 QDp Qas QZ QT QbW Qao Qbo QbE QaE Qqh QdH Qml QaM QQ Qab Qaj Qly QN Qa53 Qar Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Yh8V {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->exists t,evaluate(before_mark mark p,s)=(None,t) /\Yj t=Yj u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as(t&Tail&Mem).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite H0.
destruct(bool_decide _)eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
- cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as(t&Tail&Mem);destruct H0 as(vs&Args&Look&Cl).
cbn[before_mark];rewrite H,evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh8W start0 kb0 h f0 ev rec u: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->caller_path Y6q(after_access(Ydw(Yh f0)))u(Ydw(Yh f0))h ->Live ev rec(ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Seed Walk.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YIa x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymq s x ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x z ev msg Saved(YSl x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yh8V _ _ _ _ _ Walk)as(y&Run&E).
refine(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After(f_equal(@Yx _)(eq_sym E))(f_equal(@memaddrs _ _)(eq_sym E))(f_equal(@be _ _)(eq_sym E))_).
refine(Yh8N s bs tx msg fence first ev rec a Fr Gap Cls(fun x=>Links ev x/\Tables x/\Ymq s x ev msg)Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyt _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC7 s h H));split;auto|].
exact(YP2 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbt0.
Module Qbt1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qbsr Qbsv Qao Qbo QaG QaM QQ Qly Qf3 Qa53 QHV.
Open Scope N_scope.
Lemma Yh8X {F} target(x:state 64 F)body h:caller_path Yun target x body h ->prefix_target(fun p=>YgC p||Yun p) []body=Some target ->YgC target=false ->caller_path Yun(Ydw target)x(Ydw body)h.
Proof.
intros Path;unfold Ydw;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target YgC Yun orb]in Test.
cbn[before_mark YgC];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target YgC Yun orb]in Test.
destruct(_&&_)%bool in Test;[|discriminate].
cbn[before_mark YgC];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(YgC(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Lemma Yh8Y {F} (s w:state 64 F)ev tail:mapped s ->YH ev ->YF s ev ->Y6q tail=true ->caller_path Y6q tail w(Y44 tail)s ->spendable w ev+100<=spendable s ev.
Proof.
intros M Fr E Hit Path.
  assert(P:caller_path Yun(request_site Skip)w(Y44(request_site Skip))s).
{ unfold Y44,Yaoe in*.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
match goal with H:caller_path _ _ _(Seq _ _)_|- _=>inversion H;subst end;[discriminate|].
eapply after_seq;[reflexivity|eassumption|].
match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_|- _=>inversion H;subst end;[discriminate|].
eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|].
match goal with H:caller_path _ _ _(Seq(Call _ _ _)_)_|- _=>inversion H;subst end.
{ destruct tail;first[discriminate Hit|discriminate H]. }
eapply after_seq;[reflexivity|eassumption|].
match goal with H:caller_path _ ?t _ ?t _|- _=>inversion H;subst;try congruence end.
apply at_mark;reflexivity. }
destruct(Yh8D _ _ _ _ _ M Fr E P)as(u&Q&_&_&Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
End Qbt1.
Module Qbt2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsu Qbsv Qbsw Qbss Qbsl Q7I QPb Qbsz Qbt0 Qbsy Qbst Qbt1 QbYd QSu QDp Qas QawU QT QbW Qem Qao Qbo QaG Qfo QbE QaE Qml QaM QQ Qa5u Qac QJ Qab Qaj Qly QN Qf3 Qa53 QHV QR3 Qar.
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
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh8Z start kb h op ev rec x:let f0:=Yax op in let body:=Yh f0 in let pre:=Ydw body in(op=244 \/op=250) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yh8S s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->caller_path Yun(request_site(YP1 body))x body h ->Live ev rec(ev+n2w 112)%w x/\spendable x ev+100<=spendable s ev/\ (YdK s ev ->YmP s ev rec x).
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target(fun p=>YgC p||Yun p) []body=Some(request_site(YP1 body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh8X _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target(fun p=>Yun p||Yaog p) []pre=Some(Y44(after_access pre)))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ P A eq_refl)as(u&Early&Rest).
assert(Pre:prefix_gas Yaog Yh8I pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh7o(Yh8E ev) (Yh8F ev) (Yh8G ev)_ _ _(fun f=>Yh8J(before_mark Yaog pre)h ev f Mh Fr)_ _ _ _ _ Early Pre(reached_root _ _))as Kept.
destruct(Kept E)as(Eu&I).
change(spendable u ev<=spendable(Yj h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:Y6q(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target(fun p=>Y6q p||Yaog p) []pre=Some(Y44(after_access pre)))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target(fun p=>Yun p||Y6q p) []pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Yun(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ P B Off)as(v&Init&Walk).
destruct(YWk _ _ _ _ _ _ _ Init A2 eq_refl)as(w&Entry&Debit).
assert(u=w)by exact(Y09 _ _ _ _ _ _ Early Entry);subst w.
pose proof(Yh8Y u v ev _(path_mapped _ _ _ _ Mh Visit)Fr Eu Mark Debit)as Fee.
pose proof(Yh8W s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
assert(Check:prefix_gas Yun middle_calls(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(Yh8U s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec _ v x _ Mh Fr Gap Stack Before After Writers(cut_path_reaches _ _ _ _ _ Init)Walk Check V)as(L&J&Keep).
split;[exact L|split;[lia|]].
intros Len;apply Keep.
destruct(Yh8V _ _ _ _ _ Init)as(y&Eval&Same).
apply(YIY s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
refine(Yh8P h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(YIY s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End Qbt2.
Module Qbt3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import Qcx QZ QT Qag Q7o QEC Qav Qck Qao Qb9 Qbo QbA QaG QaM QQ Qjy Qbe5 Qaf QJ Qly QN Qa3 Qf3 Qcs Qa6.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Definition Yh8a op:=before_mark YgC(YgdK op).
Lemma Yh8b {F} op(s t:state 64 F)ev: (op=244 \/op=250) ->code s=Yi ->YF s ev ->evaluate(Yh8a op,s)=(None,t) ->YF t ev/\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbRk(Ywn[72])(fun _ _=>false)YIQ(Yh8a op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:Yqo(Yh8a op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")Ynj(Yh8a op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yap _ _(proj1 active_writer_table)(Yh8a op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:Yft(Yh8a op)s addr).
{ apply(YbRl(Ywn[72])(fun _ _=>false)YIQ _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(YeP Y3c YIQ setup_reads_only u f args b ls rt(YJ _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaU Y3c YIQ setup_reads_only _(set_locals ls(dec_clock u))_ st(YJ _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(YBC _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i&w& [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(YhE(Yh8a op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.
Lemma Yh8c {F} op target(site s:state 64 F)ev: (op=244 \/op=250) ->mapped s ->YF s ev ->caller_path YgC target site(YgdK op)s ->spendable site ev=spendable s ev.
Proof.
intros Kind M Ev Path.
destruct(YfM _ _ _ _ _ Path)as(z&Run&Same).
destruct(Yh8b op s z ev Kind(proj1 M)Ev Run)as(_&Keep).
unfold spendable,Ybn,Yl;rewrite<-(f_equal fst Same:memory z=memory site).
rewrite !Keep by(intro E;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
End Qbt3.
Module Qbt4.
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
Import Qlk Qbsw QLz QzC Qbt3 Qcx QiH Qao QaY Qqh QaM QQ Qbd Qac Qbe5 Qaz QJ Qly QN SiteEm QG Qap Qf3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yh8d {F}(start s t o:state 64 F)ev rec args:mapped start ->reached QG.entry_call start(discard "extend_memory" args)s ->YH ev ->w2n rec+104<=w2n ev ->YmP o ev rec s ->evaluate(discard "extend_memory" args,s)=(None,t) ->mapped t/\YmP o ev rec t/\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap View Call.
pose proof View as(((St&_) &Buf&Arena) &Len).
assert(Stack:Yid s ev rec)by exact(conj St Len).
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(YI _ _ _ _ Call Ms)|].
destruct(YaB YE(discard "extend_memory" args)s)as(j&W).
destruct(YBE s t _ _ j Call W)as(vs&p&ls&rt&rv&z&grade&Args&Look&Body&_& -> &_).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:QJ.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(YdIY QG.entry_call start _(proj1 M)eq_refl Hit)as(amount&Arg&Small&_).
destruct(Y12 start s ev rec M Fr Gap _ z amount rv Hit Ms(conj Stack(N.le_refl _)) (proj1 Stack)Buf Arena Arg Small Body)as((_&Aligned) &Pay).
split;[split;[|exact Aligned]|exact Pay].
exact(YGO start s z o(discard "extend_memory" args)ev rec args _ _ _ _(proj1 M)At(conj eq_refl eq_refl)Ms Fr Gap(proj1 View)Enter Body Logic.I).
Qed.
Lemma Yh8e {F} op(o s t:state 64 F)target ev rec: (op=244 \/op=250) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YmP o ev rec s ->caller_path YgC target t(YgdK op)s ->YmP o ev rec t/\spendable t ev=spendable s ev.
Proof.
intros Kind M Fr Gap View Walk.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as E.
split;[|exact(Yh8c op _ t s ev Kind M E Walk)].
destruct(YfM _ _ _ _ _ Walk)as(y&Eval&Same).
apply(YIY o y t ev rec(eq_sym Same)).
refine(Yh8O _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End Qbt4.
Module Qbt5.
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
Import Qlk QLz QzC QT QiH Qao QaG QbE QaY QaM QQ Qbd Qac Qaz QJ QN SiteEm QG Qap Qf3 Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yh8f {F}(start s t:state 64 F)ev rec args:mapped start ->reached QG.entry_call start(discard "extend_memory" args)s ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Yae s ev ->YZ s ->evaluate(discard "extend_memory" args,s)=(None,t) ->mapped t/\YF t ev/\spendable t ev<=spendable s ev.
Proof.
intros M At Fr Gap Stack Buf Arena Call.
pose proof(path_mapped _ _ _ _ M At)as Ms.
split;[exact(YI _ _ _ _ Call Ms)|].
destruct(YaB YE(discard "extend_memory" args)s)as(j&W).
destruct(YBE s t _ _ j Call W)as(vs&p&ls&rt&rv&z&grade&Args&Look&Body&_& -> &_).
assert(Tick:clock s<>0)by(intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite Args,Look,Z in Call;discriminate).
assert(Enter:QJ.entry_call s(strlit "extend_memory")args p ls rt)by(exists vs;auto).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Enter))as Hit.
destruct(YdIY QG.entry_call start _(proj1 M)eq_refl Hit)as(amount&Arg&Small&_).
destruct(Y12 start s ev rec M Fr Gap _ z amount rv Hit Ms(conj Stack(N.le_refl _)) (proj1 Stack)Buf Arena Arg Small Body)as((((E&_) &_) &_) &Pay).
exact(conj E Pay).
Qed.
End Qbt5.
Module Qbt6.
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
Import QfI QzC QT QU Qgz Qem Qao QaM Qbd QbL QJ Qaj Qly QN Qa3 QHV.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yh8g {F} target(site s:state 64 F)tail:code s=Yi ->caller_path YgC target site(request_site tail)s ->exists x request,caller_path YgC target site(Yaol tail)x/\ reached(request_site tail)s(Yaol tail)x/\ Ya x(strlit "gw")request/\Yx x=Yx s.
Proof.
intros C Path.
unfold request_site in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(YfD _ Sv)as(request& ->).
pose proof Enter as(vs&Args&Look&Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(YtZ 1 _ Check _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Same].
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End Qbt6.
Module Qbt7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbsw Qbf3 Qbsp Qbsq Qcx QZ QT QU Qao QaI Qam QaG Qfo Q2a QaM QQ QJ Qly Qa55 QN Qa3 Qf3 QHV Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition Yh8h:prog 64:=DecCall(strlit "started")One(strlit "generic_call") []Skip.
Lemma Yh8i {F}(s site:state 64 F)target tail:caller_path YgC target site(Yaol(Seq Yaor tail))s ->exists paid rest,caller_path YgC target site(Seq Yaor tail)paid/\ evaluate(Yaor,paid)=(None,rest) /\caller_path YgC target site tail rest/\ caller_path YgC Yh8h paid(Yaol Yh8h)s/\ caller_path YgC Yh8h rest(Yaol(Seq Yaor Yh8h))s/\ reached(Yaol(Seq Yaor tail))s tail rest.
Proof.
intros Path;unfold Yaol in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(Y3i _ _ _ _ _ _ P eq_refl)as(paid&Charge&More).
destruct(Y3i _ _ _ _ _ _ More eq_refl)as(rest&Store&Exit).
exists paid,rest;split;[exact More|split;[exact Store|split;[exact Exit|]]].
split.
- eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply after_seq;[reflexivity|exact Charge|apply at_mark;reflexivity].
- split.
+eapply after_bind;[reflexivity|exact Enter|exact Call|exact Sv|reflexivity|].
eapply after_seq;[reflexivity|exact Charge|].
eapply after_seq;[reflexivity|exact Store|apply at_mark;reflexivity].
+unfold Yaol.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Store)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Charge)].
eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh8j(s site o:S)op ev rec request gas:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->w2n rec+104<=w2n ev ->YmP o ev rec s ->caller_path YgC(Y6Q body)site(Yaol(YP1 body))s ->eval site YIw=Some(ValWord gas) ->exists rest,caller_path YgC(Y6Q body)site(YOd body)rest/\ reached(Yaol(YP1 body))s(YOd body)rest/\ YmP o ev rec rest/\spendable rest ev+w2n gas=spendable s ev.
Proof.
intros body Kind M Fr Act Req Gap View Path Field.
assert(Shape:YP1 body=Seq Yaor(YOd body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Path.
destruct(Yh8i _ _ _ _ Path)as(paid&rest&Walk&Store&Exit&ToPaid&ToRest&Visit).
destruct(Yh8B _ _ _ _ _ _ M Fr Act Req ToPaid)as(u&child&Stop&Mcg&_&E&Debit).
assert(u=paid)by(inversion Stop;subst;try discriminate;reflexivity);subst u.
rewrite<-Shape in Walk.
assert(Stable:preserves_to YgC(strlit "mcg")(YP1 body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen;unfold YIw in Field;cbn[eval]in Field;rewrite Seen in Field;injection Field as<-.
exists rest;split;[exact Exit|split;[rewrite Shape;exact Visit|]].
split.
- destruct(YfM _ _ _ _ _ ToRest)as(y&Eval&Same).
apply(YIY o y rest ev rec(eq_sym Same)).
refine(Yh8O _ s y o ev rec None _ M Fr Gap View Eval Logic.I).
vm_compute;reflexivity.
- destruct(Yuq _ _ _ _ Store)as(v&V).
destruct(Yaos _ _ _ _ V)as(a&b&_&_& ->).
destruct(YbQ _ _ _ _ _ _(YdJ paid _ ev 184 E)V Store)as(_&_&Keep).
rewrite<-Debit;unfold spendable,Ybn,Yl.
rewrite !Keep by(intro H;apply YdC in H;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
End Qbt7.
Module Qbt8.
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
Import Qbsw Qbss Qbt4 Qbrr Qbt6 Qbsp Qbt7 QZ QT QU Qgz QbW Qem Qao Qfo Qws Q2a QaY QaM QQ Qbd Qac Qbe5 Qqp QJ Qly Qa55 QY QN QG Qa3 Qf3 QHV Qk5 QR3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yh8k(start a h t:S)op ev rec ret:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(panSem.Return ret),t) -> (forall x,caller_path Yun(request_site(YP1 body))x body h ->YmP a ev rec x/\spendable x ev+2<=spendable a ev) -> (forall en mid gas,reached body h Ybl en ->Ymv en ->Ya en(strlit "gas")gas ->YaC en ev rec ->Yei a en ev rec ->YdK en ev ->spendable en ev+w2n gas+2<=spendable a ev ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yms a mid ev rec) ->Yms a t ev rec.
Proof.
intros body Kind M At Fr Gap Run Before Launched.
refine(Yh7z op a h t ev rec ret Kind(path_mapped _ _ _ _ M At)Fr Gap Run _ Launched).
intros site pre gas Path Exec Data Field.
assert(Cut:prefix_target(fun p=>YgC p||Yun p) []body=Some(request_site(YP1 body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(Yh8g _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.
pose proof(YIY a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(Yh8j u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Field)as(rest&More&R&Vr&Debit).
assert(Shape:YOd body=Seq(discard "extend_memory"[Y4t])(YgdK op))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y3i _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(Yh8d start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(Yh8e op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybn,Yl;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
Qed.
End Qbt8.
Module Qbt9.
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
Import Qap Qaz QT QN Qam.
Open Scope N_scope.
Import QU Qao Qa3 Qoa QkN Qa6 QaZ Qpm Qsu QmO QJ QCe Qab Qk5 QfP Qlh.
Local Opaque evaluate Yi.
Import QbDx Qlk.
Theorem Yh8l {F}(s t:state 64 F)ev empty err gas:Ya s(strlit "gas")gas ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybl,s)=(Some(Exception evm_tag err),t) ->exists u last branch,Ya u(strlit "gas")gas/\ (branch=YR8 \/branch=snd YyH) /\ reached Ybl s branch u/\ evaluate(branch,u)=(Some(Exception evm_tag err),last) /\Yj t=Yj last/\globals u=globals s/\ (forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Gas Code Ev Empty Run.
pose proof(reached_root Ybl s)as Root;rewrite begin_generic_shape in Run;change(reached Ybl s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YF7(Dec(strlit "msg")One(Ybb(strlit "ev")112)Yap6)))s)in Root.
destruct(Yd6Y true _ _ _ _ _ _ err Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YGY YF7 _ x z err Code ltac:(vm_compute;reflexivity)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcNJ x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yd6Y true _ _ _ _ _ _ err Body)as(v&last&V&Tail&End2).
destruct(QkN.YTn _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
assert(Loc:locals y=locals x).
{ destruct(YaB YE YF7 x)as(k&W).
destruct(YBE x y _ _ k Clear W)as(vs&p&ls&sh&rv&post&j&Args&Lookup&Call&_& -> &_).
reflexivity. }
assert(Amt:Ya u(strlit "gas")gas).
{ unfold Ya,u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(strlit "gas"=strlit "msg"));[discriminate|];destruct(decide(strlit "gas"=strlit "empty"));[discriminate|exact Gas]. }
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Ybb(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YWZ(snd YyH),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YWZ,u))as[[r|]mid]eqn:Guard.
2:{ destruct(YapY _ _ Guard)as(-> &_).
exists u,last,(snd YyH);split;[exact Amt|split;[now right|split]].
- exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold YWZ in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YyH)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,YR8;split;[exact Amt|split;[now left|split]].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YyH))YR8 panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End Qbt9.
Module QbtA.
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
Import asm.
Import QbsH QZ QU Qsu QCe Ql9 QbW Qao QaN Qam QaG Q62 QbDs QaY Qqh QQ QuO Qac Qcn QJ Qab QN Qa3 Qf3 Qk5 Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qbt9 QbYg QbDx QAf QAU QfP Qar Ql3 Qaa.
Lemma Yh8m {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->Ya7 s ev rec ->evaluate(YKe,s)=(Some(Exception evm_tag rv),t) ->spendable t ev=spendable s ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Run.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(Seq(discard "stack_push" args)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(Exception evm_tag rv),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(discard "stack_push" args,s))as[[r|]u]eqn:Call.
- injection Run as -> ->.
destruct(YcMk s t args ev rv M Fr Ev(YeqY _ _ Stack)Call)as(_&_&Data).
unfold spendable,Ybn,Yl;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;discriminate.
Qed.
Lemma Yh8n {F}(s t:state 64 F)ev rec rv gas:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ya s(strlit "gas")gas ->evaluate(YR8,s)=(Some(Exception evm_tag rv),t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Fr Gap Stack Gas Run.
assert(Is:YdO s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YGY(Yvo 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGY(Yvo 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGY Yqz _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(Yfx9 s u s ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfx9 u v s ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfxA v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yh8m w t ev rec rv(YI _ _ _ _ Cond Mv)Fr(proj1(proj1 Iw))Push).
refine(N.le_trans _ _ _(Yh6t v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond)_).
destruct(YapA _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(YapA _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybm _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Ya in Gas,Amt;rewrite Gas in Amt;injection Amt as<-.
unfold spendable,Ybn,Yl in*.
rewrite Other,Other,(Keep(ev+n2w 192)%w)by(intro E;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite Total,Reg;pose proof(YayK reg gas);lia.
Qed.
Theorem Yh8o {F}(s t:state 64 F)ev rec flag gas:mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ya s(strlit "gas")gas ->evaluate(Ybl,s)=(Some(Exception evm_tag flag),t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros M Ga Fr Gap Sx Gas Run.
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(Yh8l s t ev empty flag gas Gas(proj1 M)Ev Empty Run)as(u&last&branch&Amount&Kind&At&Branch&End&Gl&Mem).
assert(Iu:YdO s u ev rec).
{ apply(Yfx8 s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykh List.In]in In|-*;tauto. }
assert(Keep:forall i,i=64 \/i=192 ->Yl u ev i=Yl s ev i).
{ intros i I;apply Mem;intros j J E;cbn[List.In]in J;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
change(spendable(Yj t)ev<=spendable s ev+w2n gas);rewrite End.
destruct Kind as[->| ->].
- refine(N.le_trans _ _ _(Yh8n u last ev rec flag gas(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Amount Branch)_).
unfold spendable,Ybn;rewrite !Keep by auto;lia.
- assert(Gu:YZ u)by(unfold YZ,YaI in*;rewrite Gl;exact Ga).
assert(Ar:child_arena u rec).
{ destruct Gu as(hp&fp&top& (_&Fp&T) &_&_&_&Ord&_).
destruct(proj1 Iu)as(_& (b&cap&top1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YgR1 u last rec flag(path_mapped _ _ _ _ M At)Gu Ar Branch)as(_&Words).
assert(Same:forall i,i=64 \/i=192 ->Yl last ev i=Yl u ev i).
{ intros i I;apply Words;right;rewrite Yo by(destruct Fr as(_&Rf&_);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia. }
change(spendable last ev<=spendable s ev+w2n gas).
unfold spendable,Ybn;rewrite !Same,!Keep by auto;lia.
Qed.
End QbtA.
Module QbtB.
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
Import asm.
Import QbI6 QZ QT QU Qsu QCe Qgz Ql9 QbW Qem Qao QaN Qam QaG Q62 QbDs Qqh QQ QuO Qac QJ Qab QN Qf3 Qk5 Qa6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbtA QbYg Qbso Qbrs QbDx QfP Qar Ql3 Qaa.
Lemma Yh8p {F}(s t:state 64 F)ev rec rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->evaluate(YR8,s)=(Some(Exception evm_tag rv),t) ->Yl t ev 32=Yl s ev 32.
Proof.
intros M Fr Gap Stack Run.
assert(Is:YdO s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
destruct(YGY(Yvo 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGY(Yvo 72 "reservoir")_ u t rv(proj1(YI _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YGY Yqz _ v t rv(proj1(YI _ _ _ _ B(YI _ _ _ _ A M)))ltac:(vm_compute;reflexivity)End)as(w&Cond&Push).
pose proof(Yfx9 s u s ev rec(YfH(strlit "ev")64)(Op Add[Ybb(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yfx9 u v s ev rec(YfH(strlit "ev")72)(Op Add[Ybb(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YI _ _ _ _ B(YI _ _ _ _ A M))as Mv.
pose proof(YfxA v w s ev rec Mv Fr Gap Iv Cond)as Iw.
rewrite(Yff2 YKe w t ev rec 2 _ reject_push_effect(YI _ _ _ _ Cond Mv)Fr Gap(proj1 Iw)Push eq_refl).
rewrite(Yh7t v w ev Mv Fr(proj1(proj1(proj1 Iv)))Cond).
destruct(YapA _ _ _ _ A)as(e&reg&g&Act&Amt&Reg&Total&Keep).
destruct(YapA _ _ _ _ B)as(e' &_&_&Act' &_&_&_&Other).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
rewrite(proj2(Ybm _ _ _ _ A)),Ev in Act';injection Act' as<-.
unfold Yl;rewrite Other,Keep by(intro E;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
Qed.
Theorem Yh8q {F}(a s t:state 64 F)ev rec flag gas:mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Ya s(strlit "gas")gas ->Yei a s ev rec ->YdK s ev ->spendable s ev+w2n gas<=spendable a ev ->evaluate(Ybl,s)=(Some(Exception evm_tag flag),t) ->Yr1 a t ev rec.
Proof.
intros M Ga Fr Gap Sx Gas Obs Len Budget Run.
assert(Ar:child_arena s rec).
{ destruct Ga as(hp&fp&top& (_&Fp&T) &_&_&_&Ord&_).
destruct Sx as(_& (b&cap&top1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto. }
destruct(YfxL s t ev rec flag M Fr Gap Ga Ar Sx Run)as(((Et&Rt&Em&_) &_) &Keep).
split;[exact Et|split;[exact Rt|split;[exact Em|]]].
split;[intros p I;rewrite(Keep p I);exact(Obs p I)|].
split;[|exact(N.le_trans _ _ _(Yh8o s t ev rec flag gas M Ga Fr Gap Sx Gas Run)Budget)].
apply(YsK s t ev Len).
pose proof Sx as((Ev&Cur& (empty&Empty) &Placed) &_).
destruct(YfR4 s t ev empty flag(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
assert(Iu:YdO s u ev rec).
{ apply(Yfx8 s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Ykh List.In]in In|-*;tauto. }
rewrite(f_equal(@memory 64 _)End:memory t=memory last).
transitivity(Yl u ev 32).
- destruct Cases as[->| ->].
+exact(Yh8p u last ev rec flag(path_mapped _ _ _ _ M At)Fr Gap(proj1 Iu)Branch).
+assert(Gu:YZ u)by(unfold YZ,YaI in*;rewrite Gl;exact Ga).
assert(Au:child_arena u rec)by(unfold child_arena;rewrite Gl;exact Ar).
apply(proj2(YgR1 u last rec flag(path_mapped _ _ _ _ M At)Gu Au Branch)).
right;rewrite Yo by(destruct Fr as(_&Rf&_);change(w2n ev+280<=2965299200)in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- apply Mem;intros i I E;cbn[List.In]in I;apply YdC in E;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
End QbtB.
Module QbtC.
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
Import Qbsw Qbss Qbt4 Qbt6 Qbsp Qbt7 QZ QT Qgz QbW Qem Qao Qfo Qws Q2a QaY QaM QQ Qbd Qac Qbe5 QJ Qly Qa55 QY QN QG Qa3 Qf3 QHV Qk5 QR3.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbrs QbtB Qcx QjP QAD QFI QSE QfP Qab Qa5 Qar.
Import extra.
Local Opaque Yh.
Theorem Yh8r(start a h t:S)op ev rec ret:let body:=Yh(Yax op)in(op=244 \/op=250) ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->evaluate(body,h)=(Some(Exception(strlit "EvmErr")ret),t) -> (forall x,caller_path Yun(request_site(YP1 body))x body h ->YmP a ev rec x/\spendable x ev+2<=spendable a ev) -> (forall en,reached body h Ybl en ->YZ en) -> (evaluate(Ydw body,h)=(Some(Exception(strlit "EvmErr")ret),t) ->Yr1 a t ev rec) ->Yr1 a t ev rec.
Proof.
intros body Kind M0 At0 Fr Gap Run Before Arena EarlyFault.
pose proof(path_mapped _ _ _ _ M0 At0)as M.
assert(Cut:prefix_target YgC[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp body))QFI.after_started))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YEM _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(site&last&Path&Site&Bind)];[exact(EarlyFault Early)|].
destruct(Ykr _ _ _ _ _ Path _ _ Bind)as(res&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfM _ _ _ _ _ Path)as(pre&Exec&Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
pose proof Look as Fn;rewrite(YlT _ _ _ _ Site),(proj1 M)in Fn;apply YapC in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Ylp body))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_&&_)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as ->_.
exfalso;refine(Yj1(after_started,_)_(eq_refl:evm_free YeZ after_started=true)_ _ Tail ret eq_refl).
exact(proj1(YI _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
assert(First:List.nth_error(fst(Ylp body))0=Some YIw)by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
destruct(Yh7y site _ _ _ _ _ First Args Look)as(gas&Arg&Gas).
change(Yr1 a(Yj t)ev rec);rewrite Exit.
assert(Paid:YaC site ev rec/\Yei a site ev rec/\YdK site ev/\ spendable site ev+w2n gas+2<=spendable a ev).
{ assert(P0:caller_path YgC(Y6Q body)site body h)by(unfold Y6Q,Ylp;rewrite Cut;exact Path). clear Cut At;rename M into Mh;rename M0 into M;rename At0 into At.
assert(Cut:prefix_target(fun p=>YgC p||Yun p) []body=Some(request_site(YP1 body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
destruct(YWk _ _ _ _ _ _ _ P0 Cut eq_refl)as(x&Early&After).
destruct(Before x Early)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Visit))as Mx.
destruct(Yh8g _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Same).
pose proof(reached_trans _ _ _ _ _ _ Visit Step)as Local.
pose proof(reached_trans _ _ _ _ _ _ At Local)as All.
pose proof(YIY a x u ev rec Same Vx)as Vu.
pose proof(proj1(proj1(proj1(proj1(proj1 Vu)))))as Eu.
destruct(Yh8j u site a op ev rec request gas Kind(path_mapped _ _ _ _ M All)Fr Eu Req Gap Vu Walk Arg)as(rest&More&R&Vr&Debit).
assert(Shape:YOd body=Seq(discard "extend_memory"[Y4t])(YgdK op))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ All R)as Hit.
fold body in Hit,More;rewrite Shape in Hit,More.
destruct(Y3i _ _ _ _ _ _ More eq_refl)as(z&Call&Tail).
destruct(Yh8d start rest z a ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap Vr Call)as(Mz&Vz&Drop).
destruct(Yh8e op a z site _ ev rec Kind Mz Fr Gap Vz Tail)as((((Stack&Obs) &_) &Len) &Final).
refine(conj Stack(conj Obs(conj Len _))).
assert(B:spendable u ev=spendable x ev)by(unfold spendable,Ybn,Yl;now rewrite(f_equal fst Same:memory u=memory x)).
lia.
}
destruct Paid as(Stack&Obs&Len&Pay).
exact(Yh8q a _ mid ev rec ret gas(path_mapped _ _ _ _ M At) (Arena _ At)Fr Gap(YeB site(set_locals ls(dec_clock site))ev rec eq_refl Stack)Gas Obs Len(N.le_trans _ _ _(N.le_add_r _ 2)Pay)Body).
Qed.
End QbtC.
Module QbtD.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbc Qbsv QzC QBj QT QqB Qem Qao Qb9 Qbn QsY QAe QQ Qjy QfP Qff Qac QJ Qaj QlW QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qbst Qbsu QDD QgY QlM Q2k QaG Qf3 Qa3 QZ Qko.
Lemma Yh8s {F}(h t:state 64 F)stmt ev r:Yjp(fun _=>false)(effect_function Yh8L 5)stmt=true ->mapped h ->YH ev ->YF h ev ->evaluate(stmt,h)=(r,t) ->YaZ r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>YF x ev/\spendable x ev<=spendable h ev).
assert(Same:forall x y,Yx y=Yx x ->Q x ->Q y).
{ intros x y E;unfold Q,YF,spendable,Ybn,Yl;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(Same x z E)).
refine(proj2(YBB _ h Q T _(Yp0 _ _ Q T Yh8L _ M 5)M(fun _=>false)_ _ Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At(E&I)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold Yh8L in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At(conj E I)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8H ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Fn)as ->.
exact(Same x z(YbNh(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+apply bool_decide_spec in Cost;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8J _ h ev(strlit "extend_memory_cost2")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yj1(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysy x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8J _ h ev(strlit "stack_pop")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter QDD.YeVe)as ->.
exact(Same x z(YQ0(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+apply bool_decide_spec in Mask;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh8J _ h ev(strlit "to_address_masked")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*destruct Enter as(vs&_&Lg&_);rewrite(proj1 Mx)in Lg.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
- intros;discriminate.
Qed.
Lemma Yh8t {F}(h t:state 64 F)f0 ev r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->YF h ev ->evaluate(Yh8K f0,h)=(r,t) ->YaZ r ->spendable t ev<=spendable h ev.
Proof.
intros Kind;exact(Yh8s h t _ ev r(Yh8M f0 Kind)).
Qed.
End QbtD.
Module QbtE.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qa5u QJ Qab.
Open Scope N_scope.
Import QfP.
Import QT Qb9 Qly Qa53 Qjy.
Definition Yh8u f:=middle_calls f||YIQ f.
Lemma Yh8v f0: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->prefix_gas(evm_free YeZ)Yh8u(after_access(Ydw(Yh f0)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma Yh8w f:Yh8u f=true ->f<>strlit "charge_gas" ->YeZ f=true.
Proof.
intros N Diff;unfold Yh8u in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[]]]]];try contradiction;vm_compute;reflexivity.
- unfold YIQ in N;apply Ym0 in N.
assert(C:List.forallb YeZ YcNx=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _)C f N).
Qed.
End QbtE.
Module QbtF.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaq QaM Qa5u QJ Qab QN.
Open Scope N_scope.
Import Qaf Qbsx QfP.
Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yj y=Yj x ->P x ->P y.
Context(root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->Yh8Q P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,YN site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate Yi.
Lemma Yh8x p:straight_gas allow p=true ->forall s t err,reached root start p s ->evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn[straight_gas];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run.
+injection E as -> ->;exact(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))E(Yh8R P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
- intros H s t err R E;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]| | ]|]eqn:Guard;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ R(branch_run _ _ _ _ _ Guard))as At.
destruct(negb _)eqn:Take;[exact(IHp1 A _ _ _ At E)|exact(IHp2 B _ _ _ At E)].
- destruct o as[[[dst|] [h|]]|];try discriminate 1.
intros H s t err R E Ps;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E];destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock s=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,_))as[[r|]u]eqn:Run;[destruct r|];try discriminate E.
+destruct(negb _)in E;discriminate E.
+injection E as -> -> <-.
assert(Enter:entry_call s m l body ls rt)by(exists vs;auto).
refine(Data u _ _ _);[reflexivity|];refine(Fault m H _ s l body ls rt u err _ R Ps Enter Run);split;reflexivity.
Qed.
Hypothesis Code:code start=Yi.
Lemma Yh8y(mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free YeZ p=true)p:prefix_gas mark allow p=true ->forall s t err,reached root start p s ->evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn[prefix_gas]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(Yj1(q,st) (YJ _ _ Code _ _ Reach) (Stop q Mark)_ _ E err eq_refl)end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail(Data st(set_var _ _ st)eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+injection E as -> ->;exact(Yh8x _ A _ _ _(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left))E(Yh8R P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ injection E as -> -> <-;refine(Data z _ _ _);[reflexivity|];refine(Fault m0 A _ st l b ls rt z err _ Reach Ps Called Call);split;reflexivity. }
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
refine(Data endst _ _ _);[reflexivity|];apply(IHp B _ _ _ R Tail).
refine(Data z _ _ _);[reflexivity|];refine(Normal m0 A _ st l b ls rt z _ _ Reach Ps Called Call);split;reflexivity.
Qed.
End FaultPath.
End QbtF.
Module QbtG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsw QCi Qbbr QzC QbWk Q7I QbcB QPb Qbsy QI2 Qbst QbYd QSu QN5 QbYY Qxd Qas QNz QZ QT QbW Qem Qaa Qao QaE QaU QdH QaM QAe QQ Qa5u QJ Qab Qaj Qly QN Qa3 Qf3 Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qbc Qaf QbtE QbtF Qjy QsY Qb9 QfP Q2k Qak QeL.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh8z h f0 ev rec err x u p:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yh8S s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->reached(Ydw(Yh f0))h p x ->evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas(evm_free YeZ)Yh8u p=true ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\ (forall o,YmP o ev rec x ->YmP o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YIa x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH9 x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypk x0 z ev ->(Links ev x0/\Tables x0/\Ymq s x0 ev msg) ->(Links ev z/\Tables z/\Ymq s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yq4 s x0 z ev msg Saved(YSl x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyt _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzV x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\ (forall o,YmP o ev rec x ->YmP o ev rec y)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte(Ly&Y&V);split.
- exact(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(YIY o y z ev rec E(V o View))].
unfold spendable,Ybn,Yl;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(Yh8y I _ _ _ Yh8u _ _(proj1 M) (evm_free YeZ) (fun _ A=>A)p Check x u err Visit Walk(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
unfold Yh8u in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qbc.arithmetic_reader 5 f=true).
{ unfold YIQ in Rd;apply Ym0 in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgQm s bs tx msg fence first ev rec a Fr Gap Cls(fun w=>Links ev w/\Tables w/\Ymq s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(Ywr _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(YkU _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(Ywr _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(Yff7 _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh8H ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIZ _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yo;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybn,Yl;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(YsK y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YJ _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbNh(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+exfalso;exact(Yj1(b,set_locals ls(dec_clock y))Cy(Ysy y f args b ls rt Cy Enter(Yh8w f Name Other))_ _ Body val eq_refl).
Qed.
End Loss.
End QbtG.
Module QbtH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbsv Qbsw Q7I QPb Qbsz Qbt0 Qbsy QbYd QSu QDp Qas QT QbW Qem Qao QaG Qfo QbE QaE Qml QaM QQ QJ Qab Qaj Qly QN Qf3 Qa53 Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QbtD QbtG QbtE Qbrs QSE QjP QfP QBj Qff QsY.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yxi s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvr s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvW s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yh90 start kb h op ev rec t err:let f0:=Yax op in let body:=Yh f0 in let pre:=Ydw body in(op=244 \/op=250) ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yh8S s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->YdK s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Yr1 s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Start:YmP s ev rec h).
{ apply(YIY s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,YmP s ev rec z ->spendable z ev<=spendable h ev ->Yr1 s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yj h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y6q[]pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YEM _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yjp Yni(effect_function Yh8L 5)(Yh8K f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8O _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(Yh8t h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(Ykr _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
pose proof(Yh8W s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(Yh8z s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _ Mh Fr Gap Stack Before After Writers Site Body(Yh8v f0 Kind)V)as(_&J&Keep).
destruct(Yh8V _ _ _ _ _ Init)as(y&Eval&Same).
change(Yr1 s(Yj t)ev rec);rewrite Exit;apply(Final last).
+apply Keep;apply(YIY s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
exact(Yh8P h y s ev rec f0 Kind Mh Fr Gap Start Eval).
+transitivity(spendable v ev);[exact J|].
change(spendable(Yj v)ev<=spendable h ev);rewrite<-Same.
exact(Yh8t h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End Loss.
End QbtH.
Module QbtI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbrr Q7I QPb Qbsk Qbt2 Qbsy QbdY Qbt8 QDp Qas QT QU Qgz QbW Qan Qem Qao Qfo QbE Qah QaE Qml QQ Qa9 Qai Qqp QJ Qab QY QN QG Qf3 Qay Qk5 Qar.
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
Local Abbreviation Tables:=(YkO bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Yh91 input ctxt s0 k sys lower h op t ret ev rec kb:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=244 \/op=250) ->Yj h=Yj s ->evaluate(body,h)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yae s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbW.YaC s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YkB s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YdK s ev -> (forall en mid gas,reached body h Ybl en ->Ymv en ->Ya en(strlit "gas")gas ->YaC en ev rec ->Yei s en ev rec ->YdK en ev ->spendable en ev+w2n gas+2<=spendable s ev ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yms s mid ev rec) ->Yms s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Launched.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YPT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygc6 s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(Yh8k start s h t op ev rec ret Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run _ Launched).
intros x Path.
assert(W:Yh8S s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(Yh8T s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(Yh7k input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Hit U P Time Sponge Order Gap). }
destruct(Yh8Z s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)as(_&Fee&View).
split;[exact(View Len)|lia].
Qed.
End Loss.
End QbtI.
Module QbtJ.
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
Import QB5 QRj QZ QT QU QaN Qam MessageFields Qft Qax QkN QN Qa1.
Import Qmk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Lemma Yh92 {F} (s t:state 64 F)m parent gas bank ret:Ya s(strlit "m")m ->Ya s(strlit "pm")parent ->YapN s gas bank ->evaluate(YaeK,s)=(Some(panSem.Return ret),t) ->ret=ValWord m/\ Yl t m 40=panSem.Word gas/\ Yl t m 48=panSem.Word bank.
Proof.
intros M P(Sc&G&B& (a&b&c&d&Quad) &tr&st&dis&Tr&St&Dis).
rewrite checked_message_program;intro E.
destruct(YapI YapE _ _ _ _ _ M Sc YapL E)as(v&Lv&Fv&T).
assert(Mv:Ya v(strlit "m")m)by(unfold Ya;rewrite Lv;exact M).
assert(Gv:Ya v(strlit "gas")gas)by(unfold Ya;rewrite Lv;exact G).
destruct(YcV _ _ _ _ _ _ T)as(w&Put&T1).
destruct(local_store_frame _ _ _ _ _ 40 Mv Gv Put)as(Lw&Gas&Fw).
assert(Mw:Ya w(strlit "m")m)by(unfold Ya;rewrite Lw;exact Mv).
assert(Bw:Ya w(strlit "reservoir")bank)by(unfold Ya;rewrite Lw,Lv;exact B).
destruct(YcV _ _ _ _ _ _ T1)as(x&Put1&T2).
destruct(local_store_frame _ _ _ _ _ 48 Mw Bw Put1)as(Lx&Bank&Fx).
assert(Mx:Ya x(strlit "m")m)by(unfold Ya;rewrite Lx;exact Mw).
assert(Qx:FLOOKUP(locals x)(strlit "value")=Some(quad a b c d))by(rewrite Lx,Lw,Lv;exact Quad).
destruct(YcV _ _ _ _ _ _ T2)as(y&Put2&T3).
pose proof(YapM x y m a b c d Mx Qx Put2)as Fy.
destruct(Ybm _ _ _ _ Put2)as(Ly&_).
assert(My:Ya y(strlit "m")m)by(unfold Ya;rewrite Ly;exact Mx).
assert(LS:locals y=locals s)by congruence.
assert(Sy:scalar_inputs y)by(unfold scalar_inputs,Ya;rewrite LS;exact Sc).
destruct(YapI YapF _ _ _ _ _ My Sy YapK T3)as(z&Lz&Fz&T4).
assert(L:locals z=locals s)by congruence.
destruct(YaeQ z t m parent tr st dis ret)as(actual&Read& -> &Depth&Ft);try solve[unfold Ya;rewrite L;assumption];try exact T4.
split;[reflexivity|split].
- unfold Yl;rewrite Ft,Fz,Fy,Fx;[exact Gas|frame_offsets| | |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
- unfold Yl;rewrite Ft,Fz,Fy;[exact Bank| | |].
all:intros off In;cbn in In;repeat destruct In as[<-|In];try contradiction;frame_offsets.
Qed.
Lemma Yh93 {F}(s t:state 64 F)fp sp gas bank ret:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->YapN s gas bank ->evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return ret),t) ->exists m,ret=ValWord m/\ Yl t m 40=panSem.Word gas/\ Yl t m 48=panSem.Word bank.
Proof.
intros C Sp Fp Ordered Args E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
destruct(QkN.YTn _ _ _ Read)as([parent] & ->).
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(args&pc&ls&sh&val&u&z&V&L&New&Fields& ->).
injection V as<-;assert(Fn:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(Yh guestFn_msg_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;cbn[code set_var set_locals]in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(alloc:=st)in New end.
destruct(YapO alloc u fp sp val C Sp Fp Ordered New)as(m& -> &Low&Room&Clean).
lazymatch type of Fields with evaluate(_,?st)=_=>set(entry:=st)in Fields end.
assert(Ptrs:Ya entry(strlit "m")m/\ Ya entry(strlit "pm")parent)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct Ptrs as(M&P).
exists m;exact(Yh92 entry z m parent gas bank ret M P(YapP s u parent m gas bank Args)Fields).
Qed.
End QbtJ.
Module QbtK.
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
Import QbtJ Qu7 Qk9 Qql QZ QT Ql3 QJI QU Qaa QTk QtG QaM QcU MessageFields Qax QsO Qbm Qqp Qjr QJ Qab Qa5 QN Qk5 Qba QeA Qn2.
Import QJL.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Lemma Yh94 {F}(s:state 64 F)vs ls rt gas:Ya s(strlit "gas")gas ->extra.OPT_MMAP(eval s)YapV=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn[YapV List.map local_arg extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem Yh95 {F}(s t:state 64 F)ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybl s QtG.child_msg_site v/\ evaluate(QtG.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCe(strlit "gas"::YgLn)s v/\globals v=globals s/\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YdDT;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem Yh96 {F}(s t:state 64 F)ev rec tail empty forwarded:Ya s(strlit "gas")forwarded ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->YjY ev rec tail ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybl s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 40=panSem.Word forwarded/\(exists bank,Yl site m 48=panSem.Word bank) /\ Yj t=Yj last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymv s ->YiQ site m) /\transfer_arguments s site m.
Proof.
intros Arg C Ev Empty Arena Geo Run.
destruct(Yh95 s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold QtG.child_msg_site,Ybl in Bind,Here;rewrite YapW in Bind,Here.
destruct(Ybc _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YKJ(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd3j(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YSx(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Gas:Ya v(strlit "gas")forwarded)by(unfold Ya;rewrite Slots by(now left);exact Arg).
pose proof(Yh94 v vs ls rt forwarded Gas Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
unfold Ya in Input,Value;rewrite Input in Value;injection Value as<-.
destruct(Yh93(set_locals ls(dec_clock v))endc fp sp forwarded bank(ValWord m)Cv Sp Fp Order Typed Body)as(m' & [= <-] &Debit&Bank).
destruct(YX6(set_locals ls(dec_clock v))endc fp sp forwarded bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbJ _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact Debit|split;[exists bank;exact Bank|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgLm v endc vs ls rt fp sp forwarded bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold YgLn;cbn;auto);assumption. }
intro Q;change(YiQ endc m);eapply YdDd;[exact Cv|exact(YdDc s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yo in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End QbtK.
Module QbtL.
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
Import QbtK QZ Qhh QT Ql3 QU Qgz QbW Qem Qaa Qao QaG Qbm Qqp Qjr QJ Qab Qadg Qa5 QN Qa3 Qf3 Qk5 Qar Qa6 QJL.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Theorem Yh97 {F}(a s t:state 64 F)ev rec gas:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->YZ s ->YaC s ev rec ->Yei a s ev rec ->YdK s ev ->Ya s(strlit "gas")gas ->spendable s ev+w2n gas+2<=spendable a ev ->evaluate(Ybl,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists en fin ret m fp bank,reached Ybl s(Yh guestFn_start_child)en/\ evaluate(Yh guestFn_start_child,en)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 1) /\YiW en YfT/\ YF en ev/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n rec/\ Yl en m 40=panSem.Word gas/\Yl en m 48=panSem.Word bank/\ (Ymv s ->YiQ en m) /\ transfer_arguments s en m/\globals en=globals s|+ (strlit "scratch_ptr",ValWord m) /\ (forall a,w2n a<scratchStart ->memory en a=memory s a) /\ Yei a en ev rec/\YdK en ev/\spendable en ev+w2n gas+2<=spendable a ev.
Proof.
intros C Fr Gap(hp&fp&sp& (_&Fp&Sp) &_&_&Low&Ord&_) ((Ev&Cur& (empty&Em) &_) & (base&cap&top&_&_&Top&Bound&_) &_)Obs Len Arg Credit Run.
rewrite Sp in Top;injection Top as<-.
assert(Ar:child_arena s rec)by(exists fp,sp;auto).
assert(Geo:YjY ev rec[])by(refine(conj Fr(conj Gap _));intros f I;contradiction).
destruct(Yh96 s t ev rec[]empty gas Arg C Ev Em Ar Geo Run)as(site&last&m&fp' &sp' &At&Launch&Cm&_&Sp' &Fp' &Fit&Room&G&Gas& (bank&Bank) &End&Keep&Quiet&Transfer).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
destruct(YdDh _ _ _ _ _ _(eq_trans(YlT _ _ _ _ At)C)Cm At Launch)as(en&fin&ret&Hit&Start&Exit&Same&Msg&Kind&Keys&_).
exists en,fin,ret,m,fp,bank.
pose proof(f_equal(@memory 64 F)Same:memory en=memory site)as W.
pose proof(f_equal(@globals 64 F)Same:globals en=globals site)as Gl.
assert(High:forall i,i=32 \/i=64 \/i=192 ->memory en(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;rewrite W;apply Keep;right;split.
- rewrite Yo by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia);lia.
- intros off In Eq;apply YdC in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;intuition lia. }
refine(conj Hit(conj Start(conj(eq_trans End Exit)(conj Msg(conj Kind(conj Keys _)))))).
unfold YF;rewrite Gl,G,!FLOOKUP_UPDATE.
refine(conj Ev(conj Cur(conj eq_refl(conj Fp(conj Low(conj Fit(conj(N.le_trans _ _ _ Room Bound)_))))))).
split;[unfold Yl;rewrite W;exact Gas|split;[unfold Yl;rewrite W;exact Bank|]].
split.
- intros Q;change(YiQ(Yj en)m);rewrite Same;exact(Quiet Q).
- split.
{ intros sender recipient A B;unfold Yl;rewrite W;exact(Transfer sender recipient A B). }
split;[reflexivity|].
split;[intros q Below;rewrite W;apply Keep;left;lia|].
split.
+intros q Link;rewrite W,Keep;[exact(Obs q Link)|].
right;destruct Link as([(i&Small& ->)|Hi] &_).
*split;[rewrite Yo by(pose proof(w2n_lt ev);lia);lia|].
intros off In Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616 in*;cbn in In;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
*split;[lia|];intros off In Eq;subst q;cbn in In;rewrite Yo in Hi by(pose proof(w2n_lt(ev+n2w off)%w);intuition lia);intuition lia.
+split;[apply(YsK s en ev Len);apply High;auto|].
unfold spendable,Ybn,Yl;rewrite !High by auto;exact Credit.
Qed.
End QbtL.
Module QbtM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiP QT Qaw Qav Qah Qai Qci QfT QJ QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Definition Yh98(p:prog 64):=match p with|Dec k _ _(Seq(If _ _ _)_) =>bool_decide(k=strlit "csnap") |_=>false end.
Example child_observer:Yh98(Yh guestFn_start_child)=true.
Proof. reflexivity. Qed.
Example Yh99:forallb(YaF Yh98 YmW)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example child_init:forallb(YaF Yh98 YjX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yh9A input ctxt s0 k lower en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_start_child)en ->lower<=clock en ->YZ en.
Proof.
intros D start U P R Time.
refine(Yli Yh98 start en(Yh guestFn_start_child)lower Yh99 child_init _ _ _ _ _ _(Yac guestAst _ s0 D)U P child_observer R Time).
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros;reflexivity.
- intros;reflexivity.
- exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
Qed.
End QbtM.
Module QbtN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbA Qcs Qvn QaU QJ Qaq SiteTracker QT.
Open Scope N_scope.
Local Opaque evaluate.
Import Qys.
Definition YCN {F}(s:state 64 F)(a:word 64):N:=match memory s a with panSem.Word w=>w2n w end.
Lemma Yh9B {F}(s t:state 64 F)a:memory t a=memory s a ->YCN t a<=YCN s a.
Proof. intros E;unfold YCN;rewrite E;reflexivity. Qed.
Local Lemma word_store_cell {F}(s t:state 64 F)e v r a:local_store_frame a(Store e v)s ->evaluate(Store e v,s)=(r,t) ->memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as<- <-;reflexivity].
destruct(eval s v)as[value|]eqn:Val;[|injection Run as<- <-;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:Store;injection Run as<- <-;[|reflexivity].
exact(YDA _ _ _ _ _ _(Frame dst value Dst Val)Store).
Qed.
Local Lemma byte_store_cell {F}(s t:state 64 F)e v r a:local_store_frame a(StoreByte e v)s ->evaluate(StoreByte e v,s)=(r,t) ->memory t a=memory s a.
Proof.
intros Frame Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[dst]| | ]|]eqn:Dst;try solve[injection Run as<- <-;reflexivity].
destruct(eval s v)as[[[w]| | ]|];try solve[injection Run as<- <-;reflexivity].
pose proof(Frame dst Dst)as Apart.
unfold mem_store_byte in Run;destruct(memory s _)as[old];destruct(classical_dec _)in Run;injection Run as<- <-;[|reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence.
Qed.
Definition Yh9C {F} a p(s:state 64 F):Prop:=forall r t,evaluate(p,s)=(r,t) ->resumable r ->YCN t a<=YCN s a.
Definition Yh9D {F} a(s:state 64 F)body ls:Prop:=forall r t,evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YCN t a<=YCN s a.
Theorem Yh9E {F} a p(s:state 64 F):Yqo p=true ->YeQb p=true ->local_store_frame a p s -> (forall q u,lchild p s q u ->Yh9C a q u) -> (forall f args body ls rt,YN p f args ->QJ.entry_call s f args body ls rt ->Yh9D a s body ls) ->Yh9C a p s.
Proof.
intros Checked Handler Stores Lexical Invoke r t E Flow.
destruct p;try solve[apply Yh9B;first[exact(f_equal(fun m=>m a)(Yaee _ _ _ _ _ _ E))|exact(f_equal(fun m=>m a)(YaxO _ _ _ _ _ _ _ E))|exact(word_store_cell s t _ _ _ a Stores E)|exact(byte_store_cell s t _ _ _ a Stores E)|discriminate Checked]|discriminate Checked].
all:try lazymatch type of E with evaluate(ExtCall _ _ _ _ ?len,_)=_=>destruct len;try discriminate Checked;apply bool_decide_spec in Checked;subst;apply Yh9B;exact(f_equal(fun m=>m a)(Yaef _ _ _ _ _ _ _ E))end.
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat first[solve[injection E as<- <-;reflexivity]|match type of E with context[match ?x with _=>_ end]=>destruct x in E end];injection E as<- <-;destruct v;reflexivity].
- destruct(eval s e)as[val|]eqn:V;[|injection E as<- <-;reflexivity].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- <-;reflexivity].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as<- <-.
exact(Lexical _ _(l_dec _ _ _ _ _ _ V S)_ _ Run Flow).
- destruct(evaluate(p1,s))as[[o|]u]eqn:Left.
+injection E as<- <-;exact(Lexical _ _(l_seql _ _ _)_ _ Left Flow).
+refine(N.le_trans _ _ _(Lexical _ _(l_seqr _ _ _ _ Left)_ _ E Flow)_).
exact(Lexical _ _(l_seql _ _ _)_ _ Left Logic.I).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
pose proof(Lexical _ _(l_branch _ _ _ _ _ G))as Branch.
destruct(negb _);exact(Branch _ _ E Flow).
- destruct(eval s e)as[[[w]| | ]|]eqn:G;try solve[injection E as<- <-;reflexivity].
destruct(negb _)eqn:Z;[|injection E as<- <-;reflexivity].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock s))as[o u]eqn:Run.
pose proof(Lexical _ _(l_wbody _ _ _ _ G Nz C)_ _ Run)as Body.
destruct o as[[]|];try solve[injection E as<- <-;exact(Body Flow)|injection E as<- <-;exact(Body Logic.I)].
all:refine(N.le_trans _ _ _(Lexical _ _(l_wnext _ _ _ _ _ _ G Nz C Run ltac:(auto))_ _ E Flow)_);exact(Body Logic.I).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as<- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];try solve[injection E as<- <-;contradiction].
+destruct(negb _)in E;[injection E as<- <-;contradiction|].
destruct o as[[[[kind key]|]caught]|];try solve[injection E as<- <-;exact(Body Logic.I)].
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-; [destruct kind;exact(Body Logic.I)|contradiction].
+destruct o as[[dst[[label[key handler]]|]]|];try solve[injection E as<- <-;exact(Body Flow)].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- <-;exact(Body Flow)].
destruct(FLOOKUP(eshapes s)tag)as[shape|]eqn:Sh;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool eqn:OK in E;[|injection E as<- <-;contradiction].
cbn[YeQb]in Handler;apply bool_decide_spec in Handler.
apply andb_true_iff in OK as[T V];apply bool_decide_spec in T.
exact(N.le_trans _ _ _(Lexical _ _(l_handler _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh T V)_ _ E Flow) (Body Handler)).
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;reflexivity].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s m0 l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[[out|]u]eqn:Run;[|injection E as<- <-;contradiction].
pose proof(Invoke _ _ _ _ _(conj eq_refl eq_refl)Entry _ _ Run)as Body.
destruct out as[| | | |ret|tag payload|event];try solve[injection E as<- <-;contradiction|injection E as<- <-;exact(Body Flow)].
destruct(_&&_)%bool eqn:OK in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in OK as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(N.le_trans _ _ _(Lexical _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ Entry Run S T)_ _ Tail Flow)(Body Logic.I)).
Qed.
End QbtN.
Module QbtO.
Import Base Classical.
Import words.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qys Qko QbA QpC QN QT SiteTracker QJ Qaq.
Open Scope N_scope.
Local Opaque evaluate.
Import QbtN.
Section ActivationFrame.
Context {F:Type}(summary:funname->bool)(root:prog 64)(start:state 64 F)(a:word 64).
Hypothesis code_fixed:code start=Yi.
Hypothesis checked:Yqo root=true.
Hypothesis handlers:forall p s,reached root start p s ->YeQb p=true.
Hypothesis stores:forall b en p s,act summary root start b en p s ->local_store_frame a p s.
Hypothesis calls:forall b en p s f args body ls rt,act summary root start b en p s ->YN p f args ->summary f=true ->QJ.entry_call s f args body ls rt ->Yh9D a s body ls.
Local Lemma Yh9F(x:prog 64*state 64 F):forall b en,act summary root start b en(fst x)(snd x) ->Yh9C a(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf).
cbn[fst snd];intros b en At.
pose proof(YkH summary _ _ _ _ _ _ At)as Visit.
refine(Yh9E a p s(Y4v _ _ _ _ code_fixed checked Visit) (handlers p s Visit)(stores b en p s At)_ _).
- intros q t Step.
exact(IH(q,t)(YOh _ _ _ _(Ytz _ _ _ _ Step))b en(act_step summary _ _ _ _ _ _ _ _ At Step)).
- intros f args body ls rt Here Entry.
destruct(summary f)eqn:Kind;[exact(calls b en p s f args body ls rt At Here Kind Entry)|].
set(entry:=set_locals ls(dec_clock s)).
assert(Callee:act summary root start body entry body entry).
{ exact(act1 summary root start b en p s f args body ls rt body entry At Here Kind Entry(lr0 _ _)). }
pose proof(call_child p s f args body ls rt Here Entry)as Step.
pose proof(IH(body,entry)(YOh _ _ _ _ Step)body entry Callee)as Post.
intros r t Run Flow;apply(Post r t Run).
destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Theorem Yh9G:Yh9C a root start.
Proof. exact(Yh9F(root,start)root start(act0 _ _ _ _ _(lr0 _ _))). Qed.
End ActivationFrame.
End QbtO.
Module QbtP.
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
Import Qaa Qrw QcV QJy QrX Qao Qp8 QJ Qaf QN QT Qko QyK SiteTracker Qcs Qr0 QrI.
Open Scope N_scope.
  Fixpoint ev_stores_avoid_handles_gas(se:senv)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>ev_stores_avoid_handles_gas se a&&ev_stores_avoid_handles_gas se b|While _ b=>ev_stores_avoid_handles_gas se b|Dec key sh _ b|DecCall key sh _ _ b=>ev_stores_avoid_handles_gas((key,sh)::se)b|Call(Some(_,Some(_,(key,b))))_ _=>ev_stores_avoid_handles_gas(srem key se)b|Store dst value=>match Yj6 dst with|None=>true|Some offset=>match vsize se value with|Some count=>(w2n offset+8*count<=?64) || ((72<=?w2n offset) && (w2n offset+8*count<=?192)) || ((200<=?w2n offset) && (w2n offset+8*count<=?280)) |None=>false end end|_=>true end.
Local Lemma Yh9H {F} p(s:state 64 F)q u se:ev_stores_avoid_handles_gas se p=true ->sok se s ->lchild p s q u ->exists se',ev_stores_avoid_handles_gas se' q=true/\sok se' u.
Proof.
intros Check Shape Step;destruct Step;cbn[ev_stores_avoid_handles_gas]in Check.
- exists((x,sh)::se);split;[exact Check|exact(YFQ _ _ _ _ _ Shape(eq_sym H0))].
- exists se;apply andb_true_iff in Check;tauto.
- exists se;apply andb_true_iff in Check as[_ Right];split;[exact Right|].
exact(sok_SP se s u Shape(YGo(p,s)None u H(or_introl eq_refl))).
- exists se;apply andb_true_iff in Check as[Left Right];split;[destruct(negb _);assumption|exact Shape].
- exists se;exact(conj Check Shape).
- exists se;split;[exact Check|].
exact(sok_SP se(dec_clock s)u Shape(YGo(p,dec_clock s)r u H2 ltac:(destruct H3 as[->| ->];[left|right;right];reflexivity))).
- exists(srem key se);split;[exact Check|].
apply(YdhR se s _ key Shape);intros x Apart.
rewrite Yhf by(intro Eq;apply Apart;exact(eq_sym Eq));reflexivity.
- exists((key,sh)::se);split;[exact Check|].
exact(YFQ se(set_locals(locals s)u)key sh val Shape H1).
Qed.
Local Lemma Yh9I {F} root(start s:state 64 F)se p:ev_stores_avoid_handles_gas se root=true ->sok se start ->lreach root start p s ->exists se',ev_stores_avoid_handles_gas se' p=true/\sok se' s.
Proof.
intros Check Shape At.
induction At as[|a u b t Path[se' [Ok Exact]]Edge];[exists se;auto|].
exact(Yh9H a u b t se' Ok Exact Edge).
Qed.
Theorem Yh9J {F} root(start s:state 64 F)se dst value offset v:ev_stores_avoid_handles_gas se root=true ->sok se start ->lreach root start(Store dst value)s ->Yj6 dst=Some offset ->eval s value=Some v ->w2n offset+8*LENGTH(flatten v)<=64 \/ (72<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=192) \/ (200<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280).
Proof.
intros Check Shape At Offset Value.
destruct(Yh9I root start s se _ Check Shape At)as(se' &Test&Exact).
cbn[ev_stores_avoid_handles_gas]in Test;rewrite Offset in Test.
destruct(vsize se' value)as[count|]eqn:Size;[|discriminate Test].
rewrite(YdhK se' s value v count Exact Value Size).
rewrite !orb_true_iff, !andb_true_iff, !N.leb_le in Test;tauto.
Qed.
Local Example precompile_handle_table_gas:forallb(fun item=>negb(Y2k(fst item)) ||bool_decide(fst item=strlit "charge_gas") ||ev_stores_avoid_handles_gas(fst(snd item))(fst(snd(snd item))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Strategy opaque[Y2k].
Local Lemma Yh9K {F}(s:state 64 F)f args body ls rt:code s=Yi ->Y2k f=true ->f<>strlit "charge_gas" ->QJ.entry_call s f args body ls rt ->ev_stores_avoid_handles_gas(params f)body=true.
Proof.
intros Code Reach Other(vs&Args&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code in Lookup.
destruct(FLOOKUP Yi f)as[[ps[p result_shape]]|]eqn:D;[|discriminate Lookup].
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(proj1(forallb_forall _ _)precompile_handle_table_gas _(Qr0.guest_table_in _ _ D))as Checked.
cbn[fst snd]in Checked;rewrite Reach in Checked;destruct(bool_decide(f=strlit "charge_gas"))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
unfold params;rewrite D;exact Checked.
Qed.
Import QEW Q8a.
Theorem Yh9L {F}
summary(caller u:state 64 F)f args body ls rt e value offset dst v ev off b en:code caller=Yi ->YpU f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->summary(strlit "charge_gas")=true ->act summary body(set_locals ls(dec_clock caller))b en(Store e value)u ->YH ev ->(off=64 \/off=192) ->Yj6 e=Some offset ->eval u e=Some(ValWord dst) ->eval u value=Some v ->misses_words(ev+n2w off)%w dst(flatten v).
Proof.
intros Code Name Entry Active Charge Act Record Outside Offset Address Value.
pose proof(YkH _ _ _ _ _ _ _ Act)as Visit.
pose proof(YDF caller f args body ls rt ev Code Name Entry Active _ _ Visit)as At.
rewrite(Yd9H u e offset ev dst Offset At Address).
assert(Safe:w2n offset+8*LENGTH(flatten v)<=64 \/ (72<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=192) \/ (200<=w2n offset/\ w2n offset+8*LENGTH(flatten v)<=280)).
{ inversion Act as[? ? Within|b0 e0 p s g actual pc als art q z Path Here Non Call Within];subst.
- assert(Diff:f<>strlit "charge_gas")by(intros ->;vm_compute in Name;discriminate).
exact(Yh9J b(set_locals ls(dec_clock caller))u(params f)e value offset v(Yh9K caller f args b ls rt Code(YeQh f Name)Diff Entry) (entry_sok caller f args b ls rt Code Entry)Within Offset Value).
- pose proof(YkH _ _ _ _ _ _ _ Path)as Site.
assert(Cs:code s=Yi)by exact(YJ body(set_locals ls(dec_clock caller))Code p s Site).
pose proof(YeQi caller f args body ls rt Code Name Entry p s g actual Site Here)as Reach.
exact(Yh9J b(set_locals als(dec_clock s))u(params g)e value offset v(Yh9K s g actual b als art Cs Reach ltac:(congruence)Call) (entry_sok s g actual b als art Cs Call)Within Offset Value). }
pose proof(proj1(proj2 Record))as Bound.
change scratchEnd with 2965299200 in Bound.
rewrite LENGTH_length in Safe.
apply YdHu;rewrite !Yo by(change(dimword 64)with 18446744073709551616;lia).
- change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.
End QbtP.
Module QbtQ.
Import lemmas.
Import QU QaU Qbm Qak Qc2.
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
Import QJy QrX Qao Qp8 QJ QN QT Qko SiteTracker Qr0 QbA Qaq.
Open Scope N_scope.
Import Qayd QEW QbtN QbtO QbtP.
Theorem Yh9M {F}
summary(caller:state 64 F)f args body ls rt ev off:code caller=Yi ->YpU f=true ->QJ.entry_call caller f args body ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->(off=64 \/off=192) ->summary(strlit "charge_gas")=true ->let a:=(ev+n2w off)%w in scratchStart<=w2n a ->let en:=set_locals ls(dec_clock caller)in(forall b entry dst value s ptr v,act summary body en b entry(Store dst value)s ->Yj6 dst=None ->eval s dst=Some(ValWord ptr) ->eval s value=Some v ->w2n ptr+8*LENGTH(flatten v)<=scratchStart) -> (forall b entry dst value s ptr,act summary body en b entry(StoreByte dst value)s ->eval s dst=Some(ValWord ptr) ->w2n ptr+1<=scratchStart) -> (forall b entry site s g actual pc ls0 sh0,act summary body en b entry site s ->YN site g actual ->summary g=true ->QJ.entry_call s g actual pc ls0 sh0 ->Yh9D a s pc ls0) ->Yh9D a caller body ls.
Proof.
intros Code Name Entry Active Record Outside Charge a Above en Raw Bytes Called r t Run Flow.
refine(Yh9G summary body en a Code(checked_callee _ _ _ _ _ _ Code Entry) (YeQj caller f args body ls rt Code Name Entry)_ Called r t Run _).
- intros b entry p s At.
destruct p;try exact Logic.I.
+intros dst v Address Value.
destruct(Yj6 e)as[offset|]eqn:Place.
*exact(Yh9L summary caller s f args body ls rt e e0 offset dst v ev off b entry Code Name Entry Active Charge At Record Outside Place Address Value).
*apply YZ5.
pose proof(Raw b entry e e0 s dst v At Place Address Value);lia.
+intros dst Address Same;apply(f_equal w2n)in Same.
unfold byte_align in Same;rewrite w2n_align in Same.
change(w2n a=w2n dst/8*8)in Same.
pose proof(Bytes b entry e e0 s dst At Address);lia.
- destruct r as[[| | | |ret|tag payload|event]|];first[exact Flow|exact Logic.I].
Qed.
Import QFT Q2k Qam QZ QQ Qmk.
Local Opaque evaluate Yi.
Lemma Yh9N {F}(s:state 64 F)args p ls rt ev off:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->QJ.entry_call s(strlit "charge_gas")args p ls rt -> (off=64 \/off=192) ->Yh9D(ev+n2w off)%w s p ls.
Proof.
intros M Fr E Entry[->| ->]r t Run Flow.
2:{ apply Yh9B;refine(YeQw s t args p ls rt r ev(proj1 M)E Entry Run Flow _ _ _).
all:intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;apply(f_equal w2n)in Eq;vm_compute in Eq;discriminate. }
destruct r as[[| | | |ret|tag payload|event]|];cbn[Yah]in Flow;try contradiction.
2:{ destruct Entry as(vs&Args&Lookup&Tick).
assert(Decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Decl Lookup)as ->.
apply Yh9B;exact(f_equal(fun x=>fst x(ev+n2w 64)%w) (YbNh(set_locals ls(dec_clock s))t tag payload(proj1 M)Run)). }
destruct Entry as(vs&Args&Look&Tick);pose proof(proj1 M)as C.
assert(D:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite D in Look.
lazymatch type of Look with context[if ?b then _ else _]=>destruct b eqn:Shape in Look end;[|discriminate Look].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
inversion Shape as[|nm arg ns rest Ty Rest];subst;inversion Rest;subst.
destruct arg as[[amount]| |];try discriminate Ty;injection Look as<- <- <-.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(A:Ya entry(strlit "amount")amount)by(change(FLOOKUP(FEMPTY|+ (strlit "amount",ValWord amount)) (strlit "amount")=Some(ValWord amount));rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yl entry ev 64)as[before]eqn:R.
assert(Access:memaddrs entry(ev+n2w 64)%w)by(apply(Ycn _ _ _ M Fr);[lia|reflexivity]).
destruct(YX2 entry t ev before amount ret E A(Ye4 _ ev _ _ E Access R)Run)as(after&Out&Debit).
change(memory s(ev+n2w 64)%w=panSem.Word before)in R.
unfold YCN;rewrite Out,R;lia.
Qed.
End QbtQ.
Module QbtR.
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
Import QJy Qao QJ QN QT Qko SiteTracker Qr0 Qys.
Open Scope N_scope.
Import Qayd QEW QbtN QbtQ QQ.
Definition Yh9O(ev a:word 64):Prop:=exists off,(off=64 \/off=192) /\ a=(ev+n2w off)%w.
Lemma Yh9P {F} a(s:state 64 F)body ls:Ypg a s body ls ->Yh9D a s body ls.
Proof. intros H r t E Flow;apply Yh9B;exact(H r t E Flow). Qed.
Import Qys QFT QAy Qaye QqD QdK QfP Qao QpC SiteEm QJ QN QT.
Import QKG.
Local Example buffer_read_quiet:YeZ(strlit "buffer_read")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example scratch_narrow:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh9Q {F}(s:state 64 F)f args body ls rt ev a rs:code s=Yi ->YzL f=true ->QJ.entry_call s f args body ls rt ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9O ev a ->wreq1 f args=Some rs -> (forall e n addr,In(e,n)rs ->eval s e=Some(ValWord addr) ->w2n addr+n<=scratchStart) ->mapped s ->Yh9D a s body ls.
Proof.
intros Code Standard Entry Active Record Above Outside Need Fits Map.
destruct Outside as(off&Handle& ->).
set(a:=(ev+n2w off)%w)in*.
destruct(decide(f=strlit "charge_gas"))as[->|Other].
{ exact(Yh9N s args body ls rt ev off Map Record Active Entry Handle). }
apply Yh9P.
unfold YzL in Standard;repeat rewrite orb_true_iff in Standard.
destruct Standard as[[Heap|Scalar]|Mem].
- intros r t Run _;exact(YeQv s t f args body ls rt r Code Heap Entry Run a).
- apply(YGJ s f args body ls rt a Code Entry).
exact(YeR5 s f args body ls rt scratchStart rs(Yso _ _ Scalar)Code Entry Need Fits(N.le_refl _)ltac:(pose proof scratch_narrow;lia)a Above).
- apply Yso in Mem;cbn[map In]in Mem;destruct Mem as[<-|[<-|[<-|[<-|[]]]]].
+apply(YGJ s _ args body ls rt a Code Entry).
exact(YdiV s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+apply(YGJ s _ args body ls rt a Code Entry).
exact(YdiW s args body ls rt scratchStart rs Code Entry Need Fits scratch_narrow a Above).
+intros r t Run Flow.
destruct(YcN s t(strlit "buffer_read")args body ls rt r Code buffer_read_quiet Entry Run Flow)as(ret& ->).
exact(proj2(YdiY s t args body ls rt ret scratchStart rs Code Entry Need Fits scratch_narrow Run)a Above).
+contradiction.
Qed.
End QbtR.
Module QbtS.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qf2 Qym QZj QAy Qko QD6 QLR QrX Qvk QEW QKG QLd Qao QG QJ Qaq Qaf QN QT.
Import QbtR QbtQ QbtN Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBV QbBj.
Local Example batch1_call_check_lh:forallb(fun r=>YTW isW1(Qf2.bodyof r)(rootS r)YzL)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check_lh:YTW isW3(Qf2.bodyof b2R)b2S YzL=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch1_portable_lh r:In r closed ->YpU r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem Yh9R input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9O ev a ->Yh9D a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(Yh9M isW1 caller r args _ ls rt ev off Code Name Entry Active Record Which eq_refl Above _ _ _).
- exact(Ydhh isW1 wreq1 spT _[]scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(YdxI r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(YdxH r Batch)).
- exact(YdxJ r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkH isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU5 isW1(Qf2.bodyof r)en(rootS r)YzL b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check_lh r Batch)At Called Summary)as Standard.
pose proof(YDF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YdxK r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yh9Q s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
Qed.
Theorem Yh9S input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YN site b2R args ->QJ.entry_call caller b2R args(Qf2.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9O ev a ->Yh9D a caller(Qf2.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:YpU b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller b2R args(Qf2.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(Yh9M isW3 caller b2R args _ ls rt ev off Code Name Entry Active Record Which eq_refl Above _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf2.bodyof b2R)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEM).
- exact(YfEN scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkH isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU5 isW3(Qf2.bodyof b2R)en b2S YzL b be p s f actual(proj1 Map)batch4_call_check_lh At Called Summary)as Standard.
pose proof(YDF caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEO scratchStart en(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yh9Q s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
Qed.
End QbtS.
Module QbtT.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qym Qf2 QAy Qko QLR QrX Qvk ShaEffect RmdEffect QdK QEW QJy QKG QLd Qao QG QJ Qaq Qaf QN QT QpC SiteEm.
Import QbtR QbtQ QbtN Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBU QbBj QbBk QbBl.
Local Definition omitted3_lh:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked_lh:forallb(fun f=>YzL f||memb f omitted3_lh)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits_lh:forallb(fun r=>forallb(fun f=>YeRB isW3(Qf2.bodyof r)(rootS3 r)f(fun _=>false))omitted3_lh)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma batch3_helper_cases_lh f:isW3 f=true ->YzL f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3_lh.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply Yso in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked_lh f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply Yso;exact Other.
- apply Yso in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable_lh r:In r closed3 ->YpU r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem Yh9T input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9O ev a ->Yh9D a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(Yh9M isW3 caller r args _ ls rt ev off Code Name Entry Active Record Which eq_refl Above _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydhh isW3 wreq3 spT3 _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQD r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQF r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkH isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases_lh f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YDF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQG r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(Yh9Q s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+subst f;apply Yh9P;intros o t Run Flow.
destruct(YcN s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeRi r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;apply Yh9P;intros o t Run Flow.
destruct(YcN s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeRj r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits_lh r Batch)as Check.
exact(Bool.diff_false_true(YeRD isW3(Qf2.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End QbtT.
Module QbtU.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QCy Qf2 QAy Qko QLR QrX Qvk QEW QKG QLd Qao QbBW QyK Qcf Qav QdK QG QJ Qaq Qaf QN QT QaP Qp8 QpC SiteEm.
Import QbtR QbtQ QbtN Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import QbBX QbBj QbBk.
Local Definition division_callers_lh f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store_lh(p:prog 64):bool:=match p with StoreByte _ _=>true|Store e _=>match Yj6 e with Some _=>true|_=>false end|_=>false end.
Local Example division_without_bytes_lh:forallb(YaF byte_store_lh division_callers_lh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition signature_helper_lh f:=YzL f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked_lh:forallb(fun r=>YTW isW1(Qf2.bodyof r)(rootS r)signature_helper_lh)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable_lh r:In r closed2 ->YpU r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem Yh9U input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9O ev a ->Yh9D a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable_lh r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YVC input ctxt initial k site caller r args(Qf2.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(Yh9M isW1 caller r args _ ls rt ev off Code Name Entry Active Record Which eq_refl Above _ _ _).
- exact(Ydhh isW1 wreq1 spT _ statT scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydxg r Batch)).
- exact(Ydxi r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkH isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU5 isW1(Qf2.bodyof r)en(rootS r)signature_helper_lh b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold signature_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YDF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxj r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(Yh9Q s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+apply bool_decide_spec in Div;subst f.
apply Yh9P;apply(YGJ s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Yj6 de)as[offset|]eqn:Place.
-- assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(YeP _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaU _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
cbn[byte_store_lh]in Impossible;rewrite Place in Impossible;discriminate.
-- apply YZ5.
pose proof(Ydy3 r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store_lh division_callers_lh bd=true).
{ exact(YeP _ _ division_without_bytes_lh _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaU _ _ division_without_bytes_lh bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;apply Yh9P;intros o t Run Flow.
destruct(YcN s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yja a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yja a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfEX input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yja a(memory s a))Fits Own).
Qed.
End QbtU.
Module QbtV.
Import QQa.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q8p Qf2 Qym Qko QGS QbBb QrX QEW QJy QKG QLd QqD Qao QG QJ Qaq Qaf QN QT QY QpC SiteEm.
Import QbtR QbtQ QbtN Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import Q93 QbBj QbBk QbBl QbBm.
Local Definition pairing_helper_lh f:=YzL f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked_lh:forallb(fun r=>YTW isWB(Qf2.bodyof r)nSB pairing_helper_lh)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch5_portable_lh r:In r closed5 ->YpU r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example scratch_word_lh:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma entered_equivalent_operands_lh {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Import QbBn.
Theorem Yh9V input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YN site r args ->QJ.entry_call caller r args(Qf2.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->Yh9O ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf2.bodyof r)en p s ->YN p(strlit "fq12_inv")actual ->YfGJ s actual body als art a) ->Yh9D a caller(Qf2.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable_lh r Batch)as Name.
assert(Mark:YNT site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFB input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf2.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
pose proof Outside as(off&Which&Eq);subst a;set(a:=(ev+n2w off)%w)in*.
refine(Yh9M isWB caller r args _ ls rt ev off Code Name Entry Active Record Which eq_refl Above _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf2.bodyof r)en[] [] (proj1 Map)scratch_word_lh(N.le_refl _)Heap(YfEP r Batch)Room(okH5 _ _)(sok5 _)(YfEQ)).
- exact(YfER r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(YkH isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YJ _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YU5 isWB(Qf2.bodyof r)en nSB pairing_helper_lh b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked_lh r Batch)At Called Summary)as Checked.
unfold pairing_helper_lh in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YDF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfES r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(Yh9Q s f _ bd als art ev a rs Cs Standard(entered_equivalent_operands_lh s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits(path_mapped _ _ _ _ Map AtSite)).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
apply Yh9P;intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFC input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfES r scratchStart en Batch(proj1 Map)scratch_word_lh(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
apply Yh9P;refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(Ydv s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End QbtV.
