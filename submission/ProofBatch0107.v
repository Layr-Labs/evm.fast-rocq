From Candidate Require Import ProofBatch0106 ProofBatch0099 ProofBatch0100 ProofBatch0006 ProofBatch0000 ProofBatch0023 ProofBatch0064 ProofBatch0066 ProofBatch0002 ProofBatch0007 ProofBatch0054 ProofBatch0001 ProofBatch0035 ProofBatch0045 ProofBatch0024 ProofBatch0039 ProofBatch0036 ProofBatch0082 ProofBatch0012 ProofBatch0025 ProofBatch0084 ProofBatch0013 ProofBatch0022 ProofBatch0026 ProofBatch0021 ProofBatch0091 ProofBatch0081 ProofBatch0057 ProofBatch0097 ProofBatch0095 ProofBatch0055 ProofBatch0062 ProofBatch0046 ProofBatch0011 ProofBatch0014 ProofBatch0003 ProofBatch0005 ProofBatch0010 ProofBatch0058 ProofBatch0056 ProofBatch0078 ProofBatch0098 ProofBatch0037 ProofBatch0028 ProofBatch0096 ProofBatch0090 ProofBatch0067 ProofBatch0034 ProofBatch0047 ProofBatch0018 ProofBatch0075 ProofBatch0085 ProofBatch0070 ProofBatch0089 ProofBatch0083 ProofBatch0063 ProofBatch0086 ProofBatch0080 ProofBatch0087 ProofBatch0059 ProofBatch0009 ProofBatch0008 ProofBatch0004 ProofBatch0076 ProofBatch0043 ProofBatch0052 ProofBatch0092 ProofBatch0077 ProofBatch0072 ProofBatch0032 ProofBatch0073 ProofBatch0040 ProofBatch0093 ProofBatch0071 ProofBatch0103 ProofBatch0105 ProofBatch0044 ProofBatch0051 ProofBatch0088 ProofBatch0061 ProofBatch0065 ProofBatch0101 ProofBatch0094 ProofBatch0074 ProofBatch0068 ProofBatch0060 ProofBatch0102 ProofBatch0038 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
Module Qbsu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbst Qbe9 QbfT QbfS Qbsj QY QT Qag Qci QjA QZ Qap QjW QaF Qaj QaU QQ QbS Qab Qai QgI QbAz QdG Q5J Qaf Qao QJ Qac QYG Qaa QN QG Qa8 Qf9 QkT.
Open Scope N_scope.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Import lemmas.
Local Opaque evaluate Yh guestAst.
Theorem YhBB input ctxt s0 k p z outcome child floor a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->YF p child ->YH child ->YgX p child floor ->scratchStart<=w2n floor ->w2n floor<w2n child ->scratchStart<=w2n a ->
(w2n a<=w2n floor \/w2n child<=w2n a) ->evaluate(prologue,p) = (outcome,z) ->Yaf outcome ->lower<=clock z ->
(forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->forall w, (w=a \/w2n floor<w2n w) ->memory y w=memory x w) ->
(forall site x args b ls rt r y,reached prologue p site x ->YN site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->YBB y a<=YBB x a) ->YBB z a<=YBB p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->YN site(strlit "emit_transfer_log")args ->YgX x child floor).
{ intros site x args At Call.
apply(YtJ p x child floor Record Fresh).
intros w Later.
refine(YW7 input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(YfGB p z(fun t=>YBB t a<=YBB p a)lower outcome(YP _ _ Code _ _ Root)Run Flow Clock).
- intros u t E Prior;unfold YBB;rewrite(f_equal fst E:memory t=memory u);exact Prior.
- reflexivity.
- intros site f args x b ls rt r y Writer Call At Entry Eval Good Time Prior.
refine(N.le_trans _ _ _ _ Prior).
destruct(Y3D f Writer)as[->|[->| ->]].
+apply YhAn;exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
+exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
+apply YhAn;exact(Ygh2 input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhBC input ctxt s0 k lower(s t:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YD QG.entry_call(set_clock k s0)lower ->YC QG.entry_call(set_clock k s0)lower ->lower<=clock t ->reached QG.entry_call(set_clock k s0)(Yi guestFn_frame_start)s ->YF s child ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj s child 112=panSem.Word msg ->Yyw s child cr msg ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return out),t) ->forall en z r,reached(Yi guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yaf r ->spendable z child<=spendable en child.
Proof.
intros D U Pairs Time R Ev Fr Lo Gap Ptr Q Run en z r Rp Frame Body Flow.
assert(M:mapped s).
{ refine(path_mapped _ _ _ _ _ R).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)). }
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(B:forall i,i=64 \/i=192 ->Ybj z child i<=Ybj en child i).
{ intros i Which.
set(a:=(child+n2w i)%w).
assert(Band:w2n child<=w2n a)by(unfold a;rewrite Yq by lia;lia).
pose proof(Ya6 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=Yn _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yh)by exact(YP _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yl en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(YhBB input ctxt s0 k en z r child(cr+n2w 103)%w a lower D
Site Even Fr _ ltac:(lia)ltac:(lia)Above(or_intror Band)Body Flow ltac:(lia)_ _).
- change(YgX(Yl en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(Y0f input ctxt s0 k lower s en cr child msg D U Pairs R
ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yh)by exact(YP _ _ Ce _ _ AtY).
assert(Target:b=Yhh)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YhBA input ctxt s0 k site y args ls rt child a o v D(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above(ex_intro _ i(conj Which eq_refl))Eval Good). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End Qbsu.
Module Qbsv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbrB Qbe9 Qbsu QbfT QbfS QY QT Qag Qci Qe5 Qd2 Qf5 Qcc QjA QZ QbD Qap QaF QqP QbG QaU QQ QbS QnA Qab Qai QgI Qpv QdG Qaf QJ Qac Qaa QN QG Qa8 Qf9 QkT QbAF QlO QxC Qgx.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhBD input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yj s ev 112=panSem.Word msg ->Yyw s ev rec msg ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev/\
(forall a,w2n rec<=w2n a ->(w2n a<=w2n rec+103 \/w2n ev<=w2n a) ->Yg5g ev a ->YeF ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YTE _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\
spendable before ev<=spendable z ev/\
forall a,YeF ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez&Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,Ybj,Yj;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnS st u ev rec err rv[strlit "ev"]eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+change(spendable(Yl before)ev<=spendable(Yl z)ev).
rewrite Res,<-Hst;exact(Yh7h st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Eb&Debit&Kb).
destruct(YJV _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_&H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(P:Yj en ev 112=panSem.Word msg)by(unfold Yj;rewrite Mem;exact Ptr).
assert(Ee:YF en ev)by(unfold YF;now rewrite Glo).
unfold YF;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(YhBC input ctxt s0 k lower s t ev rec msg ret D U Pairs Time Rs Act Fr Rlow Gap Ptr Mode Run en z rr Site Entry B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+unfold spendable,Ybj,Yj;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(Yl s)ev);rewrite<-Entry;exact Z.
- intros a Low Band Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away),<-Mem.
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Run B)as T.
assert(Floor:w2n(rec+n2w 103)%w=w2n rec+103)by(rewrite Yq by(pose proof(w2n_lt ev);lia);reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z rr ev(rec+n2w 103)%w a lower D
Ren Ee Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)B Flow ltac:(lia)_ _).
+change(YgX(Yl en)ev(rec+n2w 103)%w);rewrite Entry;exact(proj2(proj2 Mode)).
+intros site x args b ls rt o y At Call Enter Eval Good _ w Later.
exact(Y0f input ctxt s0 k lower s en rec ev msg D U Pairs Rs
ltac:(rewrite Run;exact Time)Act Fr Ptr Rlow Mode Site Entry w
ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Enter o y Eval Good).
+intros site y args b ls rt o v AtY Call Enter Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yal _ _(proj1 closed_active_frame)_ _ _ _ C(proj1 prologue_keeps_active)AtY));exact Ee. }
assert(Cy:code y=Yh)by exact(YP _ _ C _ _ AtY).
assert(Target:b=Yhh)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Enter);reflexivity).
subst b.
exact(Yg6G input ctxt s0 k site y args ls rt ev a o v D(Qaa.Yn _ _ _ _ _ _ Ren AtY)Call Enter Ay Fr Above Out(Y1O a Above)Eval Good).
Qed.
End Qbsv.
Module Qbsw.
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
Import Qhe QPy QbfQ QbfS Qee QCu QY QT Qbg Qvc QJ QN Qks Qae Qbo Qbf Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhBE(s en:S)m:Y8 s ->reached Ybo s(Yi guestFn_start_child)en ->transfer_arguments s en m ->globals en=globals s|+ (strlit "scratch_ptr",ValWord m) ->
(forall a,w2n a<scratchStart ->memory en a=memory s a) ->YAb s ->Ygjz en m.
Proof.
intros(hp&fp&sp& (Hp&_) &_&Limit&_&_&_&Al&_)At Args G Old Rows.
apply NNPP;intro Miss.
refine(Ygk0 s en en m hp _ _(fun i I=>eq_refl)Args Miss Rows).
- constructor.
+exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;exact Hp.
+exact Al.
+exact(conj(N.le_refl _)Limit).
+rewrite G,FLOOKUP_UPDATE;reflexivity.
+rewrite G,FLOOKUP_UPDATE;reflexivity.
+exact(YbD _ _ _ _ At).
+exact(reached_byte_order _ _ _ _ At).
+intros;apply Old;lia.
- rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YhBF(s en:S)m hp:table_heap_frame s en hp hp ->FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->Yj en m 16=Yj s m 16 ->Yj en m 32=Yj s m 32 ->Ygjz s m ->Ygjz en m.
Proof.
intros Frame J L16 L32(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&
(R&Ix&Fld&Links) &Log&From&To&A&B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact(Yse s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|].
assert(Lift:forall key,Ycv bs tx anchor fence first s key ->Ycv bs tx anchor fence first en key).
{ intros key[K|K];[now left|right].
refine(Yca s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(Yxy s en bs tx anchor fence first hp hp Frame X Y)). }
rewrite J,L16,L32;exact(conj Log(conj From(conj To(conj(Lift sender A) (Lift recipient B))))).
Qed.
End Qbsw.
Module Qbsx.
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
Import Qdr QY Qgw QT QU QcZ QaL QaG Qak QQ QJ Qaco Qah Qmv Qa5w QN Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Theorem YhBG {F} root(start:state 64 F)fields(s t:state 64 F)rec ret:reached root start(fill_resume fields)s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104/\ exists w,Ya s key w) ->evaluate(fill_resume fields,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yi guestFn_frame_start)entry/\ mapped entry/\ globals entry=globals s/\
(forall a,~YI1 rec a ->memory entry a=memory s a) /\ Yaww fields s entry rec/\ evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof.
revert s;induction fields as[|[off key]rest IH];intros s Path M Rec Keys E;pose proof(proj1 M)as C.
- destruct(Yqx _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&u& [= <-] &L&Call&End).
assert(Fn:FLOOKUP Yh(strlit "frame_start")=Some([],(Yi guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by exact(YdBb _ _ _ _ _ _ E).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,u,rv end;split;[eapply reached_child;[eapply reached_child;[exact Path|apply seq_left_run]|eapply(called_run _ _ _ _ _ _ One);exists[];auto]|];split;[exact M|];split;[reflexivity|split;[intros;reflexivity|split;[intros slot H;reflexivity|auto]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound&w&W).
destruct(YcO _ _ _ _ _ _ E)as(u&Put&Tail).
destruct(YbK s u _(Var Local key)_ w(YdC _ _ _ _ Rec)W Put)as(_&Cell&Other).
destruct(Ybl _ _ _ _ Put)as(Lu&Gu).
destruct(IH u(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ Put)) (YQ _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))as(entry&last&out&At&Code&Cur&Keep&Fields&Start&End).
+intros i k H;destruct(Keys i k(or_intror H))as(R&x&X);split;[exact R|exists x;unfold Ya;rewrite Lu;exact X].
+exact Tail.
+exists entry,last,out;split;[exact At|];split;[exact Code|];split;[exact(eq_trans Cur Gu)|split;[|split;[|auto]]].
{ intros a A;rewrite Keep by exact A;apply Other;intro Eq;apply A;exists off;auto. }
intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
*intros v V;apply Fields;unfold Ya;rewrite Lu;exact V.
*destruct(N.eqb_spec off slot)as[->|Diff].
-- intros v V;rewrite Fields;unfold Ya in V,W;rewrite V in W;injection W as<-;exact Cell.
-- rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(Yds rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence.
Qed.
Theorem YhBH {F} root(start s t:state 64 F)rec parent prev kind msg sp fp ret:reached root start YmI s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YiM s rec parent prev kind msg ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->YiZ s(strlit "csnap"::YfI) ->evaluate(YmI,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yi guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\(forall a,~YI1 rec a ->memory entry a=memory s a) /\YiM entry rec parent prev kind msg/\
Yj entry rec 48=panSem.Word sp/\Yj entry rec 56=panSem.Word fp/\
evaluate(Yi guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final.
Proof.
intros Path Map Rec Link W SavedFp Keys E;pose proof(proj1 Map)as C;unfold YmI in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold Yawv in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YI0,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YI0 ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YI0 List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfI List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:reached root start(fill_resume YI0)u).
{ unfold u;eapply reached_child.
- eapply reached_child;[eapply reached_child;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity. }
destruct(YhBG root start YI0 u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Keep&Fields&Start&End).
exists entry,final,out;split;[exact At|];split;[exact Me|split;[exact Ge|split;[exact Keep|split]]].
- destruct Link as(P&V&K&M).
assert(NoStore:forall i,List.In i[0;8;16;40] ->Yj entry rec i=Yj u rec i).
{ intros i[<-|[<-|[<-|[<-|[] ]]]];lazymatch goal with|-Yj _ _ ?i=_=>exact(Fields i ltac:(lia))end. }
assert(Zero:memory entry rec=memory u rec)by(pose proof(NoStore 0 ltac:(cbn;auto))as Z;unfold Yj in Z;rewrite(proj1 WORD_ADD_0)in Z;exact Z).
unfold YiM;rewrite Zero,!NoStore by(cbn;auto);repeat split;assumption.
- split;[|split;[|exact(conj Start End)]].
+apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W.
+apply(Fields 56 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact SavedFp.
Qed.
End Qbsx.
Module Qbsy.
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
Import Qbsx Qdr QkY QyC QY Qgw QT Qa2 QU Qcx QcZ QZ QaiM QbD Qap QaF QbG QaZ QbER QQ QV1 Qgp Qo1 QAn QJ Qah QiW Qkl QN QnO Qau.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import Parameters.
Local Opaque guestAst.
Import QiZ Qag QoD QQF Qc7 QjA QjW Qxv Qx9 Qbg Qbo Qae Qao QtM QaP.
Definition YhBI {F}(s head:state 64 F)child rec:Prop:=
(exists hp,table_heap_frame s head hp hp) /\
FLOOKUP(globals head)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") /\
Yd8(w2n rec)(globals head) /\YgX head child(rec+n2w 103)%w.
Theorem YhBJ {F} root(start s t:state 64 F)parent prev msg fp gas bank ret:reached root start(Yi guestFn_start_child)s ->mapped s ->Y8 s ->Ybh s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->YiZ s YfI ->FLOOKUP(globals s)YAv=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord msg) ->w2n fp<=w2n msg ->w2n msg+176<=w2n prev ->Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->evaluate(Yi guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists head last out child rec,reached root start(Yi guestFn_frame_start)head/\mapped head/\Ybh head/\
YF head child/\FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) /\
YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\w2n child+280<=w2n msg/\
YiM head rec parent prev(n2w 1)msg/\Yj head child 112=panSem.Word msg/\
Yj head child 32=panSem.Word(n2w 0) /\Yj head child 64=panSem.Word gas/\
Yj head child 192=panSem.Word(n2w 0) /\
(forall a,w2n msg<=w2n a ->memory head a=memory s a) /\
YhBI s head child rec/\
evaluate(Yi guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yy t=Yy last.
Proof.
intros Path Ms A Empty Ev Cur Cm0 K0 Keys0 Fp Sp Order Below BodyGas BodyBank E.
destruct(YfZ3 root start s t msg ret Path Cm0 K0 Keys0 E)as(fin&Site&Run&Time&Data&Cm&K&Keys).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
change(evaluate(Seq(discard "frame_open" Y3G)YmI,u)=(Some(panSem.Return ret),fin))in Run.
destruct(Yqx _ _ _ _ _ _ Run)as(vs&b&ls&sh&value&opened&Args&Lookup&Open&After).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Run Args Lookup Open)as Fall.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Fall))as Ready.
pose proof(evaluate_clock _ _ _ _ Fall)as Earlier.
cbn[Y3G extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Lookup;change(code u)with(code s)in Lookup;rewrite(proj1 Ms),Yadf in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Open with evaluate(_,?x)=_=>set(entry:=x)in*end.
lazymatch type of After with evaluate(_,?x)=_=>set(ready:=x)in*end.
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt prev);lia).
pose proof(Ybp entry msg 120)as L.
pose proof(YGE entry opened parent msg fp msg _ value Ms Ev eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Open)as Fit.
assert(C:Yqo entry)by(exists prev;exact Cur).
pose proof(YG7 entry opened _ Ms A Open Logic.I)as Arena.
destruct(YT0 entry opened parent(n2w 1)msg fp msg _ _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit Open Arena)as(child&rec& -> &Act&Current&Bottom&Gap&_).
destruct(YdbO entry opened parent(n2w 1)msg _ Ms A Ev C eq_refl eq_refl Open)as(ch& [= <-] &_&Fr&Zero&_).
destruct(Yawj entry opened parent(n2w 1)msg fp msg _ gas bank _ Ms Ev C eq_refl eq_refl Fp Sp Order(N.le_refl _)Room L Fit BodyGas BodyBank Open)as(ch&Far& [= <-] &_&Top&Ptr&Charge&_).
destruct(Yaym entry opened parent(n2w 1)msg fp msg _ gas bank _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit BodyGas BodyBank Open)as(ch& [= <-] &_&_&_&Spill).
destruct(Y3g entry opened parent prev(n2w 1)msg _(proj1 Ms)Ev Cur eq_refl eq_refl Open)as(c&r& [= <-] &_&Cr&Link).
rewrite Current in Cr;injection Cr as<-.
destruct(Keys(strlit "child_mark")ltac:(cbn[YfI List.In List.map];intuition))as(mark&Mark).
destruct(Keys(strlit "child_mem_mark")ltac:(cbn[YfI List.In List.map];intuition))as(mem&Mem).
destruct(YhBH root start ready fin rec parent prev(n2w 1)msg mark mem ret Ready(YQ _ _ _ _ Open Ms)Current Link Mark Mem Keys After)as(head&last&out&At&Mh&Gl&Keep&Saved&_&_&Start&End).
assert(H:forall a,w2n child<=w2n a ->memory head a=memory opened a).
{ intros a I;apply Keep;intros(i&B& ->);rewrite Yq in I by lia;lia. }
assert(Fields:forall i,i<280 ->Yj head child i=Yj opened child i).
{ intros i I;apply H;rewrite Yq by lia;lia. }
exists head,last,out,child,rec.
split;[exact At|split;[exact Mh|split]].
- unfold Ybh;rewrite Gl;exact(Ytt _ entry _ _(strlit "evm_empty")Empty Open).
- unfold YF;rewrite Gl.
split;[exact Act|split;[exact Current|split;[exact Fr|split;[exact Bottom|split;[exact Gap|split;[exact Top|split;[exact Saved|]]]]]]].
rewrite !Fields by lia.
split;[exact Ptr|split;[exact Zero|split;[exact Charge|split;[exact Spill|split]]]].
+intros a B;rewrite H by lia;exact(Far Empty a B).
+split;[|exact(conj Start(eq_trans Data End))].
destruct A as(hp&f&sp& (Hp&Fp1&Sp1) &Ord).
unfold YAv in Fp;unfold scratch_key in Sp.
rewrite Fp in Fp1;injection Fp1 as<-;rewrite Sp in Sp1;injection Sp1 as<-.
assert(PtrA:YaK entry hp fp msg)by(exact(conj Hp(conj Fp Sp))).
destruct(YVm entry opened parent(n2w 1)msg hp fp msg _ Ms Empty PtrA Ord(or_intror(N.le_refl _))Room Fit Ev C eq_refl eq_refl Open)as(Ho&Heap&_).
assert(Gentry:globals head=globals opened)by exact Gl.
assert(Kept:forall key,List.In key Yyc ->FLOOKUP(globals head)key=FLOOKUP(globals s)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[Check Key].
rewrite Gentry,(Yar key _ Check(Yi guestFn_frame_open,entry) (proj1 Ms)Key _ _ Open);reflexivity. }
split.
*exists hp;constructor.
-- exact Hp.
-- unfold Yo;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
-- exact(conj(N.le_refl _)(proj1(proj2 Ord))).
-- exact(Kept _(or_intror(or_introl eq_refl))).
-- exact(Kept _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Mh),(proj2 Ms).
-- exact(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path))).
-- intros a Early;assert(Low:w2n a<scratchStart)by(destruct Ord as(_&Lim&_);lia).
rewrite Keep;[exact(Heap a Low)|intros(i&I& ->);rewrite Yq in Low by lia;lia].
*split.
-- assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yi guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbI _ _(Ybx _ 10)_ Check entry opened _(proj1 Ms)Open);reflexivity.
-- split.
++destruct(YbV3 entry opened parent(n2w 1)msg fp msg _ _ Ms Empty Ev C eq_refl eq_refl Fp Sp Order(or_intror(N.le_refl _))Room L Fit Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Current in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto.
++destruct(YfTO entry opened parent(n2w 1)msg fp msg(ValWord child)Ms Ev C eq_refl eq_refl Fp Sp
ltac:(destruct Ord as(_&_&O3&_);exact O3)Order ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Current in Cur3;injection Cur3 as<-.
apply(YtJ opened head child _ Fr Fo);intros cell Later.
apply Keep;intros(i&I& ->);rewrite !Yq in Later by lia;lia.
Qed.
End Qbsy.
Module Qbsz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG1 QbVu QbVv QY QT Qag Qa2 Qe5 Qd2 Qf5 Qcc QjA QbD Qap QfQ Qak QaF QbBM QbG QaU Qbn QQ QnA Qs5 Qab QgI QbBF Q8X QdG Q5J QW1 Q5S Qj4 Qaf QJ Qbu Qac Qah QdN Qaa QN QG QbAF QlO QxC Qgx Qae Qam Qbst Qbsj Qbsn QZ Qf9 Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhBK input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Ykq mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YhB0 ev a ->evaluate(Ykq,mid)=(r,last) ->YaX r ->YBB last a<=YBB mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\YBB s a<=YBB mid a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s t E;unfold P,YBB;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yd0 Ykq mid P Ykq).
{ refine(Yyp _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf7 _ YbSd p Q s t rr(YP _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YP _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbSd _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yh(strlit "run_precompile")=Some([(strlit "idx",One)],(Yhh,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yhh ls rt)by(exists vs;auto).
split.
*pose proof(YAn _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:Ymw(strlit "run_precompile")=true))as B.
rewrite(Yar _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*refine(N.le_trans _ _ _(YhBA input ctxt initial k p s args ls rt ev a rr t D(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside Body Good)_).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active(N.le_refl _))Run Flow)).
Qed.
Theorem YhBL input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YhB0 ev a ->Yj en ev 112=panSem.Word msg ->YiC en msg ->evaluate(prologue,en)=(r,t) ->Yaf r ->YBB t a<=YBB en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yh)by(change(code initial=Yh);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(YdA2 en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ unfold YBB;rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yays en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YW1 en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ya9(strlit "ev")112)(Seq YuR Ykq):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuR Ykq)(YC2 en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Ykq mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
unfold YBB;rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite<- (f_equal fst Same:memory mid=memory en).
exact(YhBK input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch ltac:(destruct r;exact Flow||contradiction)).
Qed.
Theorem YhBM input ctxt initial k en ev msg r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->Yj en ev 112=panSem.Word msg ->YiC en msg ->evaluate(prologue,en)=(r,t) ->Yaf r ->spendable t ev<=spendable en ev.
Proof.
intros D Site Active Record Ptr Quiet Run Flow.
assert(B:forall i,i=64 \/i=192 ->Ybj t ev i<=Ybj en ev i).
{ intros i Which.
assert(Above:scratchStart<=w2n(ev+n2w i)%w).
{ pose proof Record as(Lo&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Lo.
rewrite Yq by(destruct Which as[->| ->];change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YhBL input ctxt initial k en ev msg _ r t D Site Active Record Above(ex_intro _ i(conj Which eq_refl))Ptr Quiet Run Flow). }
exact(N.add_le_mono _ _ _ _(B 64(or_introl eq_refl))(B 192(or_intror eq_refl))).
Qed.
End Qbsz.
Module Qbt0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG1 QbVu QbVv QY QT Qag Qa2 Qe5 Qd2 Qf5 Qcc QjA QbD Qap QfQ Qak QaF QbBM QbG QaU Qbn QQ QnA Qs5 Qab QgI QbBF Q8X QdG Q5J QW1 Q5S Qj4 Qaf QJ Qbu Qac Qah QdN Qaa QN QG QbAF QlO QxC Qgx Qae Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qbsz QbrB QZ Qf9 Qa8 Qrd Qpv QbER.
Theorem YhBN input ctxt s0 k s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yi guestFn_frame_start)s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yj s ev 112=panSem.Word msg ->YiC s msg ->w2n msg+176<=dimword 64 ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev/\
(forall a,scratchStart<=w2n a ->Yg5g ev a ->YeF ev rec a ->memory t a=memory s a).
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Quiet Room Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YTE _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yar _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yar _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "ev")=Some(ValWord ev) /\
spendable before ev<=spendable z ev/\
forall a,YeF ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));destruct(Bind _ B)as(Ez&Cz).
split;[exact B|split;[exact Logic.I|]].
unfold spendable,Ybj,Yj;rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact Cz|split;[exact Ez|split;[reflexivity|intros;reflexivity]]].
- destruct(Yhz handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhR z(strlit "evm_empty")).
refine(Ytt _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnS st u ev rec err rv[strlit "ev"]eq_refl Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v)).
split;[exact B|split;[reflexivity|]].
rewrite(f_equal globals Res:globals before=globals u).
split;[exact Cu|split;[rewrite(Keys _(or_introl eq_refl));exact V|split]].
+change(spendable(Yl before)ev<=spendable(Yl z)ev).
rewrite Res,<-Hst;exact(Yh7h st u ev rec err rv Mst Fr Gap V R Em Loc Hand).
+intros a Away;rewrite(f_equal memory Res:memory before=memory u),(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Eb&Debit&Kb).
destruct(YJV _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Keep:forall a,a<>(rec+n2w 32)%w ->memory t a=memory before a).
{ intros a Safe;rewrite(f_equal memory End:memory t=memory last);destruct W as[Eq|(_&H)];[rewrite Eq;reflexivity|exact(H _ Safe)]. }
assert(Q:YiC en msg)by(exact(YfZD s en msg Room(f_equal memaddrs Entry)ltac:(intros;now rewrite Mem)Quiet)).
assert(P:Yj en ev 112=panSem.Word msg)by(unfold Yj;rewrite Mem;exact Ptr).
assert(Ee:YF en ev)by(unfold YF;now rewrite Glo).
unfold YF;rewrite Gt;split;[exact Eb|split;[exact Rb|split]].
- pose proof(YhBM input ctxt s0 k en ev msg rr z D Ren Ee Fr P Q B Flow)as Z.
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
transitivity(spendable before ev).
+unfold spendable,Ybj,Yj;rewrite !Keep;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
+transitivity(spendable z ev);[exact Debit|].
change(spendable z ev<=spendable(Yl s)ev);rewrite<-Entry;exact Z.
- intros a Above Out Away;rewrite(Keep a(proj2 Away)),(Kb a Away).
rewrite(Yg6I input ctxt s0 k en ev msg a rr z D Ren Ee Fr Above Out P Q B Flow),Mem;reflexivity.
Qed.
End Qbt0.
Module Qbt1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrD QTF Q1z QRi Qbse Qbsh Qyq Qar QY Qgw QT QU Qgq Qb0 Qan Qe7 Qap QaF Qf1 QbK Qaj QaD Qk3 QQ Qa6 Qab Qai Qj4 QfZ QJ Qac Qaa QN QG Qf9 Qaz Qau Qbsv QbfS Qbsw QbS.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qbsy Qbt0 QbER QcZ QZ QbG Qd2 Qa8 Qpv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhBO input ctxt s0 k(s en fin:S)value ev rec m fp bank gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YH ev ->w2n rec+104<=w2n ev ->Y8 en ->reached QG.entry_call start(Yi guestFn_start_child)en ->evaluate(Yi guestFn_start_child,en)=(Some(panSem.Return value),fin) ->Ya en(strlit "cm")m ->Ya en(strlit "kind")(n2w 1) ->YiZ en YfI ->YF en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->Yj en m 40=panSem.Word gas ->Yj en m 48=panSem.Word bank ->
(YiC en m \/ (Ygjz en m/\ exists lower,YD QG.entry_call start lower/\YC QG.entry_call start lower/\lower<=clock fin)) ->Yd1 s en ev rec ->Ydw en ev ->spendable en ev+w2n gas+2<=spendable s ev ->Yly s fin ev rec.
Proof.
intros D start M Fr Gap Arena Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Mode Obs Len Credit.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(Yez input ctxt s0 k _ _ en(strlit "evm_empty")D Reach ltac:(cbn;auto))as Empty.
destruct(YhBJ(Yi guestFn_start_child)en en fin ev rec m fp gas bank value(reached_root _ _)Me Arena Empty Ev Cur Cm Kind Keys Fp Sp Fits Below Gas Bank Child)as(head&last&out&c&r&LocalSite&Mh&Em&Act&R&Fc&Base&Sep&EndC&Link&Msg&Zero&G&Spill&High&Frame&Run&End).
pose proof(Yn _ _ _ _ _ _ Reach LocalSite)as Site.
assert(Room:w2n m+176<=dimword 64)by(pose proof(w2n_lt rec);lia).
assert(Result:YF last c/\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\
spendable last c<=spendable head c/\
(forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->Yg5g c a ->YeF c r a ->memory last a=memory head a)).
{ destruct Mode as[Quiet|(Rows&lower&U&P&Time)].
- assert(Q:YiC head m)by(exact(YfZD en head m Room(eq_trans(proj2 Mh)(eq_sym(proj2 Me)))High Quiet)).
destruct(YhBN input ctxt s0 k head last c r out m D M Site Em Act R Fc Sep Base Msg Q Room Run)as(Al&Cl&Paid&Protect).
refine(conj Al(conj Cl(conj Paid _)));intros a A _;apply Protect;lia.
- destruct Frame as((hp&Heap) &J&SO&Fresh).
assert(Q:Yyw head c r m).
{ refine(conj _(conj SO Fresh));refine(YhBF en head m hp Heap J _ _ Rows);unfold Yj;apply High;rewrite Yq by lia;lia. }
exact(YhBD input ctxt s0 k lower head last c r out m D M Site Em Act R Fc Sep Base Msg Q U P(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ LocalSite Child Run))Run). }
destruct Result as(Al&Cl&Paid&Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite Yq by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280/\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+rewrite Eq,Yq in L by lia;lia.
+rewrite Eq,Yq in H by lia;lia.
+apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite Yq in B by lia;lia]. }
assert(Fields:forall i,i<280 ->Yj fin ev i=Yj en ev i).
{ intros i I;apply Above;rewrite Yq by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yq by lia;lia|lia].
- split;[apply(YrN en fin ev Len);exact(Fields 32 ltac:(lia))|].
right;exists c,r,(n2w 1),m.
unfold YF;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[discriminate|]]]]]].
split.
+assert(K:forall i,i<104 ->i<>32 ->Yj fin r i=Yj head r i).
{ intros i I Ne;apply Ext;[rewrite Yq by lia;lia|left;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold YiM;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
+split.
*apply YdIJ;unfold Yj;rewrite Ext;[exact Zero|rewrite Yq by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
*assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,Ybj;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,Ybj,Yj;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
assert(Total:spendable head c=w2n gas)by(unfold spendable,Ybj;rewrite G,Spill;change(w2n gas+0=w2n gas);lia).
lia.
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
Import QbrD QTF Q1z QRi Qbse Qbsh Qyq Qar QY Qgw QT QU Qgq Qb0 Qan Qe7 Qap QaF Qf1 QbK Qaj QaD Qk3 QQ Qa6 Qab Qai Qj4 QfZ QJ Qac Qaa QN QG Qf9 Qaz Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBP input ctxt s0 k sys lower h op t ret ev rec kb:let f0:=YaA op in let body:=Yi f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(op=244 \/op=250) ->Yl h=Yl s ->evaluate(body,h)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Ydw s ev ->
(forall en fin value m fp bank gas,reached main sys(Yi guestFn_start_child)en ->evaluate(Yi guestFn_start_child,en)=(Some(panSem.Return value),fin) ->Ya en(strlit "cm")m ->Ya en(strlit "kind")(n2w 1) ->YiZ en YfI ->YF en ev ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m) ->FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp) ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n rec ->Yj en m 40=panSem.Word gas ->Yj en m 48=panSem.Word bank ->YiC en m ->Yd1 s en ev rec ->Ydw en ev ->spendable en ev+w2n gas+2<=spendable s ev ->Yly s fin ev rec) ->Yly s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len Start.
refine(YhAd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t ret ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(Yn _ _ _ _ _ _ Hit Path)as At.
pose proof(Yn _ _ _ _ _ _ Sys At)as Reach.
pose proof(Ywe input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Ywm _ _ _ _ At)))as Ga.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YhAj s en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)as(u&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor&Fits&Below&Gas&Bank&Transfer&_&_&_&Seen&Al&Paid).
change(Yly s(Yl mid)ev rec);rewrite Same.
exact(Start u fin value m fp bank gas(Yn _ _ _ _ _ _ At Site)Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(Transfer Quiet)Seen Al Paid).
Qed.
End Loss.
End Qbt2.
Module Qbt3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrD QTF Q1z QRi Qbse Qbsh Qyq Qar QY Qgw QT QU Qgq Qb0 Qan Qe7 Qap QaF Qf1 QbK Qaj QaD Qk3 QQ Qa6 Qab Qai Qj4 QfZ QJ Qac Qaa QN QG Qf9 Qaz Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qbsi Qbt1 Qbt2.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem priced_return input ctxt s0 k sys lower h op t ret ev rec kb:let f0:=YaA op in let body:=Yi f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(op=244 \/op=250) ->Yl h=Yl s ->evaluate(body,h)=(Some(panSem.Return ret),t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Ydw s ev ->Yly s t ev rec.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len.
refine(YhBP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t ret ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len _).
intros en fin value m fp bank gas Site.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Reach.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YhAm input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Ywm _ _ _ _ Site)))as Ga.
intros Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank Quiet.
exact(YhBO input ctxt s0 k s en fin value ev rec m fp bank gas D M Fr Gap Ga Reach Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl Quiet)).
Qed.
End Loss.
End Qbt3.
Module Qbt4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrD Q1z QRi Qbs6 QbsO QbsK Qbcv QbsU Qyq Qar QT QU Qgq Qb0 Qan Qe7 Qap Qf1 QbK Qaj QaD Qk3 QQ Qa6 Qai Qpa QJ Qac Qaa QN QG Qf9 Qaz Qks Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import QbsY QbrE QTF QfZ Qk7 Qbsd Qbt3.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBQ input ctxt s0 k sys lower h op t ret ev rec kb:let f0:=YaA op in let body:=Yi f0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(op=244 \/op=250) ->Yl h=Yl s ->evaluate(body,h)=(ret,t) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Ydw s ev ->match ret with|Some(panSem.Return _) =>Yly s t ev rec|Some(Exception tag _) =>tag=strlit "EvmErr" ->Yq5 s t ev rec|_=>True
end.
Proof.
intros f0 body D start main Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len.
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- exact(priced_return s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op t value ev rec kb D Sys Hit U P Time Sponge KeyGap Order Op H Run Before After Buf Arena Mx Fr Gap St Layout Init Seed Len).
- intros ->.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(Ygdm s bs pl rows n bo arr tx log buf msg fence first
input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
assert(W:YhA4 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec).
{ refine(YhA5 s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec
Kind H Before After Arena Mx Fr Gap St Init Safe Pricing _).
intros site args y p ls rt v z.
exact(Yh9M input ctxt s0 k sys lower h f0 site args y p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first
D Sys Hit U P Time Sponge Order Gap). }
refine(YhAT start s h t op ev rec err Op M(Yn _ _ _ _ _ _ Sys Hit)Fr Gap Run _ _ _).
2:{ intros en Site.
pose proof(Yn _ _ _ _ _ _ Hit Site)as R.
exact(Ywe input ctxt s0 k lower en D U P(Yn _ _ _ _ _ _ Sys R)
(N.le_trans _ _ _ Time(Ywm _ _ _ _ R))). }
{ intros x Path.
destruct(YhAB s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec x Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Path)as(_&Fee&View).
split;[exact(View Len)|lia]. }
exact(YhAc s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec t err Op H Before After Buf Arena Mx Fr Gap St Layout Init Seed W Len).
Qed.
End Loss.
End Qbt4.
Module Qbt5.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbe QbsI Qxo QbdY QPD QbdX Qcf Q8h Qx7 QT Qap Qak QaF Qf1 QaN QQ Qab Qao QJ Qa4 Qaa QN.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Lemma YhBR {F} target(o:state 64 F) (u next:state 64 F)q ev(rec:word 64):mapped next ->YH ev ->w2n rec+104<=w2n ev ->YF next ev ->YlW o ev rec next ->caller_path Yb0 target u(Dec(strlit "reservoir")One(Ya9(strlit "ev")72)(Seq YgfM q))next ->exists x,reached(Dec(strlit "reservoir")One(Ya9(strlit "ev")72)(Seq YgfM q))next q x/\
caller_path Yb0 target u q x/\YlW o ev rec x.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YgfM,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];refine(YhA0 YgfM st last o ev rec None _ _ Fr Gap View E Logic.I);
[vm_compute;reflexivity|exact Mnext]end.
Qed.
Definition YhBS {F} op(h o:state 64 F)ev rec:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeC op)h ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->YlW o ev rec x ->YlW o ev rec z.
Lemma YhBT {F} op(h next u o:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YhBS op h o ev rec ->reached(Yi(YaA op))h(Y4T op)next ->YlW o ev rec next ->caller_path Yb0 target u(Y4T op)next ->YlW o ev rec u.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(YgfN op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(YhBR _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x&Site&Tail&Len).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YgfL _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YgfO _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run Len)as Same.
destruct(YfJ _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(Ylt _ _ _ _ At)C)).
pose proof(Ydq _(YbV 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
exact(YHX o z u ev rec(eq_trans(eq_sym Data)Back)Same).
Qed.
End Qbt5.
Module Qbt6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjh Qbe QkL Q3h QCV QbcO QHV QbW5 Q1z QbbY QRi QbbQ QPD QTS Qyq Qar Qx7 QT QU Qkh Qfa Qb0 Qan QZ Qap QbEa Qbp QaF Qf1 Qaj Qm5 QaD QgB Qgv Qk3 Qyh QQ Qa6 Qfq Qab Qai Qao QJ QaV Qac Qah Qaa QN QbGP QkC QG Qam Qau Qad Qee QbfI QbfU Qbbu QSw.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma YhBU input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n rec+104<=w2n ev ->Yaz x ev rec ->Yet x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb0(Yi f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YE4 bs tx(set_locals ls(dec_clock x)) ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros D start main Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcE x ev rec St)as Low.
intros a Bound.
exact(Yfep input ctxt s0 k sys sys en z target v a top lower bs pl rows n bo arr tx log builder msg fence first
D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
Theorem YhBV input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->C en ->evaluate(Yi guestFn_get_account,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yf5 en bs tx target Read Mode)as(Kp&Kb).
destruct(Y6T input ctxt s0 k en z ret lower ev rec bs pl rows n bo arr tx log builder msg fence first
D At U P Run T(proj1 Cell)RM Sponge target Kp Kb Addr)as(R&High).
intros q Hq;apply High;lia.
Qed.
Theorem YhBW input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account_optional)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->Yd6 en bs tx target ->C en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode(((Reg&Cell) & ((Rows&Cache) &aa&ak&Linked) & (Ix&Ord&Links) &Saved) &Bf&Ga)Run.
pose proof(YaO _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
assert(T:lower<=clock z)by lia.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as M.
destruct(YeX en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Yf5 en bs tx target Read Mode)as(Kp&Kb).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory en q).
{ intros q Hq;exact(YfaB input ctxt s0 k en z target ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D At RM Kp Addr Sp ltac:(lia)ltac:(lia)U P Run T). }
intros q Hq;apply High;lia.
Qed.
Theorem YhBX input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=Ye9 o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_is_account_alive)en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->Ya en(strlit "addr")target ->(w2n Yz<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yi guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->forall q,w2n rec<=w2n q ->memory z q=memory en q.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YkT o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yi body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yi guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yi body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yi guestFn_get_account_optional)in Run end.
destruct(evaluate(Yi guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(YhBW input ctxt s0 k sys x y _ lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys At U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl(or_introl Mode) (Move en x eq_refl eq_refl eq_refl Live)B)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydq _(YbV 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
intros q Hq;transitivity(memory y q);[exact(f_equal(fun m=>m q)(f_equal fst Data))|exact(Mid q Hq)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBY input ctxt s0 k sys h op ev rec a lower kb:let f0:=YaA op in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
(op=241 \/op=242) ->mapped h ->YF h ev ->Yl h=Yl s ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb0(Yi f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->
(f=strlit "get_account" ->sender_site site=true) ->Live ev rec a z/\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell
site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
destruct Names as[->| ->].
- destruct(Ygk6 bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(Ygb3 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
exact(conj New High). }
assert(KeyArg:Yd6 en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgTf input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YhBV input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YWz op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yz<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yz)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
split.
+exact(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(YhBX input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qbt6.
Module Qbt7.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbsJ QbIp QaN QaC QJ Qac QN.
Open Scope N_scope.
Fixpoint value_straight(allow:mlstring->bool) (p:prog 64):bool:=match p with|panLang.Skip|Assign Local _ _=>true|DecCall _ _ f _ q=>allow f&&value_straight allow q|Seq a b|If _ a b=>value_straight allow a&&value_straight allow b|Call(Some(None,None))f _=>allow f|_=>false end.
Fixpoint value_prefix(mark:prog 64->bool) (allow:mlstring->bool) (p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>value_prefix mark allow q|Seq a b=>value_straight allow a&&value_prefix mark allow b|DecCall _ _ f _ q=>allow f&&value_prefix mark allow q|_=>false end.
Section PricePath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yl y=Yl x ->P x ->P y.
Local Opaque evaluate Yh.
Lemma YhBZ root(start:state 64 F)allow(env:forall f,allow f=true ->YhA2 P root start f)p:value_straight allow p=true ->forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;cbn[value_straight];try discriminate.
- intros _ s t R E;rewrite evaluate_eqn in E;injection E as<-;trivial.
- destruct v;try discriminate.
intros _ s t R E Ps;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
injection E as<-;eapply(Data s);[reflexivity|exact Ps].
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
- intros H initial t R E Ps;apply Bool.andb_true_iff in H as[A B].
destruct(Yflc _ _ _ _ _ _ _ E)as(body&ls&rt&val&z&last&Enter&Run&Child&Tail& ->).
refine(Data last(QaC.YcQ initial last m)eq_refl(IHp B _ _(reached_child _ _ _ _ _ _ R Child)Tail _)).
refine(Data z(set_var m val(set_locals(locals initial)z))eq_refl(env _ A _ initial _ body ls rt z val _ R Ps Enter Run));split;reflexivity.
Qed.
Lemma value_prefix_sound root(start:state 64 F)allow(env:forall f,allow f=true ->YhA2 P root start f)mark target u p s:caller_path mark target u p s ->value_prefix mark allow p=true ->reached root start p s ->P s ->P u.
Proof.
induction 1;intros Checked R Ps;[exact Ps| | |].
- cbn[value_prefix]in Checked;rewrite H in Checked;eapply IHcaller_path;[exact Checked|eapply reached_child;[exact R|eapply dec_run;eassumption]|eapply(Data s);[reflexivity|exact Ps]].
- cbn[value_prefix]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply seq_right_run;eassumption]|].
eapply YhBZ;[exact env|exact A|eapply reached_child;[exact R|apply seq_left_run]|exact H0|exact Ps].
- cbn[value_prefix]in Checked;rewrite H in Checked;apply Bool.andb_true_iff in Checked as[A B].
eapply IHcaller_path;[exact B|eapply reached_child;[exact R|eapply continuation_run;eassumption]|].
eapply(Data mid);[reflexivity|];refine((env _ A _ _ _ _ _ _ _ _ _ R Ps H0 H1));split;reflexivity.
Qed.
End PricePath.
End Qbt7.
Module Qbt8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsI QCV QbXv QbbE QB3 QbW5 Q1z QbbY QRi QNO QbsF QbXz QTS QSP QbXu QbrR Qbt7 Qum Qar Qx7 QJb QY QT Qb0 Qe7 QZ Qap Qbp Qf1 QaD QaU QUH QbNL QdE QaN Qyw QQ Qab Q4s Qao QJ Qac Qah QN Qa8 Qf9 Qa53 QNn Qam Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhBa(h:S)f0 ev rec:=forall site f args x p ls rt val z,
(f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb0(Yi f0))h site x ->Live ev rec(ev+n2w 112)%w x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec(ev+n2w 112)%w z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Definition YhBb(f:mlstring):bool:=existsb(fun x=>bool_decide(x=f))
(List.map strlit["warm_address";"calculate_delegation_cost";"charge_gas";"ext_code_of";"charge_state_gas";"is_account_alive"]).
Lemma YhBc h f0 ev rec target x u p:mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YhBa h f0 ev rec ->reached(before_mark Yb0(Yi f0))h p x ->caller_path Yty target u p x ->value_prefix Yty YhBb p=true ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\
(forall o,YlW o ev rec x ->YlW o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YHc x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypa x0 z ev ->(Links ev x0/\Tables x0/\Ylw s x0 ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x0 z ev msg Saved(YQj x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\
(forall o,YlW o ev rec x ->YlW o ev rec y)).
refine(value_prefix_sound I _ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E(Ly&Y&V);split.
+exact(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)Ly).
+split;[|intros o View;exact(YHX o y z ev rec(f_equal(@Yy _)E)(V o View))].
change(spendable(Yl z)ev<=spendable x ev);rewrite E;exact Y.
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgSU s bs tx msg fence first ev rec a Fr Gap Cls(fun w=>Links ev w/\Tables w/\Ylw s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(YvA _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(Ykf _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YvA _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(Yfgv _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh9t ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdK3 _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
2:{ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybj,Yj;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(YrN y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Iy))))))as Ev.
split.
*exact(setup_state_charge s bs tx msg fence first ev rec a Fr Gap Hand(fun w=>Links ev w/\Tables w/\Ylw s w ev msg)Move _ h site args M Here y b ls rt _ z At Iy Enter Body Good).
*split.
-- exact(N.le_trans _ _ _(Yh85 y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y).
-- intros o View;destruct(V o View)as(Rj&Len);split.
++exact(YfzE _ h o ev rec site args M Fr Gap Here y b ls rt _ z At Rj Enter Body Good).
++refine(YrN y z ev Len _).
destruct Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 My)QUH.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K' &Fw).
unfold Yj;apply(YGH(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
Qed.
End Loss.
End Qbt8.
Module Qbt9.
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
Import Qmf QfI QbeQ QbsB QbsC Qa52 Qx7 QVb Qa54 QY QT QU Qgd Qap QaL QaG Qak QaF Qf1 Q6u QaN QQ QGz QiO Qc5 QaE QJ Qah Qa55 QN Qat Qa8 Qf9 QNn Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YhBd(value:v 64):N:=if bool_decide(value=YJi)then 0 else 2300.
Definition value_args:list(exp 64):=[loc "value";loc "gw";Ya9(strlit "ev")64;Const(n2w 0);Const(n2w 0)].
Definition YhBe tail:=DecCall(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")value_args(Seq YaoA tail).
Definition YaFU(value:v 64)request left:=FEMPTY|++List.combine(map strlit["value";"gas";"gas_left";"memory_cost";"extra_gas"])
[value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)].
Lemma YhBf value request left pc ls rt:lookup_code Yh(strlit "calculate_message_call_gas")
[value;ValWord request;ValWord left;ValWord(n2w 0);ValWord(n2w 0)] =Some(pc,(ls,rt)) ->
(pc,ls,rt)=(Yi guestFn_calculate_message_call_gas,YaFU value request left,Comb[One;One]).
Proof.
unfold lookup_code;assert(D:FLOOKUP Yh(strlit "calculate_message_call_gas")=Some([(strlit "value",Comb[One;One;One;One]);(strlit "gas",One);(strlit "gas_left",One);(strlit "memory_cost",One);(strlit "extra_gas",One)],
(Yi guestFn_calculate_message_call_gas,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D;match goal with|- context[bool_decide ?P]=>destruct(bool_decide P)end;intro E;[injection E as<- <- <-;reflexivity|discriminate E].
Qed.
Lemma YhBg {F} (s t:state 64 F)value request left out:code s=Yh ->evaluate(Yi guestFn_calculate_message_call_gas,set_locals(YaFU value request left)s)=(Some(panSem.Return out),t) ->exists debit child,out=panSem.RStruct[ValWord debit;ValWord child] /\
w2n child<=w2n debit+YhBd value/\ Yy t=Yy s.
Proof.
intros C E;set(st:=set_locals(YaFU value request left)s)in*.
destruct(YaSf st t left request out C eq_refl eq_refl eq_refl eq_refl E)as(stipend&Cases&Zero&debit& -> &Clamp).
exists debit,(debit+stipend)%w;split;[reflexivity|split].
- unfold word_add;rewrite w2n_n2w.
eapply N.le_trans;[apply N.Div0.mod_le|].
apply N.add_le_mono_l;unfold YhBd;destruct(bool_decide(value=YJi))eqn:Z.
+apply bool_decide_spec in Z;subst value;rewrite(Zero eq_refl);reflexivity.
+destruct Cases as[->| ->];[apply N.le_0_l|reflexivity].
- exact(YTh _(@Ytn F 2)_ reserve_pure st t _ C E).
Qed.
Theorem YhBh {F}(s site:state 64 F)mark target tail ev request value:mark(Seq YaoA tail)=false ->mark(YhBe tail)=false ->FLOOKUP(locals s)(strlit "value")=Some value ->mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->caller_path mark target site(YhBe tail)s ->exists next debit child,caller_path mark target site tail next/\
FLOOKUP(locals next)(strlit "mcg")=Some(panSem.RStruct[ValWord debit;ValWord child]) /\
reached(YhBe tail)s tail next/\YF next ev/\spendable next ev+w2n child<=spendable s ev+YhBd value.
Proof.
intros SeqOff Off Value M Fr Act Gw Path.
pose proof(proj1 M)as C.
unfold YhBe in Path.
destruct(Yh9m mark target site s(strlit "mcg") (Comb[One;One]) (strlit "calculate_message_call_gas")value_args(Seq YaoA tail)Off Path)as(pc&ls&rt&v&mid& (vs&A&L&_) &Calc&More&Visit).
cbn[value_args OPT_MMAP]in A;change(eval s(loc "value"))with(FLOOKUP(locals s)(strlit "value"))in A;rewrite Value in A;change(eval s(loc "gw"))with(FLOOKUP(locals s)(strlit "gw"))in A;rewrite Gw in A.
destruct(eval s(Ya9(strlit "ev")64))as[val|]eqn:G;[|discriminate A].
destruct(YRn _ _ _ G)as([left] & ->);injection A as<-.
fold(ValWord left)in L;rewrite C in L;apply YhBf in L;injection L as -> -> ->.
destruct(YhBg(dec_clock s)mid value request left v C Calc)as(debit&child& -> &Clamp&Frame).
unfold Yy in Frame;injection Frame as Mem Gl.
pose proof(evaluate_code_invariant _ _ _ _ Calc)as Cm;change(code mid=code s)in Cm.
set(cont:=set_var(strlit "mcg") (panSem.RStruct[ValWord debit;ValWord child]) (set_locals(locals s)mid))in*.
destruct(Y04 _ _ _ _ _ _ More SeqOff)as(next&Charge&Rest).
destruct(YaL YI YaoA cont)as(j&W).
destruct(YCf cont next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&Args&Look&Pay&_& -> &_).
assert(Mcg:FLOOKUP(locals cont)(strlit "mcg")=Some(panSem.RStruct[ValWord debit;ValWord child]))by(unfold cont;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[OPT_MMAP eval loc]in Args;rewrite Mcg in Args;injection Args as<-.
change(code cont)with(code mid)in Look;rewrite Cm,C,YaTE in Look;injection Look as<- <- <-.
exists(set_locals(locals cont)paid),debit,child;split;[exact Rest|split;[exact Mcg|]].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Calc M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in*end.
split.
- destruct(Yao1 _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(YaoG entry paid ev before debit rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+w2n child<=spendable s ev+YhBd value).
pose proof(YfLn entry paid ev debit rv Mid Fr E eq_refl Pay)as Spend;change(spendable paid ev+w2n debit=spendable mid ev)in Spend.
assert(Same:spendable mid ev=spendable s ev)by(unfold spendable,Qa8.Ybj,Yj;change(memory mid=memory s)in Mem;now rewrite Mem);lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhBi(s site:S)op ev request value target:let body:=Yi(YaA op)in(op=241 \/op=242) ->FLOOKUP(locals s)(strlit "value")=Some value ->mapped s ->YH ev ->YF s ev ->Ya s(strlit "gw")request ->caller_path Yb0 target site(YhBe(YOa body))s ->exists gas rest,eval site YHw=Some(ValWord gas) /\
caller_path Yb0 target site(YMn body)rest/\
reached(YhBe(YOa body))s(YMn body)rest/\
YF rest ev/\spendable rest ev+w2n gas<=spendable s ev+YhBd value.
Proof.
intros body Kind V0 M Fr Act Req Path.
destruct(YhBh _ _ _ _ _ _ _ _ eq_refl eq_refl V0 M Fr Act Req Path)as(paid&debit&child&Walk&Mcg&Visit&E&Debit).
assert(Stable:preserves_to Yb0(strlit "mcg")(YOa body)=true).
{ unfold body;destruct Kind as[->| ->];vm_compute;reflexivity. }
pose proof(path_local _ _ _ _ _ _ Walk Stable)as Seen.
rewrite Mcg in Seen.
assert(Shape:YOa body=Seq YaoH(YMn body))by(unfold body;destruct Kind as[->| ->];reflexivity).
rewrite Shape in Walk,Visit.
destruct(Y04 _ _ _ _ _ _ Walk ltac:(unfold body;destruct Kind as[->| ->];reflexivity))as(rest&Store&Exit).
exists child,rest;split;[unfold YHw;cbn[eval];rewrite Seen;reflexivity|];split;[exact Exit|split].
{ rewrite Shape;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Store)). }
split.
- unfold YF;rewrite(proj2(Ybl _ _ _ _ Store));exact E.
- destruct(YtR _ _ _ _ Store)as(v&V).
destruct(YaoI _ _ _ _ V)as(a&b&_&_& ->).
destruct(YbK _ _ _ _ _ _(YdC paid _ ev 184 E)V Store)as(_&_&Keep).
unfold spendable,Ybj,Yj in Debit|-*.
rewrite !Keep by(intro H;apply Yds in H;change(dimword 64)with 18446744073709551616 in*;lia);exact Debit.
Qed.
End Qbt9.
Module QbtA.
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
Import asm.
Import Qmf QfI QbdV QbsC Qbt9 Qa52 Qa2S QnY QVb Qa54 QY Q6h QT QU Qgd Qap Qa51 QaF QdU Q6u QaN QQ QGz Qab QaE QJ Qah Qaa QN Qat Qa8 Qf9 QNn.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YhBj {F} target(s site:state 64 F)ev access transfer tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->Ya s(strlit "transfer_cost")transfer ->w2n access+w2n transfer<dimword 64 ->caller_path Yty target site(YaTF tail)s ->exists next,caller_path Yty target site tail next/\
reached(YaTF tail)s tail next/\YF next ev/\spendable next ev+(w2n access+w2n transfer)<=spendable s ev.
Proof.
intros M Fr Act A T Fit Path.
pose proof(proj1 M)as C.
unfold YaTF in Path.
destruct(Yh9m Yty target site s(strlit "need")One(strlit "add_sat")
[Op Add[YH8 "access_cost";YH8 "transfer_cost"];RField 0(YH8 "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YH8 "need"])tail)eq_refl Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(Ytn 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yy in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args.
destruct(eval s(RField 0(YH8 "x")))as[memory_cost|]eqn:Cost.
2:{ destruct(eval s(Op Add[YH8 "access_cost";YH8 "transfer_cost"]));discriminate Args. }
cbn[YH8 eval extra.OPT_MMAP]in Args;rewrite A,T in Args.
change(Some[ValWord(access+(transfer+n2w 0))%w;memory_cost]=Some vs)in Args;rewrite(proj1 WORD_ADD_0)in Args;injection Args as<-.
assert(Found:FLOOKUP Yh(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(YaL3 entry mid(access+transfer)%w val ltac:(unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord(access+transfer)%w)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord(access+transfer)%w));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee& -> &Bound)end.
unfold word_add in Bound;rewrite w2n_n2w,N.mod_small in Bound by exact Fit.
set(entry:=set_var(strlit "need") (ValWord fee) (set_locals(locals s)mid))in*.
destruct(Y04 _ _ _ _ _ _ More eq_refl)as(next&Charge&Rest).
destruct(YaL YI(panLang.Call(Some(None,None))(strlit "charge_gas")[YH8 "need"])entry)as(j&W).
destruct(YCf entry next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&V&Look&Pay&_& -> &_).
assert(Need:Ya entry(strlit "need")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[YH8 eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as<-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,YaTE in Look;injection Look as<- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Call M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in*end.
split.
- destruct(Yao1 _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(YaoG debit paid ev before fee rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+(w2n access+w2n transfer)<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YfLn debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qa8.Ybj,Yj.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.
Lemma YhBk {F} target(s site:state 64 F)ev access vz tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->Ya s(strlit "vz")vz ->w2n access<=3000 ->caller_path Yty target site(YaTG tail)s ->exists next,caller_path Yty target site tail next/\
reached(YaTG tail)s tail next/\YF next ev/\
spendable next ev+(w2n access+YaTH vz)<=spendable s ev.
Proof.
intros M Fr Act A V Small Path.
unfold YaTG in Path.
destruct(YUS _ _ _ _ _ _ _ _ Path eq_refl)as(init& [= <-] &SeqPath).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in*.
assert(First:reached(YaTG tail)s(Seq Ygf9(YaTF tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y04 _ _ _ _ _ _ SeqPath eq_refl)as(after&Step&Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(Vz:Ya first(strlit "vz")vz)by(unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
rewrite(evaluate_eqn(If _ _ _))in Step;cbn[evaluate_body YH8 eval]in Step;rewrite Vz in Step;cbn[ValWord word_cmp]in Step.
unfold YaTH;destruct(bool_decide(vz=n2w 0)).
+change(bool_decide(n2w 1=n2w 0:>word 64))with false in Step.
rewrite(evaluate_eqn(Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as<-.
destruct(YhBj _ _ _ _ access(n2w 11300)_(path_mapped _ _ _ _ M Rafter)Fr Act
ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;exact A)ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(change(w2n access+11300<18446744073709551616);lia)Next)as(u&Walk&R&Eu&Paid).
exists u;exact(conj Walk(conj(Yn _ _ _ _ _ _ Rafter R)(conj Eu Paid))).
+change(bool_decide(n2w 0=n2w 0:>word 64))with true in Step.
rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-.
destruct(YhBj _ _ _ _ access(n2w 0)_(path_mapped _ _ _ _ M Rafter)Fr Act
ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;exact A)ltac:(unfold Ya,first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(change(w2n access+0<18446744073709551616);lia)Next)as(u&Walk&R&Eu&Paid).
exists u;exact(conj Walk(conj(Yn _ _ _ _ _ _ Rafter R)(conj Eu Paid))).
Qed.
 
Lemma YhBl {F} target(s site test tested:state 64 F)ev access vz a b c d tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "access_cost")access ->Ya s(strlit "vz")vz ->100<=w2n access<=3000 ->FLOOKUP(locals test)(strlit "a")=Some(Yi2 a b c d) ->evaluate(Yi guestFn_u256_is_zero,test)=(Some(panSem.Return(ValWord vz)),tested) ->caller_path Yty target site(YaTG tail)s ->exists next,caller_path Yty target site tail next/\
reached(YaTG tail)s tail next/\YF next ev/\
spendable next ev+100+YhBd(Yi2 a b c d)+Yao0(Yi2 a b c d)<=spendable s ev.
Proof.
intros M Fr Act A V(Low&High)Value Test Path.
destruct(YhBk _ _ _ _ _ _ _ M Fr Act A V High Path)as(u&More&R&E&Debit).
exists u;split;[exact More|split;[exact R|split;[exact E|]]].
unfold YhBd,Yao0.
destruct(bool_decide(Yi2 a b c d=YJi))eqn:Z;[lia|].
assert(NZ:Yi2 a b c d<>YJi)by(intro H;apply(proj2(bool_decide_spec _))in H;congruence).
pose proof(YaSh _ _ _ _ _ _ _ Value NZ Test)as Flag;injection Flag as ->.
change(spendable u ev+(w2n access+11300)<=spendable s ev)in Debit;lia.
Qed.
End QbtA.
Module QbtB.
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
Import QbdV QbsC QbtA Qbt9 Qa2S QnY QY Q6h QT QU Qap Qa51 QaF Q6u QaN QQ QGz Qab QJ Qah Qaa QN Qa8 Qf9 Qa53 QNn.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YhBm {F}(s:state 64 F)a b c d:=exists test tested vz,Ya s(strlit "vz")vz/\
FLOOKUP(locals test)(strlit "a")=Some(Yi2 a b c d) /\
evaluate(Yi guestFn_u256_is_zero,test)=(Some(panSem.Return(ValWord vz)),(tested:state 64 F)).
Definition YhBn tail:=DecCall(strlit "vz")One(strlit "u256_is_zero")[YH8 "value"]tail.
Lemma YhBo {F} mark target(s site:state 64 F)a b c d tail:mark(YhBn tail)=false ->code s=Yh ->FLOOKUP(locals s)(strlit "value")=Some(Yi2 a b c d) ->caller_path mark target site(YhBn tail)s ->exists next,caller_path mark target site tail next/\
reached(YhBn tail)s tail next/\Yy next=Yy s/\
(forall k,k<>strlit "vz" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\
YhBm next a b c d.
Proof.
intros Off C V Path.
destruct(Yh9m mark target site s(strlit "vz")One(strlit "u256_is_zero")
[YH8 "value"]tail Off Path)as(pc&ls&rt&val&mid& (vs&Args&L&_) &Body&More&Visit).
cbn[extra.OPT_MMAP eval YH8]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yi guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(test:=st)in*end.
pose proof(@Yf7 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yi guestFn_u256_is_zero)eq_refl test mid _ C Body)as D.
assert(A:FLOOKUP(locals test)(strlit "a")=Some(Yi2 a b c d))by reflexivity.
assert(W:exists vz,val=ValWord vz).
{ destruct(bool_decide(Yi2 a b c d=YJi))eqn:Z.
- apply bool_decide_spec in Z;rewrite Z in A;exists(n2w 1);exact(YaSd _ _ _ A Body).
- exists(n2w 0);refine(YaSh _ _ _ _ _ _ _ A _ Body).
intro H;apply(proj2(bool_decide_spec _))in H;congruence. }
destruct W as(vz& ->).
eexists;refine(conj More(conj Visit(conj D(conj _ _)))).
- intros k Diff;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence.
- exists test,mid,vz;exact(conj eq_refl(conj A Body)).
Qed.
Lemma YhBp {F} target(s site:state 64 F)ev cc a b c d tail:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "value")=Some(Yi2 a b c d) ->
(cc=false ->YhBm s a b c d) ->caller_path Yty target site(YZ4 cc tail)s ->exists next,caller_path Yty target site tail next/\
reached(YZ4 cc tail)s tail next/\YF next ev/\spendable next ev+100+YhBd(Yi2 a b c d)+Yao0(Yi2 a b c d)<=spendable s ev.
Proof.
intros M Fr Act Value Prior Path.
unfold YZ4 in Path.
destruct(YUS _ _ _ _ _ _ _ _ Path eq_refl)as(init& [= <-] &SeqPath).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
assert(First:reached(YZ4 cc tail)s(Seq Yao5(if cc then YhBn(YaTG tail)else YaTG tail))first).
{ eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
destruct(Y04 _ _ _ _ _ _ SeqPath eq_refl)as(after&Step&Next).
pose proof(reached_child _ _ _ _ _ _ First(seq_right_run _ _ _ _ Step))as Rafter.
assert(A:Yy after=Yy s/\(forall k,k<>strlit "access_cost" ->FLOOKUP(locals after)k=FLOOKUP(locals s)k) /\exists fee,Ya after(strlit "access_cost")fee/\100<=w2n fee<=3000).
{
rewrite(evaluate_eqn Yao5)in Step;unfold Yao5 at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]|vs|nm vs]|];try discriminate Step.
destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[|discriminate Step].
injection Step as<-.
split;[reflexivity|split].
{ intros k Diff;unfold first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists(n2w 3000);split;[|split;vm_compute;discriminate||reflexivity].
unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-.
split;[reflexivity|split].
{ intros k Diff;unfold first;cbn[set_kvar set_var upd_locals set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists(n2w 100);split;[|split;vm_compute;discriminate||reflexivity].
unfold Ya,first;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
}
destruct A as(Same&Keep&fee&Bind&Bounds).
assert(Ready:exists z,caller_path Yty target site(YaTG tail)z/\
reached(YZ4 cc tail)s(YaTG tail)z/\Yy z=Yy s/\
Ya z(strlit "access_cost")fee/\YhBm z a b c d).
{ destruct cc.
- assert(Va:FLOOKUP(locals after)(strlit "value")=Some(Yi2 a b c d))by(rewrite Keep by discriminate;exact Value).
destruct(YhBo Yty _ _ _ _ _ _ _ _ eq_refl(proj1(path_mapped _ _ _ _ M Rafter))Va Next)as(z&N&R&D&K&T).
exists z;refine(conj N(conj(Yn _ _ _ _ _ _ Rafter R)(conj(eq_trans D Same)(conj _ T)))).
unfold Ya;rewrite K by discriminate;exact Bind.
- exists after;refine(conj Next(conj Rafter(conj Same(conj Bind _)))).
destruct(Prior eq_refl)as(test&tested&vz&Z&T).
exists test,tested,vz;split;[unfold Ya;rewrite Keep by discriminate;exact Z|exact T]. }
destruct Ready as(z&Walk&Rz&D&A&test&tested&vz&V&Val&Test).
assert(E:YF z ev)by(unfold YF;rewrite(f_equal snd D:globals z=globals s);exact Act).
destruct(YhBl _ _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Rz)Fr E A V Bounds Val Test Walk)as(u&End&R&Eu&Paid).
exists u;split;[exact End|split;[exact(Yn _ _ _ _ _ _ Rz R)|split;[exact Eu|]]].
unfold spendable,Qa8.Ybj,Yj in Paid|-*;rewrite(f_equal fst D:memory z=memory s)in Paid;exact Paid.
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
Import QfI QbdV QbsE QbeQ QbsB Qbt9 QbtB Qx7 QnY QY QT QU Qap Qa51 QaF Qf1 QaN QQ Qbk Qab QbB QJ Qah Qa55 Qaa QN Qa8 Qf9 Qa53 QNn QRv.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Definition YhBq tail:=DecCall(strlit "gw")One(strlit "sat_word")[Var Local(strlit "gasv")](YhBe tail).
Lemma YhBr {F} target(site s:state 64 F)tail:code s=Yh ->caller_path Yb0 target site(YhBq tail)s ->exists x request,caller_path Yb0 target site(YhBe tail)x/\
reached(YhBq tail)s(YhBe tail)x/\
Ya x(strlit "gw")request/\FLOOKUP(locals x)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\Yy x=Yy s.
Proof.
intros C Path.
unfold YhBq in Path.
inversion Path as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(Yfh _ Sv)as(request& ->).
pose proof Enter as(vs&Args&Look&Tick);rewrite C in Look.
assert(Check:arithmetic_function 1(strlit "sat_word")=true)by(vm_compute;reflexivity).
pose proof(Ytn 1 _ Check _ _ _ _ Look(set_locals ls(dec_clock s))_ _ C Call)as Same.
eexists;exists request;split;[exact P|split].
- eapply reached_child;[apply reached_root|eapply continuation_run;first[eassumption|reflexivity]].
- split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[reflexivity|exact Same]].
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
End QbtC.
Module QbtD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsH QbdV QbsE QbeQ Q1z QRi QbsB QbXz QTS QbtC Qbt7 Qbt8 Qbt9 QbtB Qar Qx7 Qa2S QnY QY QT Qb0 Qap Qa51 Qbp QaF Qf1 QaD QaN QQ Qab QJ Qa55 Qaa QN Qa8 Qf9 Qa53 QNn QRv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma YhBs {F} target(x:state 64 F)body h:caller_path Yty target x body h ->prefix_target(fun p=>Yb0 p||Yty p) []body=Some target ->Yb0 target=false ->caller_path Yty(before_mark Yb0 target)x(before_mark Yb0 body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yb0 Yty orb]in Test.
cbn[before_mark Yb0];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb0(Seq a b))eqn:C;[injection Test as<-;congruence|].
destruct(_&&_)%bool in Test;[|discriminate].
eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb0(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Lemma YhBt {F} (s w:state 64 F)cc ev a b c d tail:mapped s ->YH ev ->YF s ev ->FLOOKUP(locals s)(strlit "value")=Some(Yi2 a b c d) ->
(cc=false ->YhBm s a b c d) ->Y3V tail=true ->caller_path Y3V tail w(YZ4 cc tail)s ->spendable w ev+100+YhBd(Yi2 a b c d)+Yao0(Yi2 a b c d)<=spendable s ev.
Proof.
intros M Fr Act Val Prior Hit Path.
assert(P:caller_path Yty(request_site Skip)w(YZ4 cc(request_site Skip))s).
{ unfold YZ4,YaTG,YaTF in*.
inversion Path;subst;[discriminate|].
eapply after_dec;[reflexivity|eassumption|eassumption|].
destruct cc;cbn beta iota in*.
all:match goal with H:caller_path _ _ _(Seq _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_seq;[reflexivity|eassumption|]].
1:match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|]].
all:match goal with H:caller_path _ _ _(Dec _ _ _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_dec;[reflexivity|eassumption|eassumption|]].
all:match goal with H:caller_path _ _ _(Seq _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_seq;[reflexivity|eassumption|]].
all:match goal with H:caller_path _ _ _(DecCall _ _ _ _ _)_|- _=>inversion H;subst end;[discriminate|eapply after_bind;[reflexivity|eassumption|eassumption|eassumption|reflexivity|]].
all:match goal with H:caller_path _ _ _(Seq(Call _ _ _)_)_|- _=>inversion H;subst end.
all:try solve[destruct tail;first[discriminate Hit|discriminate]].
all:eapply after_seq;[reflexivity|eassumption|].
all:match goal with H:caller_path _ ?t _ ?t _|- _=>inversion H;subst;try congruence end.
all:apply at_mark;reflexivity.
}
destruct(YhBp _ _ _ _ _ _ _ _ _ _ M Fr Act Val Prior P)as(u&Q&_&_&Paid).
inversion Q;subst;try discriminate;exact Paid.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhBu(entry site h:S)op ev rec a b c d target:let body:=Yi(YaA op)in
let region:=YZ4(op=?242) (after_access body)in(op=241 \/op=242) ->mapped entry ->YH ev ->YF entry ev ->FLOOKUP(locals entry)(strlit "value")=Some(Yi2 a b c d) ->
((op=?242)=false ->YhBm entry a b c d) ->caller_path Yb0 target site region entry ->mapped h ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YhBa s bs pl rows n bo arr tx log buf address msg fence first lo h(YaA op)ev rec ->let pre:=before_mark Yb0 body in
reached pre h(YZ4(op=?242) (after_access pre))entry ->
(forall v,caller_path Y3V(after_access pre)v(YZ4(op=?242)(after_access pre))entry ->Live ev rec(ev+n2w 112)%w v) ->exists gas rest,eval site YHw=Some(ValWord gas) /\
caller_path Yb0 target site(YMn body)rest/\
reached region entry(YMn body)rest/\YF rest ev/\
spendable rest ev+w2n gas+100+Yao0(Yi2 a b c d)<=spendable entry ev.
Proof.
intros body region Kind M Fr Act Val Prior Path Mh Gap Stack Before AfterLog Writers pre At Init.
assert(Cut:prefix_target(fun p=>Yb0 p||Yty p) []region=Some(YhBq(YOa body)))by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YUt _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&After).
pose proof(YhBs _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark Yb0 region=YZ4(op=?242)(after_access pre))by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target(fun p=>Yty p||Y3V p) [] (YZ4(op=?242)(after_access pre))=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Yty(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:Y3V(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YUt _ _ _ _ _ _ _ P B Off)as(v&R&Middle).
pose proof(YhBt _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix Yty YhBb(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YhBc s bs pl rows n bo arr tx log buf address msg fence first lo h(YaA op)ev rec _ v x _ Mh Fr Gap Stack Before AfterLog Writers(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ R))Middle Check(Init v R))as(L&Less&_).
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 L))))))as Ex.
assert(Stable:preserves_to Yty(strlit "value")region=true)by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YhBr _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Keep&Same).
rewrite Value,Val in Keep.
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(YhBi u site op ev request _ target Kind Keep(path_mapped _ _ _ _ Mx Step)Fr Eu Req Walk)as(gas&rest&Field&More&Rr&Er&Debit).
exists gas,rest;refine(conj Field(conj More(conj(Yn _ _ _ _ _ _ Visit(Yn _ _ _ _ _ _ Step Rr))(conj Er _)))).
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qa8.Ybj,Yj;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
lia.
Qed.
End Loss.
End QbtD.
Module QbtE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmH Qbe QhN QbsH QbW4 QbdV QCV QbbE QOZ QbW5 Q1z QbbY QRi QbsM QbsB QNO QbXz QTS QSP QbXu Qyq Qbt8 QbtD QbtB Qar Qx7 QnY QyR QY QT Qot Qd2 Qb0 Qcx QZ Qap QbU Qa51 Qbp QaF Qf1 QbK QaD Qgv Qqv QpP QdE Qk3 QaN Qyw QQ QjI Qfb QeF Qab QJ Qac Qah Qby Qkx Qa55 QN Qf9 Qa53 Qam QRv Qau Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition YhBv f0:=before_mark Y3V(before_mark Yb0(Yi f0)).
Lemma YhBw f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yj9(fun _=>false)(effect_function Yh9x 5)(YhBv f0)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>YkD o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Yex ev rec a)
(Hand:YeF ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypa x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y8 x).
Lemma YhBx(e y:state 64 F)f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e ->Live e ->evaluate(YhBv f0,e)=(None,y) ->Live y.
Proof.
intros Kind M Ie Run.
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:Yln x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YVx o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Ypo;intros;unfold Yj;now rewrite(f_equal fst E:memory z=memory x). }
refine(YAp _ e Live T _(Yo1 _ _ Live T Yh9x _ M 5)M(fun _=>false)_ _(YhBw f0 Kind)e None y(reached_root _ _)Ie Run Logic.I).
2:{ intros q Sp;discriminate. }
intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yh9x in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Rd|Chg]|Cost]|Pop]|Mask].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Live f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;split.
*exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yi guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YQC(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split.
*exact(YgSU o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YvA _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgNt o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
Qed.
End Prefix.
Lemma YhBy {F} (stop cut:prog 64->bool)target(site:state 64 F)body h first x:caller_path cut first x body h ->prefix_target(fun p=>stop p||cut p) []body=Some first ->stop first=false ->caller_path stop target site first x ->caller_path stop target site body h.
Proof.
intros P;induction P;intros Test Off Tail;[exact Tail| | |].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(Dec k sh e b))eqn:C.
+injection Test as<-;congruence.
+eapply after_dec;[exact C|eassumption|eassumption|exact(IHP Test Off Tail)].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(Seq a b))eqn:C.
+injection Test as<-;congruence.
+destruct(_&&_)%bool in Test;[|discriminate Test].
eapply after_seq;[exact C|eassumption|exact(IHP Test Off Tail)].
- cbn[prefix_target]in Test;rewrite H in Test;destruct(stop(DecCall k sh f args q))eqn:C.
+injection Test as<-;congruence.
+eapply after_bind;[exact C|exact H0|exact H1|exact H2|exact H3|exact(IHP Test Off Tail)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhBz start0 kb0 h f0 ev rec u:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb0.Yaz s ev rec ->storage_layout start0 s bs pl rows n bo arr tx log buf address msg fence first lo kb0 ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->caller_path Y3V(after_access(before_mark Yb0(Yi f0)))u(before_mark Yb0(Yi f0))h ->Live ev rec(ev+n2w 112)%w u.
Proof.
intros Kind H Before After Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Seed Walk.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YhA7 _ _ _ _ _ Walk)as(y&Run&E).
refine(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y u Fr Gap Cls Before After(f_equal(@Yy _)(eq_sym E))(f_equal(@memaddrs _ _)(eq_sym E))(f_equal(@be _ _)(eq_sym E))_).
refine(YhBx s bs tx msg fence first ev rec a Fr Gap Cls(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h y f0 Kind Mh _ Run).
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
Theorem YhC0 start kb(entry site h:S)op ev rec a b c d target:let body:=Yi(YaA op)in
let region:=YZ4(op=?242) (after_access body)in(op=241 \/op=242) ->mapped entry ->YH ev ->YF entry ev ->FLOOKUP(locals entry)(strlit "value")=Some(Yi2 a b c d) ->
((op=?242)=false ->YhBm entry a b c d) ->caller_path Yb0 target site region entry ->Yl h=Yl s ->Yad s ev ->Y8 s ->mapped s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YhBa s bs pl rows n bo arr tx log buf address msg fence first lo h(YaA op)ev rec ->let pre:=before_mark Yb0 body in
caller_path Yao6(YZ4(op=?242) (after_access pre))entry pre h ->exists gas rest,eval site YHw=Some(ValWord gas) /\
caller_path Yb0 target site(YMn body)rest/\
reached region entry(YMn body)rest/\YF rest ev/\
spendable rest ev+w2n gas+100+Yao0(Yi2 a b c d)<=spendable entry ev.
Proof.
intros body region Kind M Fr Act Val Prior Path H Buf Arena Ms Layout Root Seed Gap St Before After Writers pre Access.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
refine(YhBu s bs pl rows n bo arr tx log buf address msg fence first lo entry site h op ev rec a b c d target
Kind M Fr Act Val Prior Path Mh Gap St Before After Writers(cut_path_reaches _ _ _ _ _ Access)_).
intros v Walk.
refine(YhBz start kb h(YaA op)ev rec v _ H Before After Buf Arena Ms Fr Gap St Layout Root Seed _).
- destruct Kind as[->| ->];[left|right];reflexivity.
- refine(YhBy _ _ _ _ _ _ _ _ Access _ eq_refl Walk).
unfold pre,body;destruct Kind as[->| ->];reflexivity.
Qed.
End Loss.
End QbtE.
Module QbtF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsG QbdV QbsE QbeQ Qbs7 Q1z Qbde QRi QbsB QbsF QbXz QTS Qyq Qbt8 QbtE QbtB QmO Qar Qx7 QnY QY QT QU Qb0 Qap Qa51 Qbp QaF Qf1 QbK QaD QhI Q6u Qk3 QaN QQ Qa5v Qab QJ Qac Qah Qa55 Qaa QN Qa8 Qf9 Qa53 QcV QRv Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Definition YhC1(p:prog 64):=match find_binding(strlit "value")p with|Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Lemma value_bound(h u:state 64 HostMemory.HostMemory)op target:let pre:=before_mark Yb0(Yi(YaA op))in(op=241 \/op=242) ->caller_path Yao6 target u pre h ->exists a b c d,FLOOKUP(locals u)(strlit "value")=Some(Yi2 a b c d).
Proof.
intros pre Kind Path.
set(tail:=YhC1 pre).
assert(Cut:prefix_target(fun p=>Yao6 p||Yu0(strlit "value")p) []pre=Some(DecCall(strlit "value")(Comb[One;One;One;One])(strlit "stack_pop")[]tail))by(unfold tail,pre;destruct Kind as[->| ->];reflexivity).
destruct(YUt _ _ _ _ _ _ _ Path Cut eq_refl)as(x&_&Rest).
inversion Rest as[Hit| | |key sh f args q st pc ls rt v mid Off Enter Call Sv St P];subst;[discriminate|].
destruct(YHi v Sv)as(a&b&c&d& ->).
exists a,b,c,d;rewrite(path_local _ _ _ _ _(strlit "value")P ltac:(unfold tail,pre;destruct Kind as[->| ->];vm_compute;reflexivity)).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YhC2(h u:state 64 HostMemory.HostMemory)ev mark target p:mapped h ->YH ev ->YF h ev ->caller_path mark target u p h ->prefix_gas mark Yh9u p=true ->YF u ev/\spendable u ev<=spendable h ev.
Proof.
intros M Fr Act Path Check.
exact(Yh9Q(Yh9q ev) (Yh9r ev) (Yh9s ev)_ _ _(fun f=>Yh9v(before_mark mark p)h ev f M Fr)_ _ _ _ _ Path Check(reached_root _ _)Act).
Qed.
Definition YhC3:=match find_binding(strlit "vz")(before_mark Yb0(Yi guestFn_op_call))with|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Lemma YhC4(h u:state 64 HostMemory.HostMemory)ev target a b c d:let pre:=before_mark Yb0(Yi guestFn_op_call)in
mapped h ->YH ev ->YF h ev ->FLOOKUP(locals u)(strlit "value")=Some(Yi2 a b c d) ->caller_path Yao6 target u pre h ->YF u ev/\spendable u ev<=spendable h ev/\YhBm u a b c d.
Proof.
intros pre M Fr Act Val Path.
assert(Cut:prefix_target(fun p=>Yao6 p||Yu0(strlit "vz")p) []pre=Some(YhBn(Seq Ygfc YhC3)))by reflexivity.
destruct(YUt _ _ _ _ _ _ _ Path Cut eq_refl)as(x&Early&Rest).
destruct(YhC2 _ _ _ _ _ _ M Fr Act Early eq_refl)as(Ex&Less).
pose proof(path_mapped _ _ _ _ M(cut_path_reaches _ _ _ _ _ Early))as Mx.
rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(vm_compute;reflexivity))in Val.
destruct(YhBo Yao6 _ _ _ _ _ _ _ _ eq_refl(proj1 Mx)Val Rest)as(y&Y&Ry&Same&_&test&tested&vz&Flag&Info).
destruct(Y04 _ _ _ _ _ _ Y eq_refl)as(z&Guard&Z).
pose proof(path_mapped _ _ _ _ Mx Ry)as My.
pose proof(@Yf7 HostMemory.HostMemory(fun _=>false)ltac:(intros f Bad;discriminate Bad)Ygfc eq_refl y z _(proj1 My)Guard)as G.
assert(Eq:Yy z=Yy x)by exact(eq_trans G Same).
assert(Ez:YF z ev)by(unfold YF;rewrite(f_equal snd Eq:globals z=globals x);exact Ex).
pose proof(reached_child _ _ _ _ _ _ Ry(seq_right_run _ _ _ _ Guard))as Rz.
destruct(YhC2 _ _ _ _ _ _(path_mapped _ _ _ _ Mx Rz)Fr Ez Z eq_refl)as(Eu&I).
split;[exact Eu|split].
- unfold spendable,Qa8.Ybj,Yj in I,Less|-*;rewrite(f_equal fst Eq:memory z=memory x)in I;lia.
- exists test,tested,vz;split;[|exact Info].
unfold Ya;rewrite(path_local _ _ _ _ _(strlit "vz")Y ltac:(vm_compute;reflexivity));exact Flag.
Qed.
Lemma YhC5 {F} target(x:state 64 F)body h:caller_path Yao6 target x body h ->prefix_target(fun p=>Yb0 p||Yao6 p) []body=Some target ->Yb0 target=false ->caller_path Yao6(before_mark Yb0 target)x(before_mark Yb0 body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yb0 orb]in Test.
rewrite H in Test;cbn[before_mark Yb0];eapply after_dec;[exact H|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb0(Seq a b))eqn:C;[injection Test as<-;congruence|].
destruct(_&&_)%bool in Test;[|discriminate].
eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb0(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhC6 start kb(site h:S)op ev rec target:let body:=Yi(YaA op)in(op=241 \/op=242) ->YH ev ->caller_path Yb0 target site body h ->Yl h=Yl s ->Yad s ev ->Y8 s ->mapped s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YhBa s bs pl rows n bo arr tx log buf address msg fence first lo h(YaA op)ev rec ->exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(Yi2 a b c d) /\
eval site YHw=Some(ValWord gas) /\
caller_path Yb0 target site(YMn body)rest/\
reached body h(YMn body)rest/\YF rest ev/\
spendable rest ev+w2n gas+100+Yao0(Yi2 a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Layout Root Seed Gap St Before After Writers.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
assert(E:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark Yb0 body).
set(region:=YZ4(op=?242)(after_access body)).
assert(Cut:prefix_target(fun p=>Yb0 p||Yao6 p) []body=Some region)by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YUt _ _ _ _ _ _ _ Path Cut eq_refl)as(entry&Early&Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(YhC5 _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark Yb0 region=YZ4(op=?242)(after_access pre))by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a&b&c&d&Val).
assert(Ready:YF entry ev/\spendable entry ev<=spendable h ev/\
((op=?242)=false ->YhBm entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(YhC4 h entry ev _ a b c d Mh Fr E Val Access)as(A&L&T);auto.
- destruct(YhC2 _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A&L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act&Less&Prior).
destruct(YhC0 s bs pl rows n bo arr tx log buf address msg fence first lo start kb entry site h op ev rec a b c d target
Kind(path_mapped _ _ _ _ Mh R)Fr Act Val Prior Rest H Buf Arena Ms Layout Root Seed Gap St Before After Writers Access)as(gas&rest&Field&More&Visit&Er&Debit).
exists a,b,c,d,gas,rest;split.
- rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val.
- refine(conj Field(conj More(conj(Yn _ _ _ _ _ _ R Visit)(conj Er _)))).
change(spendable entry ev<=spendable(Yl h)ev)in Less;rewrite H in Less;exact(N.le_trans _ _ _ Debit Less).
Qed.
End Loss.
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
Import QCV Qxo QbbE QbW5 Q1z QbbY QbcY QRi Q7T QbcQ Q55 QbsB QbXz QTS Qyq Qbt6 QbtF Qbt8 Qar Qx7 QnY QT QYF QEB Qfa Qb0 Qan Qap Qa51 Qbp QaF Qf1 QbK Qaj QaD QaU Qk3 QaN QQ Qa6 Qab Qai Qao QJ Qac Qa55 Qaa QN QG Qf9 Qaz QAs Qam QbRO Qau Qa5 Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhC7 input ctxt s0 k sys lower h op ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YgTc s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcB bs tx msg fence first s ev ->YhBa s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Safe Seed Target.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(Ygcc s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower
D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhBU input ctxt s0 k sys lower h f0
site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Gap)as Lookup.
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(YhBY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
intros site f args x p ls rt val z Fns Here Visit I0 Enter Body.
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb0(Yi f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\(forall q,w2n rec<=w2n q ->memory z' q=memory y q)).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YE4 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "is_account_alive"))as[Account|Other].
{ exact(Accounts Cls Cell site f args x p ls rt val z(or_intror Account)Here Visit I0 Enter Body ltac:(congruence)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YFh(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgTO op h x site args Op Mh Visit Here _).
destruct(wmark(YgV op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y6t x ev ls Fr(proj2(proj2 I0))).
exact(YgTN op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YJT bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y4q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgTK x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr
Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|intros q Q;apply High;pose proof(YcE x ev rec(proj1(proj2 Wa)));lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(Yql s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiW,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb0(Yi f0))h YiW en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y13 en z val(fun y=>Live ev rec a y/\(forall q,w2n rec<=w2n q ->memory y q=memory x q))Mx Body
_(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
intros i I;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru);split.
-- exact(Yga7 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
intros q Q;rewrite Hi;[exact(Ru q Q)|pose proof(YcE s ev rec Stack);lia].
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YiW en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp).
Qed.
Theorem YhC8 input ctxt s0 k sys lower h op ev rec kb site target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->let body:=Yi f0 in caller_path Yb0 target site body h ->exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(Yi2 a b c d) /\
eval site YHw=Some(ValWord gas) /\
caller_path Yb0 target site(YMn body)rest/\
reached body h(YMn body)rest/\YF rest ev/\
spendable rest ev+w2n gas+100+Yao0(Yi2 a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap body Path.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YhC7 input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
exact(YhC6 s bs pl rows n bo arr tx log buf address msg fence first lo start kb site h op ev rec target
Op Fr Path H Buffer Arena Ms Layout Init Seed Gap Stack Before After Writers).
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
Import QCV QbbE QbdT Qbda QbW5 Q1z QbbY QRi QIy Q37 QNO QPD QbXz QbY0 QTS QSP Qyq Qbt6 QbtG Qcf Qar Qx7 Qkg QY QT Qkh Qb0 Qan QZ Qap QbU Qbg Qbp QaF Qf1 QbK Qaj QaD QaU QpP QdE Qk3 QaN QQ QjI Qa6 Qfb Qab QbdS Qai Qao QJ Qbu Qac Qah Qaa QN QG Qaz Qau Qa5 Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhC9 input ctxt s0 k sys lower h op ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->let pre:=before_mark Yb0(Yi f0)in
forall mark target x,(mark=sender_site \/mark=Yq9) ->caller_path mark target x pre h ->Live ev rec(ev+n2w 112)%w x/\
(mark=Yq9 ->Yj x ev 32=Yj s ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap pre mark target x0 CutMark Path0.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YhC7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Price.
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(YhBY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(Step:forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->forall x p ls rt v z,reached(before_mark Yb0(Yi f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yaf v ->Live ev rec a z/\record_words x z rec/\(f<>strlit "extend_memory" ->Yj z ev 32=Yj x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgQ Yb0 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y3Y start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
enough(Live ev rec a z/\record_words x z rec/\Yj z ev 32=Yj x ev 32)as(J0&J1&J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ymj in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeH f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjE(p,set_locals ls(dec_clock x))(proj1 Mx)(Yr4 x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Foot:Live ev rec a z/\forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ destruct(classic(f=strlit "get_account"))as[Account|Other].
- exact(Accounts Cls Cell site f args x p ls rt val z(or_introl Account)Here Visit I0 Enter Body Sender).
- exact(Price site f args x p ls rt val z ltac:(tauto)Here Visit I0 Enter Body). }
destruct Foot as(Lz&W);split;[exact Lz|split].
- intros i I;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt ev);pose proof(YgZY ev rec Gap i I);destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
- unfold Yj;apply W;destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Writers:forall site f args,(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->
(f=strlit "get_account" ->sender_site site=true) ->YcF(before_mark Yb0(Yi f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz&W&_).
exact(conj Lz(Yqt s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
pose proof(cut_path_reaches _ _ _ _ _ Path0)as At.
destruct(YfJ _ _ _ _ _ Path0)as(y&Exec&Eq).
destruct(Ygf2 s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h y f0 None mark
Kind Mh CutMark Writers InitH Exec Logic.I)as(Iy&_).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
split.
- exact(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x0
Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YQ _ _ _ _ Exec Mh))))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy).
- intros ->.
assert(Init32:Yj h ev 32=Yj s ev 32)by(unfold Yj;now rewrite(f_equal memory H:memory h=memory s)).
unshelve epose proof(YgfT s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h y f0 None Kind Mh _(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz&Len).
+intros site f args Name Here x p ls rt v z Visit(I0&Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\
(Ydx Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ymj in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|];
(split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne&Ng&F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v z Visit I0 Enter Body Good)as(Ly&_&L).
exact(conj Ly(eq_trans(L Ne)Lx)).
+unfold Yj;rewrite<-(f_equal fst Eq:memory y=memory x0);exact Len.
Qed.
End Loss.
End QbtH.
Module QbtI.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import QT Qax QbU Qf1 Qbj Qbw QaN QbdS QJ Qa55 QN QbRO.
Open Scope N_scope.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a&&checked_sequence_spine b|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f&&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(YaG mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F)goal,code s=Yh ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya2 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(Yfi _ _ _ _ C Edge)as Cu;cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaU mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaU mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaU mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
Definition expansion_bad:=Eval vm_compute in grow_bad Yq9[]20.
Definition YhCA f:=negb(Ydx expansion_bad f).
Example expansion_closed:forallb(YaG Yq9 YhCA)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydf0 {F} op(h rest:state 64 F):let body:=Yi(YaA op)in(op=241 \/op=242) ->code h=Yh ->reached body h(YMn body)rest ->caller_path Yq9(YMn body)rest body h.
Proof.
intros body Kind C R.
refine(sequence_spine_path Yq9 YhCA expansion_closed body _ h rest _ C R _);unfold body;destruct Kind as[->| ->];vm_compute;reflexivity.
Qed.
End QbtI.
Module QbtJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbW5 Q1z QRi QbsB QbsR QbXz QTS Qyq QbtH QbtI QbtG Qar Qx7 QnY QT Qb0 Qan Qe7 Qap Qa51 Qbp QaF Qf1 QbK Qtw Qaj QaD Q6u QaZ Qk3 QaN QQ Qa6 Qab QbdS Qai QJ Qac Qa55 Qaa QN QG Qf9 Qaz Qau Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Lemma YhCB {F} target(x:state 64 F)body h:caller_path Yq9 target x body h ->prefix_target(fun p=>Yb0 p||Yq9 p) []body=Some target ->Yb0 target=false ->caller_path Yq9(before_mark Yb0 target)x(before_mark Yb0 body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yb0 orb]in Test.
rewrite H in Test;cbn[before_mark Yb0];eapply after_dec;[exact H|eassumption|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb0(Seq a b))eqn:C;[injection Test as<-;congruence|].
destruct(_&&_)%bool in Test;[|discriminate].
eapply after_seq;[exact H|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yb0(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Definition YhCC body:=match YMn body with Seq _ rest=>rest|_=>Skip end.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCD input ctxt s0 k sys lower h op ev rec kb site target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->Ydw s ev ->let body:=Yi f0 in caller_path Yb0 target site body h ->exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(Yi2 a b c d) /\
eval site YHw=Some(ValWord gas) /\
caller_path Yb0 target site(YhCC body)rest/\
reached body h(YhCC body)rest/\YF rest ev/\
spendable rest ev+w2n gas+100+Yao0(Yi2 a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(YhC8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path)as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
pose proof(Ydf0 op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>Yb0 p||Yq9 p) []body=Some(YMn body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YhCB _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
destruct(YhC9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
Yq9 _ rest(or_intror eq_refl)E)as((((Wa&St&_) &_) &Bf&Ga) &L).
assert(Aligned:Ydw rest ev)by exact(YrN s rest ev Len(L eq_refl)).
assert(Shape:YMn body=Seq(discard "extend_memory"[Y17])(YhCC body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YMn body)rest)in R.
change(caller_path Yb0 target site(YMn body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y04 _ _ _ _ _ _ Walk eq_refl)as(z&Call&Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(YhAH start rest z ev rec _ M0(Yn _ _ _ _ _ _ Hit Rc)Fr Gap(conj St Aligned)Bf Ga Call)as(_&Ez&Debit).
exists a,b,c,d,gas,z;refine(conj Val(conj Field(conj Next(conj(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))(conj Ez _))))).
lia.
Qed.
End Loss.
End QbtJ.
Module QbtK.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsH QbsI QbsE QbW5 Q1z QRi QbXz QTS Qyq QbtC QbtJ QbtI Qbt7 Qbt8 QbtE QbtG Qcf Qar Qx7 QT Qb0 Qan Qe7 Qap Qbp Qf1 QbK Qaj QaD Qk3 QaN QQ Qa6 Qab QbdS Qai QJ Qac Qah Qa55 Qaa QN QG Qaz Qa53 QNn QRv Qau Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCE input ctxt s0 k sys lower h op ev rec kb rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->Ydw s ev ->let body:=Yi f0 in reached body h(YMn body)rest ->YlW s ev rec rest.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body R.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YhC7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
pose proof(Ydf0 op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>Yb0 p||Yq9 p) []body=Some(YMn body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YhCB _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark Yb0 body)in*.
assert(A:prefix_target(fun p=>Yq9 p||Y3V p) []pre=Some(after_access pre))by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YUt _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v&Price&More).
assert(B:prefix_target(fun p=>Yq9 p||Yty p) [] (after_access pre)=Some(YhBq(YOa pre)))by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YUt _ _ _ _ _ _ _ More B eq_refl)as(x&Middle&EndPath).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(YhBz s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena Ms Fr Gap Stack Layout Init Seed Price)as LiveV.
assert(Check:value_prefix Yty YhBb(after_access pre)=true)by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(YhBc s bs pl rows n bo arr tx log buf address msg fence first lo h f0
ev rec _ v x _ Mh Fr Gap Stack Before After Writers(cut_path_reaches _ _ _ _ _ Price)Middle Check LiveV)as(_&_&Transfer).
pose proof(path_mapped _ _ _ _ Mh(cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(YfJ _ _ _ _ _ EndPath)as(y&Eval&Same).
apply(YHX s y rest ev rec(eq_sym Same)).
refine(YhA0 _ x y s ev rec None _ Mx Fr Gap(Transfer s _)Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- destruct(YfJ _ _ _ _ _ Price)as(z&Exec&Eq).
apply(YHX s z v ev rec(eq_sym Eq)).
refine(YhA0 _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
+unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
+refine(YHX s s h ev rec(f_equal(@Yy _)H)_).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len).
Qed.
End Loss.
End QbtK.
Module QbtL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsI QCV QbsQ QbbE QbW5 Q1z QRi QPD Qbt5 QbXz QTS Qyq QbdX QbtH QbtJ Qbt6 QbtK QbtG Qar Qx7 Qkg QT Qb0 Qan Qe7 QZ Qap QaF Qf1 QbK Qtw Qaj QaD Q6u QaZ Qk3 QaN QQ Qa6 Qab Qai QJ Qac Qa55 Qaa QN QG Qaz Qau Qa5 Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCF input ctxt s0 k sys lower h op ev rec kb site target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->Ydw s ev ->let body:=Yi f0 in caller_path Yb0 target site body h ->YlW s ev rec site.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(YhC8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path)as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Handler)as Hit.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
pose proof(YhCE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb rest
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len R)as View.
assert(Shape:YMn body=Seq(discard "extend_memory"[Y17])(YhCC body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YMn body)rest)in R.
change(caller_path Yb0 target site(YMn body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y04 _ _ _ _ _ _ Walk eq_refl)as(z&Call&Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(YhAF start rest z s ev rec _ M0(Yn _ _ _ _ _ _ Hit Rc)Fr Gap View Call)as(_&Vz&_).
assert(Sh:YhCC body=Y4T op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
refine(YhBT op h z site s ev rec target Op Mh Fr Gap _ At Vz Next).
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
intros node x args p ls rt val fin Visit Mark Here Enter Run(((St&Obs) &_) &L).
destruct(YhC9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
sender_site _ x(or_introl eq_refl)Visit)as(Lx&_).
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(ptr:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec ptr).
{ refine(conj K(conj Unt(conj Lev _)));unfold ptr;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YhBY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec ptr lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell node _ args x p ls rt val fin(or_introl eq_refl)Here(cut_path_reaches _ _ _ _ _ Visit)Lx Enter Run(fun _=>Mark))as((((_&Sf&_) &_) &Bf&Ga) &Keep).
refine(conj(conj(conj Sf _)(conj Bf Ga))(YrN x fin ev L _)).
- intros q I;rewrite<- (Obs q I);apply Keep.
destruct I as([(off&Low& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Loss.
End QbtL.
Module QbtM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdq QbbG Qbds QbHV QbsB QbsA QY QT Qom QU QqV Qb0 Qap QaG Qak QaF QCF QJc QEe QbNL QQ QaC QeY Qa0 Qkx QN Qay Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YhCG(x z:S):mapped x ->Yaz x ev rec ->evaluate(clear_empty,x)=(None,z) ->Yj z ev 32=Yj x ev 32.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbE _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
apply Keep;intros i In E;apply Yds in E;cbn[List.In]in In;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YhCH(s t:S):YF s ev ->evaluate(cr_s2,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Ev E.
change(evaluate(YuF 72 "reservoir",s)=(None,t))in E.
destruct(Yaoa _ _ _ _ E)as(e&_&_&Act&_&_&_&Other).
unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
apply Other;intro H;apply Yds in H;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YhCI(s t:S)p:
(p=Yy5 \/p=YBI) ->mapped s ->Yaz s ev rec ->evaluate(p,s)=(None,t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Ygg4(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Ygg4 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgYz ev rec Fr Gap YfzH s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya3 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(YggI ev rec Fr Gap d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgZ1 ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
pose proof(Yfgq _ _ _ _ _ _ _ Ck M Fr Gap Q Push Logic.I)as K1.
pose proof(YhCG d m2 M1(proj1(proj1 Q1))Rc)as K2.
change(Yj m2 ev 32=Yj m1 ev 32)in K2.
assert(K3:Yj m3 ev 32=Yj m2 ev 32).
{ destruct(YtR _ _ _ _ St1)as(w&Vw).
change(evaluate(panLang.Store(Yfs(strlit "ev")64)
(Op asm.Add[Ya9(strlit "ev")64;YHw]),m2)=(None,m3))in St1.
change(eval m2(Op asm.Add[Ya9(strlit "ev")64;YHw])=Some w)in Vw.
destruct(YA8 _ _ _ _ Vw)as(reg&g&A&B& ->).
pose proof(YdC m2 _ ev 64(proj1(proj1(proj1(proj1 Q2)))))as Addr.
apply(proj2(proj2(YbK _ _ _ _ _ _ Addr Vw St1))).
intro H;apply Yds in H;change(dimword 64)with 18446744073709551616 in*;lia. }
change(Yj u ev 32=Yj s ev 32).
rewrite<-K1,<-K2,<-K3.
pose proof(proj1(proj1(proj1(proj1 Q3))))as E3.
destruct End as[->| ->].
- exact(YhCH m3 u E3 Rest2).
- destruct(Ya3 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite<-(YhCH m3 m4 E3 St2).
rewrite S2 in St2.
pose proof(YgZ1 ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
exact(Yh9V m4 u ev(YQ _ _ _ _ St2(YQ _ _ _ _ St1 M2))Fr(proj1(proj1(proj1(proj1 Q4))))IfR).
Qed.
Lemma YhCJ(s t:S)p ex:
(p=Yy5 \/p=YBI) ->mapped s ->Yaz s ev rec ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->Yj t ev 32=Yj s ev 32.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfzH q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold Ygg4;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YAt _(Ynd 16)_ Safe m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- exact(Yfgq _ _ _ _ _ _ _(proj1 cr_checks)M Fr Gap Q Push eq_refl).
Qed.
End PaidReject.
End QbtM.
Module QbtN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qmf Qei Qbrd Qbdq QbbG Qbds QbsB QY QT Qom QU QqV Qb0 Qap QaG Qak QaF QGd QaZ QCF QJc QEe QbNL QQ QaE QaC QeY Qa0 QbCP Qce QJ Qkx Qxd QN Qat Qa8 Qf9 Qay Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma YhCK(s t:S):mapped s ->Ya5 s ev rec ->evaluate(YfzH,s)=(None,t) ->locals t=locals s/\ spendable t ev=spendable s ev.
Proof.
intros M(Ev&Cur&Empty&Stack)Push.
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
change(evaluate(discard "stack_push" args,s)=(None,t))in Push.
destruct(YaL YI(discard "stack_push" args)s)as(k&W).
destruct(YCf s _ _ _ k Push W)as(vs&p&ls&sh&value&z&j&Args&Lookup&Body&_& -> &_).
assert(Clock:clock s<>0).
{ intro Zero;unfold discard in Push;rewrite evaluate_eqn in Push;cbn[evaluate_body]in Push;rewrite Args,Lookup,Zero in Push;discriminate. }
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;auto).
destruct(YDe s args p ls sh(proj1 M)Enter)as(-> &Width).
split;[reflexivity|].
exact(YfLm(set_locals ls(dec_clock s))z ev _ M Fr Ev Stack Width Body Logic.I).
Qed.
Lemma YhCL(x z:S):mapped x ->Yaz x ev rec ->evaluate(clear_empty,x)=(None,z) ->locals z=locals x/\spendable z ev=spendable x ev.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:Qay.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbE _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y65 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
split;[reflexivity|].
change(spendable u ev=spendable x ev).
unfold spendable,Ybj,Yj.
rewrite !Keep;[reflexivity| |];intros i In E;apply Yds in E;change(dimword 64)with 18446744073709551616 in*;cbn[List.In]in In;lia.
Qed.
Lemma YhCM(s t:S)gas:YF s ev ->eval s YHw=Some(ValWord gas) ->evaluate(cr_s1,s)=(None,t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros Ev Gas E.
change(evaluate(panLang.Store(Yfs(strlit "ev")64)
(Op asm.Add[Ya9(strlit "ev")64;YHw]),s)=(None,t))in E.
destruct(YtR _ _ _ _ E)as(v&V).
destruct(YA8 _ _ _ _ V)as(reg&g&A&B& ->).
rewrite Gas in B;injection B as<-.
pose proof(YdC s _ ev 64 Ev)as Addr.
pose proof(Yme _ _ _ _ Addr A)as Reg.
destruct(proj2(YbK _ _ _ _ _ _ Addr V E))as(Total&Keep).
unfold spendable,Ybj,Yj in*.
rewrite(Keep(ev+n2w 192)%w)by(intro H;apply Yds in H;change(dimword 64)with 18446744073709551616 in*;lia).
rewrite Total,Reg;pose proof(Yaxp reg gas);lia.
Qed.
Lemma YhCN(s t:S):YF s ev ->evaluate(cr_s2,s)=(None,t) ->spendable t ev=spendable s ev.
Proof.
intros Ev E.
change(evaluate(YuF 72 "reservoir",s)=(None,t))in E.
destruct(Yaoa _ _ _ _ E)as(e&_&_&Act&_&_&_&Other).
unfold YF in Ev;rewrite Ev in Act;injection Act as<-.
unfold spendable,Ybj,Yj.
rewrite Other,Other by(intro H;apply Yds in H;change(dimword 64)with 18446744073709551616 in*;lia).
reflexivity.
Qed.
Lemma YhCO(s t:S)p gas:eval s YHw=Some(ValWord gas) ->
(p=Yy5 \/p=YBI) ->mapped s ->Yaz s ev rec ->evaluate(p,s)=(None,t) ->spendable t ev<=spendable s ev+w2n gas.
Proof.
intros Gas Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Ygg4(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Ygg4 in Run.
destruct(Ya3 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgYz ev rec Fr Gap YfzH s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YQ _ _ _ _ Push M)as M1.
destruct(YdV _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya3 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(YggI ev rec Fr Gap d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YQ _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgZ1 ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
destruct(YhCK s m1 M(proj1 Q)Push)as(L1&C1).
destruct(YhCL d m2 M1(proj1(proj1 Q1))Rc)as(L2&C2).
assert(G2:eval m2 YHw=Some(ValWord gas)).
{ unfold YHw in*;cbn[eval]in Gas|-*;rewrite L2;unfold d;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L1;exact Gas. }
pose proof(YhCM m2 m3 gas(proj1(proj1(proj1(proj1 Q2))))G2 St1)as C3.
change(spendable m2 ev=spendable m1 ev)in C2.
change(spendable u ev<=spendable s ev+w2n gas).
pose proof(proj1(proj1(proj1(proj1 Q3))))as E3.
destruct End as[->| ->].
- rewrite(YhCN m3 u E3 Rest2);lia.
- destruct(Ya3 _ _ _ _ Rest2)as(m4&St2&IfR).
pose proof(YhCN m3 m4 E3 St2)as C4.
rewrite S2 in St2.
pose proof(YgZ1 ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
pose proof(Yh8V m4 u ev(YQ _ _ _ _ St2(YQ _ _ _ _ St1 M2))Fr(proj1(proj1(proj1(proj1 Q4))))IfR)as C5;lia.
Qed.
Lemma YhCP(s t:S)p ex:
(p=Yy5 \/p=YBI) ->mapped s ->Yaz s ev rec ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->spendable t ev=spendable s ev.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq YfzH q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold Ygg4;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YAt _(Ynd 16)_ Safe m t ex(proj1(YQ _ _ _ _ Push M))Rest).
- destruct(proj1 Q)as(Ev&Cur&Empty&Stack).
set(args:=[panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]]:list(exp 64)).
destruct(YcMK s t args ev ex M Fr Ev(YesU _ _ Stack)Push)as(_&_&Data).
unfold spendable,Ybj,Yj;rewrite(f_equal fst Data:memory t=memory s);reflexivity.
Qed.
End PaidReject.
End QbtN.
Module QbtO.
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
Import QbsI QbrE QbrD Qbds QbHV QbsB QbsA QbtM QbtN Qe0 Qj2 Qe7 Qap QEr QJc QEe QQ QB2 QeF Qac QN Qf9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhCQ(a site post fin y:S)ev rec p gas value:
(p=Yy5 \/p=YBI) ->mapped site ->YH ev ->w2n rec+104<=w2n ev ->YlW a ev rec site ->eval site YHw=Some(ValWord gas) ->spendable site ev+w2n gas<=spendable a ev ->evaluate(p,site)=(None,post) ->evaluate(QEr.after_started,post)=(Some(panSem.Return value),fin) ->Yl y=Yl fin ->Yly a y ev rec.
Proof.
intros Kind M Fr Gap(((St&Obs) &_) &Len)Gas Budget Run Tail Fy.
pose proof(YQ _ _ _ _ Run M)as Mp.
destruct(proj1(YggJ ev rec Fr Gap site post p Kind M St Run))as(Live&Watch).
assert(B:YdA a post ev rec).
{ split;[exact Live|intros addr In;rewrite(Watch addr In);exact(Obs addr In)]. }
destruct(Yh9Y post fin a ev rec _ Mp Fr Gap B Tail Logic.I)as(((E&R&_) &_) &W).
change(Yly a(Yl y)ev rec);rewrite Fy.
split;[exact W|split].
- refine(YrN post fin ev _(Yfgq _ _ _ _ _ _ _ started_tail_checked Mp Fr Gap(proj1 B)Tail Logic.I)).
exact(YrN site post ev Len(YhCI ev rec Fr Gap site post p Kind M St Run)).
- left;refine(conj E(conj R _)).
assert(Static:Yeh(effect_function Yzi 1)QEr.after_started=true)by reflexivity.
pose proof(proj2(YfLq _ _ _ ev rec _ _ Static Mp Fr(proj1(proj1 B))Tail Logic.I))as Same.
change(spendable fin ev<=spendable a ev);rewrite Same.
exact(N.le_trans _ _ _(YhCO ev rec Fr Gap site post p gas Gas Kind M St Run)Budget).
Qed.
Theorem YhCR(a site y:S)ev rec p ex:
(p=Yy5 \/p=YBI) ->mapped site ->YH ev ->w2n rec+104<=w2n ev ->YlW a ev rec site ->spendable site ev<=spendable a ev ->evaluate(p,site)=(Some(Exception(strlit "EvmErr")ex),y) ->Yq5 a y ev rec.
Proof.
intros Kind M Fr Gap(((St&Obs) &_) &Len)Budget Run.
destruct(proj1(YggK ev rec Fr Gap site y p ex Kind M St Run))as(((E&R&Emp&_) &_) &Watch).
refine(conj E(conj R(conj Emp(conj _(conj _ _))))).
- intros addr In;rewrite(Watch addr In);exact(Obs addr In).
- exact(YrN site y ev Len(YhCJ ev rec Fr Gap site y p ex Kind M St Run)).
- rewrite(YhCP ev rec Fr site y p ex Kind M St Run);exact Budget.
Qed.
End QbtO.
Module QbtP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbsI QbrE QbrD QbsB QbtO Qx7 QT Qap QEr QCF QJc QEe QRl QaN QQ Qfb Qbk QJ QN Qf9 QcJ.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YUB(a y:S)ev rec(r:option(result 64)):Prop:=match r with|Some(panSem.Return _) =>Yly a y ev rec|Some(Exception _ _) =>Yq5 a y ev rec|_=>False end.
Theorem YhCS(a h u last:S)f target r ev rec gas:
(f=guestFn_op_call \/f=guestFn_op_callcode) ->prefix_target Yb0[] (Yi f)=Some target ->mapped u ->YH ev ->w2n rec+104<=w2n ev ->YlW a ev rec u ->eval u YHw=Some(ValWord gas) ->spendable u ev+w2n gas<=spendable a ev ->reached(Yi f)h target u ->evaluate(target,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YUB a last ev rec r \/exists pay,(pay=cc_pay \/pay=Yu1) /\ reached(Yi f)h pay u/\
((exists v m,r=Some(panSem.Return v) /\evaluate(pay,u)=(None,m) /\evaluate(after_started,m)=(r,last)) \/
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(pay,u)=(r,last))).
Proof.
intros Kind Cut Mu Fr Gap View Gas Budget Site Run Flow.
assert(Parts:exists reject pay,(reject=Yy5 \/reject=YBI) /\
(pay=cc_pay \/pay=Yu1) /\target=Seq(If YzC reject pay)after_started/\
falls_through(If YzC reject pay)=true).
{ destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
exists YBI,Yu1;rewrite call_tail_shape in Sh;auto.
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
exists Yy5,cc_pay;rewrite cc_tail_shape in Sh;auto. }
destruct Parts as(reject&pay&Reject&Pay& -> &FT).
set(test:=If YzC reject pay)in*.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- destruct Flow as[(v& ->)|(ex& ->)].
2:{ exfalso;refine(YjE(after_started,_)_(eq_refl:evm_free YeH after_started=true)_ _ Tail ex eq_refl).
exact(proj1(YQ _ _ _ _ Test Mu)). }
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+left;exact(YhCQ a u m last last ev rec reject gas v Reject Mu Fr Gap View Gas Budget Test Tail eq_refl).
+right;exists pay;split;[exact Pay|split;[exact Reach|left;exists v,m;auto]].
- pose proof(Yiq test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u YzC)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+left;exact(YhCR a u last ev rec reject ex Reject Mu Fr Gap View ltac:(lia)Test).
+right;exists pay;split;[exact Pay|split;[exact Reach|right;exists ex;auto]].
Qed.
End QbtP.
Module QbtQ.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbe Qxo QbdY QPD QbdX Qcf Q8h Qx7 QY QT Qap QaG Qak QaF Qf1 QaN Qao QJ Qa4 Qaa QN Qa8 Qf9 Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Lemma YhCT {F} target(u next:state 64 F)q ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev ->YF next ev ->caller_path Yb0 target u(Dec(strlit "reservoir")One(Ya9(strlit "ev")72)(Seq YgfM q))next ->exists x,reached(Dec(strlit "reservoir")One(Ya9(strlit "ev")72)(Seq YgfM q))next q x/\
caller_path Yb0 target u q x/\spendable x ev=spendable next ev.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YgfM,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];destruct(YbK _ _ _ _ _ _(YdC st _ ev 72 Ev)
(eq_refl:eval st(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))E)as(_&_&Keep);unfold spendable,Ybj,Yj;rewrite !Keep by(intro Bad;apply Yds in Bad;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity
end.
Qed.
Definition YhCU {F} op(h:state 64 F)ev:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeC op)h ->sender_site site=true ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->spendable z ev=spendable x ev.
Lemma YhCV {F} op(h next u:state 64 F)ev(rec:word 64)target:
(op=241 \/op=242) ->code h=Yh ->YH ev ->w2n rec+104<=w2n ev ->YhCU op h ev ->reached(Yi(YaA op))h(Y4T op)next ->YF next ev ->caller_path Yb0 target u(Y4T op)next ->spendable u ev=spendable next ev.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(YgfN op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(YhCT _ _ _ _ _ _ Fr Gap Ev Path)as(x&Site&Tail&Len).
pose proof(Yn _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(YgfL _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YgfO _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run)as Same.
destruct(YfJ _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(Ylt _ _ _ _ At)C)).
pose proof(Ydq _(YbV 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
rewrite<-Len,<-Same;unfold spendable,Ybj,Yj;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QbtQ.
Module QbtR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbbE QbW5 Q1z QRi QbsB QPD QbXz QTS Qyq QbdX QbtH QbtJ Qbt6 QbtQ Qar Qx7 QnY Qkg QY QT Qb0 Qan Qe7 QZ Qap Qa51 QaF Qf1 QbK Qaj QaD Qk3 QaN QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qa8 Qf9 Qaz Qau Qa5 Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCW input ctxt s0 k sys lower h op ev rec kb site target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->Ydw s ev ->let body:=Yi f0 in caller_path Yb0 target site body h ->exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(Yi2 a b c d) /\
eval site YHw=Some(ValWord gas) /\
spendable site ev+w2n gas+100+Yao0(Yi2 a b c d)<=spendable s ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Path.
destruct(YhCD s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb site target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ev:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Shape:YhCC(Yi(YaA op))=Y4T op)by(destruct Op as[->| ->];reflexivity).
unfold f0 in Walk,R;rewrite Shape in Walk,R.
enough(YhCU op h ev)as W by(rewrite(YhCV op h rest site ev rec target Op(proj1 Mh)Fr Gap W R Er Walk);exact Budget).
intros node x args p ls rt val z Visit Mark Here Enter Call.
destruct(YhC9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap
sender_site _ x(or_introl eq_refl)Visit)as(Lx&_).
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(ptr:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec ptr).
{ refine(conj K(conj Unt(conj Lev _)));unfold ptr;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YhBY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec ptr lower kb
D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell node _ args x p ls rt val z(or_introl eq_refl)Here(cut_path_reaches _ _ _ _ _ Visit)Lx Enter Call(fun _=>Mark))as(_&Keep).
unfold spendable,Qa8.Ybj,Yj.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End Loss.
End QbtR.
Module QbtS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import ListNotations.
Import QY Qbe Q7E QbsB Qcf QDf QjF QT QU Q2Q Qbp QJc QEe QRl QaN Qfb QJ Qac Qah Qkx Qa4 QN Ql3 QR9 QbIx.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst Yi.
Lemma YhCX {F} gas pay root(start u m:state 64 F):eval u YHw=Some(ValWord gas) ->(pay=cc_pay \/pay=Yu1) ->code u=Yh ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yi guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yi guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag/\YEx u en/\Ya en(strlit "gas")gas.
Proof.
intros Gas Pay C R Run.
assert(Sh:Yg0Q pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yg0P _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yg0P _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
rewrite E3 in R2,Run2;destruct(Yg0P _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& -> &Slots3).
rewrite E4 in R3,Run3;destruct(Yg0P _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& -> &Slots4).
rewrite E5 in R4,Run4.
destruct(Ydio _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply Yaoc in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy e4=Yy u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
1:{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YTF \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yg0N _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A0:List.nth_error args 0=Some YHw)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yh9a _ _ _ _ _ _ A0 Eval L)as(g&Amount&LocalGas).
unfold YHw in Gas,Amount;cbn[eval]in Gas,Amount.
rewrite Slots4,Slots3,Slots2,Slots1 in Amount by discriminate.
rewrite Gas in Amount;injection Amount as<-;exact LocalGas. }
rewrite !YfZO by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
Lemma YhCY {F} gas pay root(start u m:state 64 F)err:eval u YHw=Some(ValWord gas) ->(pay=cc_pay \/pay=Yu1) ->code u=Yh ->reached root start pay u ->evaluate(pay,u)=(Some(Exception evm_tag err),m) ->exists en mid,reached root start(Yi guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yi guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl m=Yl mid/\
Ya en(strlit "gas")gas.
Proof.
intros Gas Kind C R Run.
assert(Cut:prefix_target gen_mark[]pay=Some(dc_q(dc_q(dc_q(dc_q pay)))) /\
evm_error_free(evm_safe_callee 16)(before_mark gen_mark pay)=true/\
arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark pay)=true)by(destruct Kind as[->| ->];[exact cc_pay_cut|exact call_pay_cut]).
destruct Cut as(CutG&Safe&RO).
assert(Sh:Yg0Q pay)by(destruct Kind as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(_&_&_&_&E5).
destruct(YDJ _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v&last&Path&Site&Bind)].
{ exfalso;exact(YAt _(Ynd 16)(before_mark gen_mark pay)Safe u m err C Early). }
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Ydq _(YbV 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(YfZb _ _ _ v last _ _ Bind)as(b&ls&rt&zz&Entry&Body&SF).
assert(Cv:code v=Yh)by(rewrite(Ylt _ _ _ _ Site),<-(Ylt _ _ _ _ R);exact C).
pose proof Entry as(vs&Eval&Look&_);rewrite Cv in Look.
assert(A0:List.nth_error(call_args(dc_q(dc_q(dc_q(dc_q pay)))))0=Some YHw)by(destruct Kind as[->| ->];reflexivity).
destruct(Yh9a _ _ _ _ _ _ A0 Eval Look)as(g&Amount&LocalGas).
assert(Keys:prefix_target gen_mark[strlit "mcg"]pay=Some(dc_q(dc_q(dc_q(dc_q pay)))))by(destruct Kind as[->| ->];reflexivity).
pose proof(YfmN _ _ _ _ _ _ Path Keys(strlit "mcg") (or_introl eq_refl))as Slot.
unfold YHw in Gas,Amount;cbn[eval]in Gas,Amount.
rewrite Slot,Gas in Amount;injection Amount as<-.
apply Yaoc in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy v=Yy u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact(conj SF LocalGas)]].
Qed.
End QbtS.
Module QbtT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QbsI QbrE QbsB QbsA QbsX QbtS QbtP Qx7 QY QT QU Qe7 Qap QEr QpP QaN QQ Qbk Qab QJ Qac Qah QN Qa8 Qf9 Qks Q7E.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YhCZ(a u en:S)ev rec(gas:word 64):Yy en=Yy u ->YlW a ev rec u ->spendable u ev+w2n gas<=spendable a ev ->YlW a ev rec en/\spendable en ev+w2n gas<=spendable a ev.
Proof.
intros D(B&L)Budget.
pose proof(f_equal fst D:memory en=memory u)as Mem.
split;[split;[exact(rjbL_data a u en ev rec D B)|apply(YrN u en ev L);now rewrite Mem]|].
unfold spendable,Ybj,Yj;rewrite Mem;exact Budget.
Qed.
Theorem YhCa(a h u last:S)f target r ev rec(gas:word 64):
(f=guestFn_op_call \/f=guestFn_op_callcode) ->prefix_target Yb0[] (Yi f)=Some target ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YlW a ev rec u ->eval u YHw=Some(ValWord gas) ->spendable u ev+w2n gas<=spendable a ev ->reached(Yi f)h target u ->evaluate(target,u)=(r,last) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YUB a last ev rec r \/exists en mid,reached(Yi f)h Ybo en/\Yy en=Yy u/\
YEx u en/\Ya en(strlit "gas")gas/\YlW a ev rec en/\
spendable en ev+w2n gas<=spendable a ev/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl last=Yl mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros Kind Cut M Fr Gap View Gas Budget Site Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(YhCS a h u last f target r ev rec gas Kind Cut Mu Fr Gap View Gas Budget Site Run Flow)as[Done|(pay&Pay&R& [(v&post& -> &Exec&Tail)|(ex& -> &Exec)])].
- now left.
- destruct(YhCX gas pay _ h u post Gas Pay(proj1 Mu)R Exec)as(en&flag&mid&Reach&Data&Body&Frame&Started&Addr&Amount).
destruct(YhCZ a u en ev rec gas Data View Budget)as(V&B).
destruct(classic(flag=ValWord(n2w 1)))as[->|Reject].
+right;pose proof(QEr.started_skip _ _ _(Started:Ya post(strlit "started")(n2w 1))Tail)as ->.
exists en,mid;exact(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj B(conj Body(conj Frame(ex_intro _ v eq_refl))))))))).
+left;destruct V as(((Stack&Obs) &_) &Len).
exact(Yh9Z a en mid post last last ev rec flag gas v(path_mapped _ _ _ _ M Reach)Fr Gap Stack Amount Obs Len B Body Reject Frame(YQ _ _ _ _ Exec Mu)Tail eq_refl).
- left;destruct(YhCY gas pay _ h u last ex Gas Pay(proj1 Mu)R Exec)as(en&mid&Reach&Data&Body&Frame&Amount).
destruct(YhCZ a u en ev rec gas Data View Budget)as((((Stack&Obs) &_&Ga) &Len) &B).
change(Yq5 a(Yl last)ev rec);rewrite Frame.
exact(YhAS a en mid ev rec ex gas(path_mapped _ _ _ _ M Reach)Ga Fr Gap Stack Amount Obs Len B Body).
Qed.
End QbtT.
Module QbtU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsI QbtL QbrE QbrD QbW5 Q1z QRi QbsB QbXz QTS Qyq QbtP QbtR QbtT Qar Qx7 QnY QjF QY QT QU Qb0 Qan Qe7 Qap Qa51 Qbp Qf1 QbK Qaj QaD QJc QEe QRl Qk3 QaN QQ Qa6 Qab Qai QJ Qac Qah Qaa QN QG Qa8 Qf9 Qaz Qks QR9 Qau Q7E Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCb input ctxt s0 k sys lower h op ev rec kb t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->Ydw s ev ->let body:=Yi f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YUB s t ev rec r \/
(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\
evaluate(before_mark Yb0 body,h)=(r,t)) \/exists u target a b c d gas en mid,caller_path Yb0 target u body h/\
FLOOKUP(locals u)(strlit "value")=Some(Yi2 a b c d) /\
eval u YHw=Some(ValWord gas) /\
reached body h Ybo en/\Yy en=Yy u/\
YEx u en/\Ya en(strlit "gas")gas/\YlW s ev rec en/\
spendable en ev+w2n gas+100+Yao0(Yi2 a b c d)<=spendable s ev/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target Yb0[]body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists YRX;exact(proj1 call_cut)|exists YRY;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark Yb0 body,h)=(r,t)) \/exists u last,caller_path Yb0 target u body h/\reached body h target u/\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YgK _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- destruct(YDJ _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[Early|(u&last&Path&Site&Bind)];[right;now left|].
destruct(YjU _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YhCW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb u target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)as(a&b&c&d&gas&Val&Field&Budget).
pose proof(YhCF s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb u target
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Path)as View.
destruct(YhCa s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia)Site Bind Flow)as[Done|(en&mid&Reach&Data&Addr&Amount&V&_&Gen&Frame&Ret)].
- left;destruct Flow as[(v& ->)|(ex& ->)].
+change(Yly s(Yl t)ev rec);rewrite Exit;exact Done.
+change(Yq5 s(Yl t)ev rec);rewrite Exit;exact Done.
- right;right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
unfold spendable,Ybj,Yj;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End Loss.
End QbtU.
Module QbtV.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt7 Qbt8 Qx7 QT QbU Qbp QjI Qfb Qa53.
Open Scope N_scope.
Definition YhCc f:=YhBb f||YHQ f.
Lemma YhCd f0:
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->value_prefix(evm_free YeH)YhCc(after_access(before_mark Yb0(Yi f0)))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Lemma YhCe f:YhCc f=true ->f<>strlit "charge_gas" ->f<>strlit "charge_state_gas" ->YeH f=true.
Proof.
intros N Diff State;unfold YhCc in N;apply Bool.orb_true_iff in N as[N|N].
- apply List.existsb_exists in N as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG;destruct InG as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try contradiction;vm_compute;reflexivity.
- unfold YHQ in N;apply Ymj in N.
assert(C:List.forallb YeH YcNX=true)by(vm_compute;reflexivity).
exact(proj1(List.forallb_forall _ _)C f N).
Qed.
End QbtV.
Module QbtW.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbsJ Qbt7 Qfb Qaf Qao QJ Qac QN.
Open Scope N_scope.
Section FaultPath.
Context {F:Type} (P:state 64 F->Prop).
Hypothesis Data:forall x y,Yl y=Yl x ->P x ->P y.
Context(root:prog 64)(start:state 64 F)(allow:mlstring->bool).
Hypothesis Normal:forall f,allow f=true ->YhA2 P root start f.
Hypothesis Fault:forall f,allow f=true ->forall site s args p ls rt t v,YN site f args ->reached root start site s ->P s ->entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(Some(Exception evm_tag v),t) ->P t.
Local Opaque evaluate Yh.
Lemma YhCf p:value_straight allow p=true ->forall s t err,reached root start p s ->evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;cbn[value_straight];try discriminate 1.
- intros _ s t err R E;rewrite evaluate_eqn in E;discriminate E.
- destruct v;try discriminate 1.
intros _ s t err R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e);[|discriminate E];destruct(is_valid_value _ _ _ _)in E;discriminate E.
- intros H s t err R E Ps;apply Bool.andb_true_iff in H as[A B];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|]u]eqn:Run.
+injection E as -> ->;exact(IHp1 A _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))E(YhBZ P Data root start allow Normal p1 A s u(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))Run Ps)).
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
- intros Q st t err Reach E Ps;apply Bool.andb_true_iff in Q as[A B].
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
Hypothesis Code:code start=Yh.
Lemma YhCg(mark:prog 64->bool) (Stop:forall p,mark p=true ->evm_free YeH p=true)p:value_prefix mark allow p=true ->forall s t err,reached root start p s ->evaluate(p,s)=(Some(Exception evm_tag err),t) ->P s ->P t.
Proof.
induction p;intros Q st t err Reach E Ps;cbn[value_prefix]in Q;match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;try solve[match type of Reach with reached _ _ ?q _=>exfalso;exact(YjE(q,st) (YP _ _ Code _ _ Reach) (Stop q Mark)_ _ E err eq_refl)end];try discriminate Q.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
refine(Data z _ _ _);[reflexivity|];exact(IHp Q _ _ _(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))Tail(Data st(set_var _ _ st)eq_refl Ps)).
- apply Bool.andb_true_iff in Q as[A B].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:Left.
+injection E as -> ->;exact(YhCf _ A _ _ _(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps).
+exact(IHp2 B _ _ _(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ Left))E(YhBZ P Data root start allow Normal p1 A st z(reached_child _ _ _ _ _ _ Reach(seq_left_run _ _ _))Left Ps)).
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
End QbtW.
Module QbtX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbe QbsI QCV QbXv QbbE QB3 QbW5 Q1z QbbY QRi QNO QbsF QbXz QTS QSP QbXu QbrR QbtV QbtW Qbt7 Qbt8 Qum Qar Qx7 QJb QY QT Qb0 Qe7 QZ Qap QbU Qbp Qh2 QaD QaU QUH Qqv QbNL QdE Qyw QQ QjI Qfb Qab QWG Q4s Qaf QJ Qah QN Qa8 Qf9 Qa9b Qam Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhCh h f0 ev rec err x u p:mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YhBa s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->reached(before_mark Yb0(Yi f0))h p x ->evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix(evm_free YeH)YhCc p=true ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w u/\spendable u ev<=spendable x ev/\
(forall o,YlW o ev rec x ->YlW o ev rec u).
Proof.
intros M Fr Gap Stack Before After Writers Visit Walk Check Seed.
assert(Refund:forall x0 z,refund_path x0 z ->Data x0 ->Data z).
{ intros x0 z Path(R&C);split.
- intros L Input;exact(YHc x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YHb x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x0 z,Ypa x0 z ev ->(Links ev x0/\Tables x0/\Ylw s x0 ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x0 z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x0 z ev msg Saved(YQj x0 z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x0 z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x0 z(refund_memory x0 z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x0 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(I:=fun y=>Live ev rec a y/\spendable y ev<=spendable x ev/\
(forall o,YlW o ev rec x ->YlW o ev rec y)).
assert(Transfer:forall y z,Yy z=Yy y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z).
{ intros y z E Dom Byte(Ly&Y&V);split.
- exact(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y z Fr Gap Cls Before After E Dom Byte Ly).
- split;[|intros o View;exact(YHX o y z ev rec E(V o View))].
unfold spendable,Ybj,Yj;rewrite(f_equal fst E:memory z=memory y);exact Y. }
refine(YhCg I _ _ _ YhCc _ _(proj1 M) (evm_free YeH) (fun _ A=>A)p Check x u err Visit Walk(conj Seed(conj(N.le_refl _) (fun _ A=>A)))).
- intros y z E;exact(Transfer y z(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)).
- intros f Name site y args b ls rt z val Here At(Iy&Y&V)Enter Body.
unfold YhCc in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
2:{ assert(Ar:Qbe.arithmetic_reader 5 f=true).
{ unfold YHQ in Rd;apply Ymj in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At(conj Iy(conj Y V))Enter Body Logic.I). }
unfold YhBb in Name;apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
+pose proof Iy as(((_&Sx&_) &Px) &Bf&Ga).
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
split.
*split.
-- exact(YgSU s bs tx msg fence first ev rec a Fr Gap Cls(fun w=>Links ev w/\Tables w/\Ylw s w ev msg)Move _ h site _ args M(or_introl eq_refl)Here y b ls rt _ z At(proj1 Iy)Enter Body Good).
-- exact(proj2(YvA _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*split.
2:{ intros o View;destruct(V o View)as((Bank&_) &Len).
split.
- split;[exact(Ykf _ h o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YvA _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
- exact(proj2(Yfgv _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)). }
pose proof(Yh9t ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdK3 _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
+destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
2:{ destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At Iy Enter Body)as(Lz&Keep).
split;[exact Lz|].
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change(w2n ev+280<=2965299200)in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[unfold spendable,Ybj,Yj;rewrite !High by lia;exact Y|].
intros o View;destruct(V o View)as(((_&Obs) &_) &Len).
split;[|exact(YrN y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact(proj1(proj2(proj1(proj1 Lz))))|]|exact(proj2 Lz)].
intros q W;rewrite Keep;[exact(Obs q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
assert(Good:Yaf(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Iy))))))as Ev.
split.
*exact(setup_state_charge s bs tx msg fence first ev rec a Fr Gap Hand(fun w=>Links ev w/\Tables w/\Ylw s w ev msg)Move _ h site args M Here y b ls rt _ z At Iy Enter Body Good).
*split.
-- exact(N.le_trans _ _ _(Yh85 y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y).
-- intros o View;destruct(V o View)as(Rj&Len);split.
++exact(YfzE _ h o ev rec site args M Fr Gap Here y b ls rt _ z At Rj Enter Body Good).
++refine(YrN y z ev Len _).
destruct Enter as(vs&_&Look&_).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 My)QUH.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K' &Fw).
unfold Yj;apply(YGH(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YP _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbND(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
*pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter QUH.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbO9(set_locals ls(dec_clock y))z _ Cy Body)D B Iy).
*exfalso;exact(YjE(b,set_locals ls(dec_clock y))Cy(Yr4 y f args b ls rt Cy Enter(YhCe f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Loss.
End QbtX.
Module QbtY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsZ QbsH QbsI QbrE Q1z QRi QbsM QbXz QTS Qyq QbtX QbtV Qbt8 QbtE Qar Qx7 QjF QyR QT Qb0 Qe7 Qap Qbp QaF Qf1 QbK QaD Qqv Qk3 QaN QQ Qfb QeF QJ Qac Qah QN Qf9 Qa53 QR9 Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhCi start kb h op ev rec t err:let f0:=YaA op in let body:=Yi f0 in let pre:=before_mark Yb0 body in(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YhBa s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec ->Ydw s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Yq5 s t ev rec.
Proof.
intros f0 body pre Op H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Start:YlW s ev rec h).
{ apply(YHX s s h ev rec(f_equal(@Yy _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,YlW s ev rec z ->spendable z ev<=spendable h ev ->Yq5 s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y3V[]pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YDJ _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yj9 YpH(effect_function Yh9x 5)(YhBv f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YhA0 _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(YhAU h t _ ev _(YhBw f0 Kind)Mh Fr E Early eq_refl).
- destruct(YjU _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
pose proof(YhBz s bs pl rows n bo arr tx log buf address msg fence first lo start kb h f0 ev rec v
Kind H Before After Buffer Arena M Fr Gap Stack Layout Root Seed Init)as V.
destruct(YhCh s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev rec err v last _
Mh Fr Gap Stack Before After Writers Site Body(YhCd f0 Kind)V)as(_&J&Keep).
destruct(YhA7 _ _ _ _ _ Init)as(y&Eval&Same).
change(Yq5 s(Yl t)ev rec);rewrite Exit;apply(Final last).
+apply Keep;apply(YHX s y v ev rec(f_equal(@Yy _)(eq_sym Same))).
assert(Check:Yj9 YpH(effect_function Yh9x 5)(YhBv f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(YhA0 _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I).
+transitivity(spendable v ev);[exact J|].
change(spendable(Yl v)ev<=spendable h ev);rewrite<-Same.
exact(YhAU h y _ ev _(YhBw f0 Kind)Mh Fr E Eval Logic.I).
Qed.
End Loss.
End QbtY.
Module QbtZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsI QbW5 Q1z QRi QbsB QbXz QTS Qyq QbtU QbtP QbtY QbtG Qar Qx7 QnY QT QU Qb0 Qan Qe7 Qap Qa51 Qf1 QbK Qaj QaD Qk3 QaN QQ Qa6 Qab Qai QJ Qac Qah Qaa QN QG Qf9 Qaz Qks Qau Q7E Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCj input ctxt s0 k sys lower h op ev rec kb t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->Ydw s ev ->let body:=Yi f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YUB s t ev rec r \/exists u target a b c d gas en mid,caller_path Yb0 target u body h/\
FLOOKUP(locals u)(strlit "value")=Some(Yi2 a b c d) /\
eval u YHw=Some(ValWord gas) /\
reached body h Ybo en/\Yy en=Yy u/\
YEx u en/\Ya en(strlit "gas")gas/\YlW s ev rec en/\
spendable en ev+w2n gas+100+Yao0(Yi2 a b c d)<=spendable s ev/\
evaluate(Ybo,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
Yl t=Yl mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
destruct(YhCb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb t r
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len Run Flow)as[Done|[(ex& -> &Early)|Launch]].
- now left.
- left.
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(YhC7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb D Sys Handler U P Time Floor Order Op H Before After
Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as Writers.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
exact(YhCi s bs pl rows n bo arr tx log buf address msg fence first lo start kb h op ev rec t ex
Op H Before After Buffer Arena Ms Fr Gap Stack Layout Init Seed Writers Len Early).
- now right.
Qed.
End Loss.
End QbtZ.
Module Qbta.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q7E Qbdb QbW5 Q1z QRi QbfI QbfQ QbXz QTS Qyq Qty Qcf Qar Qx7 QT Qb0 Qan Qap QaF Qf1 QbK Qaj QaD Qk3 QaN QQ Qa6 Qab Qai QJ Qac Qah Qaa QN QG Qaz Qks Qau Qee QbfW.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCk input ctxt s0 k sys lower h op ev rec kb target u en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->let body:=Yi f0 in
caller_path Yb0 target u body h ->reached body h Ybo en ->Yy en=Yy u ->YEx u en ->YAb en.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap body Path Site Data Addr.
destruct(YfJ _ _ _ _ _ Path)as(pre&Exec&Same).
refine(Y3j _ _ _ _ _ _ Exec Site Same(eq_trans Data(eq_sym Same))Addr _).
pose proof(YNW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb
D Sys Handler U P Time Floor KeyGap After Order Layout)as Safe.
destruct(Ygk9 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h pre op None ev rec kb D Sys Handler U P Time Floor Order Op H Exec Logic.I
Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target)as(((((Pres&_) & ((Carry&_) &_) & (Ix&OrderPre&Marks) &Cells) &_) &_) &_).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y4d pre bs pl rows n bo arr tx log buf address msg fence first lo L(Carry L Rows) (proj1 Ix)OrderPre Marks)as(TablesPre&Journal).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
refine(YYv h pre u ev f0 target bs pl rows n bo arr tx log builder msg fence first _(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))Fr _ Path TablesPre Journal _).
- unfold f0;destruct Op as[->| ->];[now left|now right].
- change(YF(Yl h)ev);rewrite H;exact(proj1(proj1 Stack)).
- exact(YZQ s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed
Target Cells Pres).
Qed.
End Loss.
End Qbta.
Module Qbtb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsI QbW5 Q1z QRi QbsB QbXz QTS Qyq QbtU QbtP QbtY QbtG Qar Qx7 QnY QT QU Qb0 Qan Qe7 Qap Qa51 Qf1 QbK Qaj QaD Qk3 QaN QQ Qa6 Qab Qai QJ Qac Qah Qaa QN QG Qf9 Qaz Qks Qau Q7E QbtZ Qbta Qbsh Qbsw Qbt1 Qbsi QbrD QfZ QbS Qee.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCl input ctxt s0 k sys lower h op ev rec kb t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in let f0:=YaA op in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->
(op=241 \/op=242) ->Yl h=Yl s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcB bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->Ydw s ev ->let body:=Yi f0 in
evaluate(body,h)=(r,t) ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YUB s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack
Layout Init Seed Target KeyGap Len body Run Flow.
destruct(YhCj s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb t r
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Len Run Flow)as[Done|(u&target&a&b&c&d&gas&en&mid&Path&_&_&Hit&Data&Addr&Arg&
(((StackEn&Obs) &_&Ga) &Align) &Credit&Body&Frame&v& ->)];[exact Done|].
pose proof(YhCk s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en
D Sys Handler U P Time Floor Order Op H Before After Buffer Arena Fr Gap Stack Layout Init Seed Target KeyGap Path Hit Data Addr)as Rows.
pose proof(Yn _ _ _ _ _ _ Handler Hit)as At.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YhAj s en mid ev rec gas(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At)))Fr Gap Ga StackEn Obs Align Arg ltac:(lia)Body)as(u0&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor0&Fits&Below&Gas&Bank&_&Transfer&Globals&Old&Seen&Al&Paid).
pose proof(YhBE en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(Yn _ _ _ _ _ _ At Site)as Entry.
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(Ywm _ _ _ _ Entry))as Bound.
pose proof(YhAm input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(Yly s(Yl t)ev rec);rewrite Frame,Same.
exact(YhBO input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank(or_intror(conj Rows0(ex_intro _ lower(conj U(conj P EndTime)))))Seen Al Paid).
Qed.
End Loss.
End Qbtb.
Module Qbtc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcb QCV Qbch Qbcg QbdB QbcZ QHs QbbR Qbdj Qbca QbcJ Q7E QHV Q1z QbbY QRi QbcD QbfI Qee QIy Qbbu QbbQ QbXz QTS Qyq Q8h Qar QY Q6h QT Qag QU Qkh Qav Qd2 Qb0 Qan QaJ QZ Qap Qak QaF QbK Qaj QaD QgB Qgv QbEM Qcd QYH Qbn Qk3 QQ Qa6 Qfb QSw Qab Qai Qao QJ Qac Qaa Qkc QN QG QhO Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbt6 QbfJ.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCm input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yex ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear
site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgjS h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YZQ s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgQ Yjk _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yi guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en
Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
destruct Mode as[Mode|(Al&_&owns&R&Own)].
2:{ destruct(Ygb3 input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr Al(ex_intro _ owns(conj(Yhg x en bs tx msg fence first owns eq_refl R)Own))Le Run)as(_&New&High).
exact High. }
assert(KeyArg:Yd6 en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
exact(YhBV input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qbtc.
Module Qbtd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qxo QbbE QbcP QbW5 Q1z QbbY Q0H QbcY QRi Q7T QbcQ Q55 QIy Q37 QNO QbXz QbY0 QTS QSP Qyq Qar Qx7 QY QT Qkh QYF QEB Qb0 Qan Qap QbU Qbp QaF Qf1 QbK Qaj QaD Qbn QpP QdE Qk3 QQ Qa6 Qfb Qab Qai Qao QJ Qac Qah Qaa QN QG QAs Qam QbRO Qau Qa5 Qbu QZ QaU QHs QYH QbcD Qgv Qd2 QCV.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Import QbbR Q0m Qbe Qqv QjI QyR QeF QbEX.
Definition YhCn f:=(YwA f&&negb(Ydx Yh4 f)) ||YfZt f||bool_decide(f=strlit "extend_memory").
Definition YhCo:=before_mark account_mark(creation_body false).
Lemma YhCp:Yj9(fun _=>false)(effect_function YhCn 5)YhCo=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhCq(start h pre:S)r ev rec watch:code start=Yh ->reached QG.entry_call start(creation_body false)h ->mapped h ->Yl h=Yl s ->evaluate(YhCo,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yad s ev ->Y8 s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yex ev rec watch ->YeF ev rec watch ->cellP s ev rec watch(memory s watch) ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YHc x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YHb x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypa x z ev ->(Links ev x/\Tables x/\Ylw s x ev msg) ->(Links ev z/\Tables z/\Ylw s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(Yql s x z ev msg Saved(YQj x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yxs _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YyR x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yy _)H)
(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yxs _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YBX s h H));split;auto|].
exact(YOb s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YgZZ s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\Ylw s x ev msg)Move h pre _ _(fun _=>false)_ r
YhCp _ Mh _ _ InitH Run Flow).
- intros f B;unfold YhCn in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+left;apply andb_true_iff in Core;exact(proj1 Core).
+right;left;unfold YfZt in Rd;rewrite !orb_true_iff in Rd;destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B[W|Bad]Here x p ls rt v z Visit(I0&Rx)Enter Body Good;[|discriminate Bad].
assert(Name:f=strlit "extend_memory").
{ unfold YhCn in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
- unfold YfZt in R;rewrite !orb_true_iff in R;destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
- now apply bool_decide_spec in R. }
subst f.
{ destruct(YgQ account_mark _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(Yqt s x z rec Rx);exact(Y3Y start x z site' ev rec args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(YXc start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v
M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y3P _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v
M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(Yql s x z ev msg Saved(conj Low High))).
- exact(proj2(YFA start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
- intros q Bad;discriminate Bad.
Qed.
End Loss.
End Qbtd.
Module Qbte.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcb QCV Qbch Qbcg QbdB QbcZ QHs QbbR Qbdj Qbca QbcJ Q7E QHV Q1z QbbY QRi QbcD QbfI Qee QIy Qbbu QbbQ QbXz QTS Qyq Q8h Qar QY Q6h QT Qag QU Qkh Qav Qd2 Qb0 Qan QaJ QZ Qap Qak QaF QbK Qaj QaD QgB Qgv QbEM Qcd QYH Qbn Qk3 QQ Qa6 Qfb QSw Qab Qai Qao QJ Qac Qaa Qkc QN QG QhO Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbt6 QbfJ QaN Qah Qa5 Qbtc Qbtd QbcF Q0m Q7E QbcD QbbR QRv Qbp QTl QCV QbbE.
Definition YhCr:=DecCall(strlit "a")One(strlit "get_account")[YTF](YUR false).
Lemma YhCs {F} target(x:state 64 F)body h:caller_path account_mark target x body h ->prefix_target(fun p=>Yjk p||account_mark p) []body=Some target ->Yjk target=false ->caller_path account_mark(before_mark Yjk target)x(before_mark Yjk body)h.
Proof.
intros Path;induction Path;intros Test Off.
- apply at_mark;destruct target;try discriminate H;cbn[before_mark];rewrite Off;exact H.
- cbn[prefix_target Yjk account_mark orb]in Test.
cbn[before_mark Yjk];eapply after_dec;[reflexivity|eassumption|eassumption|auto].
- cbn[prefix_target Yjk account_mark orb]in Test.
destruct(_&&_)%bool in Test;[|discriminate].
cbn[before_mark Yjk];eapply after_seq;[reflexivity|eassumption|auto].
- cbn[prefix_target]in Test;rewrite H in Test;cbn[before_mark].
destruct(Yjk(DecCall k sh f args q))eqn:C;[injection Test as<-;congruence|].
eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|exact(IHPath Test Off)].
Qed.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhCt input ctxt s0 k sys h ev rec lower kb:let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->forall x p ls rt val z,caller_path account_mark YhCr x(creation_body false)h ->QJ.entry_call x(strlit "get_account")[YTF]p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec(ev+n2w 112)%w z/\(forall q,w2n rec<=w2n q ->memory z q=memory x q).
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack
Buffer Arena Init x p ls rt val z Path Enter Run.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yz0 _ _ _ _ _ Path)as(y&Eval&Same).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YhCq s bs pl rows n bo arr tx log buf address msg fence first lo start h y None ev rec a(proj1 M0)(Yn _ _ _ _ _ _ Sys Handler)Mh E Eval Logic.I Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed)as(L&_).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x
Fr Gap Cls Before After(f_equal(@Yy _) (eq_sym Same))(f_equal(@memaddrs 64 _)(eq_sym Same))(f_equal(@be 64 _)(eq_sym Same))L)as Lx.
pose proof(YhCs _ _ _ _ Path eq_refl eq_refl)as Cut.
split.
- refine(proj1(YgjT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls(before_mark Yjk YhCr) [YTF]x p ls rt val z(conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run)).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
- refine(YhCm s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Cls(before_mark Yjk YhCr) [YTF]x p ls rt val z(conj eq_refl eq_refl)(cut_path_reaches _ _ _ _ _ Cut)Lx _ Enter Run).
exact(proj2(proj2(proj2(proj1(proj1 Lx))))).
Qed.
End Loss.
End Qbte.
Module Qbtf.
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
Import QT QN QU QkK QqD QQ QIY QFV Qa0 QaZ QlQ Qqj Qec.
Import asm.
Import panLang.
Open Scope N_scope.
Import QLE QnG Qfi QyX QoA Qo8 Qsg QbH.
Import QsR QbR Qqd Qoe QcB Qat QaE QbM QaY Qaw QeY Qak QaG.
Local Opaque evaluate Yh.
Import QdU.
Definition YhCu(second:bool):exp 64:=Op Add(panLang.Const(n2w 12000)::(if second then[Panop Mul[panLang.Const(n2w 6);Var Local(strlit "w")];Panop Mul[panLang.Const(n2w 2);Var Local(strlit "w")]]else[Panop Mul[panLang.Const(n2w 2);Var Local(strlit "w")]])).
Lemma YhCv {F}(s:state 64 F)second w v:Ya s(strlit "w")w ->w2n w<=576460752303423487 ->eval s(YhCu second)=Some v ->exists fee,v=ValWord fee/\12000<=w2n fee.
Proof.
intros W Limit E;destruct second;cbn[YhCu eval extra.OPT_MMAP]in E;rewrite W in E.
- change(Some(ValWord(n2w 12000+(n2w 6*w+(n2w 2*w+n2w 0)))%w)=Some v)in E.
injection E as<-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+((6*w2n w)mod 18446744073709551616+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
- change(Some(ValWord(n2w 12000+(n2w 2*w+n2w 0))%w)=Some v)in E.
injection E as<-;eexists;split;[reflexivity|].
rewrite(proj1 WORD_ADD_0);unfold word_add,word_mul;rewrite !w2n_n2w.
change(12000<=(12000+(2*w2n w)mod 18446744073709551616)mod 18446744073709551616).
rewrite !N.mod_small by lia;lia.
Qed.
End Qbtf.
Module Qbtg.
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
Import Qmf QbI QfI Q8Q Qbtf QbsC Qa52 Qa2S QVb Qa54 QY QT QU Qgd Qap QaF QdU Q6u QYH QaN QQ Qab QaE QJ Qah Qaa QN Qat Qa8 Qf9.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YhCw(p:prog 64):bool:=match p with|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "extend_memory")
|DecCall k _ _ _ _=>bool_decide(k=strlit "salt")
|_=>false end.
Definition YhCx(early:bool):prog 64->bool:=if early then YhCw else Yjk.
Definition creation_charge second(tail:prog 64):=DecCall(strlit "cost")One(strlit "add_sat")[YhCu second;RField 0(YH8 "x")]
(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YH8 "cost"])tail).
Lemma YhCy {F} early target(s site:state 64 F)ev second w tail:mapped s ->YH ev ->YF s ev ->Ya s(strlit "w")w ->w2n w<=576460752303423487 ->caller_path(YhCx early)target site(creation_charge second tail)s ->exists next,caller_path(YhCx early)target site tail next/\
reached(creation_charge second tail)s tail next/\YF next ev/\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act A Limit Path.
pose proof(proj1 M)as C.
unfold creation_charge in Path.
destruct(Yh9m(YhCx early)target site s(strlit "cost")One(strlit "add_sat")
[YhCu second;RField 0(YH8 "x")] (Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YH8 "cost"])tail)ltac:(destruct early;reflexivity)Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
assert(Check:arithmetic_function 1(strlit "add_sat")=true)by(vm_compute;reflexivity).
rewrite C in D.
pose proof(Ytn 1 _ Check _ _ _ _ D(set_locals ls(dec_clock s))_ _ C Call)as Frame.
unfold Yy in Frame;injection Frame as Mem Gl.
cbn[OPT_MMAP]in Args;destruct(eval s(YhCu second))as[v|]eqn:Base;[|discriminate Args].
destruct(YhCv s second w v A Limit Base)as(access& -> &Lower).
destruct(eval s(RField 0(YH8 "x")))as[memory_cost|];[|discriminate Args];injection Args as<-.
assert(Found:FLOOKUP Yh(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yi guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in D;rewrite Found in D;destruct(_&&_)%bool;[injection D as<- <- <-|discriminate D].
match type of Call with evaluate(_,?entry)=_=>destruct(YaL3 entry mid access val ltac:(unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "a",ValWord access)) |+ (strlit "b",memory_cost)) (strlit "a")=Some(ValWord access));rewrite !FLOOKUP_UPDATE;reflexivity)Call)as(fee& -> &Bound)end.
set(entry:=set_var(strlit "cost") (ValWord fee) (set_locals(locals s)mid))in*.
destruct(Y04 _ _ _ _ _ _ More ltac:(destruct early;reflexivity))as(next&Charge&Rest).
destruct(YaL YI(panLang.Call(Some(None,None))(strlit "charge_gas")[YH8 "cost"])entry)as(j&W).
destruct(YCf entry next _ _ j Charge W)as(args&sub&ls&sh&rv&paid&grade&V&Look&Pay&_& -> &_).
assert(Need:Ya entry(strlit "cost")fee)by(unfold Ya,entry;cbn[set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[YH8 eval extra.OPT_MMAP]in V;rewrite Need in V;injection V as<-.
pose proof(evaluate_code_invariant _ _ _ _ Call)as Cm;change(code mid=code s)in Cm.
change(code entry)with(code mid)in Look;rewrite Cm,C,YaTE in Look;injection Look as<- <- <-.
exists(set_locals(locals entry)paid);split;[exact Rest|].
split;[exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Charge))|].
assert(Mid:mapped mid)by exact(YQ _ _ _ _ Call M).
assert(E:YF mid ev)by(unfold YF;change(globals mid=globals s)in Gl;now rewrite Gl).
lazymatch type of Pay with evaluate(_,?st)=_=>set(debit:=st)in*end.
split.
- destruct(Yao1 _ _ _ Pay)as(e&before&Ptr&_&Read).
change(YF mid e)in Ptr;unfold YF in Ptr,E;rewrite E in Ptr;injection Ptr as<-.
destruct(YaoG debit paid ev before fee rv E eq_refl Read Pay)as(_&_&_&Gp).
change(YF paid ev);unfold YF;rewrite Gp;exact E.
- change(spendable paid ev+12000<=spendable s ev).
apply N.le_trans with(spendable paid ev+w2n fee);[lia|].
rewrite(YfLn debit paid ev fee rv Mid Fr E eq_refl Pay).
change(spendable mid ev<=spendable s ev);unfold spendable,Qa8.Ybj,Yj.
change(memory mid=memory s)in Mem;now rewrite Mem.
Qed.
Definition YhCz second(tail:prog 64):=DecCall(strlit "w")One(strlit "words_of")[YH8 "n"](creation_charge second tail).
Lemma YhD0 {F} early target(s site:state 64 F)ev second tail:mapped s ->YH ev ->YF s ev ->caller_path(YhCx early)target site(YhCz second tail)s ->exists next,caller_path(YhCx early)target site tail next/\
reached(YhCz second tail)s tail next/\YF next ev/\spendable next ev+12000<=spendable s ev.
Proof.
intros M Fr Act Path.
unfold YhCz in Path.
destruct(Yh9m(YhCx early)target site s(strlit "w")One(strlit "words_of")
[YH8 "n"](creation_charge second tail)ltac:(destruct early;reflexivity)Path)as(pc&ls&rt&val&mid& (vs&Args&D&_) &Call&More&Visit).
rewrite(proj1 M)in D.
pose proof(YbSr(strlit "words_of")eq_refl _ _ _ _ D(set_locals ls(dec_clock s))mid _(proj1 M)Call)as Read.
assert(Fn:FLOOKUP Yh(strlit "words_of")=Some([(strlit "n",One)],(Yi guestFn_words_of,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ Fn D)as(n& -> &Arg& ->).
destruct(YaL5(set_locals ls(dec_clock s))mid n val(proj1 M)Arg Call)as(w& -> &_&Limit).
set(a:=set_var(strlit "w")(ValWord w)(set_locals(locals s)mid))in*.
assert(W:Ya a(strlit "w")w)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(Yy a=Yy s)in Read.
assert(E:YF a ev)by(unfold YF;rewrite(f_equal snd Read:globals a=globals s);exact Act).
destruct(YhCy early target a site ev second w tail(path_mapped _ _ _ _ M Visit)Fr E W Limit More)as(next&Rest&Hit&On&Debit).
exists next;refine(conj Rest(conj(Yn _ _ _ _ _ _ Visit Hit)(conj On _))).
unfold spendable,Qa8.Ybj,Yj in Debit;rewrite(f_equal fst Read:memory a=memory s)in Debit;exact Debit.
Qed.
End Qbtg.
Module Qbth.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q0m QU Qb0w Qjn QYH QaN QQ Qbk Qab QJ QN Qae QRv Qad QbcD QbbS QbcE Qkd QTl QbbR Qac Qbp.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import Qbtg QhN Qbs7 QbHX QbsF QY QT Qot Qou QAS QZ Qap QaF Qh2 QQ Qab Qih Qac QN Qa8 Qf9 QeU Qaa Qbe QNn Qah Qa5v QbsG.
Definition YhD1 f:=bool_decide(f=strlit "stack_pop") ||arithmetic_reader 5 f.
Lemma YhD2 root(start:S)ev:mapped start ->YH ev ->forall f,YhD1 f=true ->Yh9O(Yh9q ev)root start f.
Proof.
intros M Fr f B;apply orb_true_iff in B as[Eq|Ar].
- apply bool_decide_spec in Eq;subst f;exact(Yh9v root start ev(strlit "stack_pop")M Fr eq_refl).
- intros x args body ls rt z v(vs&Args&Look&_)At Body.
pose proof(proj1(path_mapped _ _ _ _ M At))as C;change(code x=Yh)in C;rewrite C in Look.
pose proof(YbV 5 f Ar _ _ _ _ Look(set_locals ls(dec_clock x))z _ C Body)as Read.
change(Yy z=Yy x)in Read.
change(Yh9q ev x z);unfold Yh9q,YF,spendable,Qa8.Ybj,Yj.
rewrite(f_equal fst Read:memory z=memory x),(f_equal snd Read:globals z=globals x);intros;split;[assumption|reflexivity].
Qed.
Definition YhD3(p:prog 64):bool:=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "words_of")|_=>false end.
Definition YhD4 second:=match first_mark YhD3(creation_body second)with Some p=>p|_=>panLang.Skip end.
Definition Y8h second:=match YhD4 second with|DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Import QbsE Qaw4.
Definition before_price second:=before_mark(fun p=>YhCw p||YhD3 p)(creation_body second).
Lemma YhD5 second:first_mark(fun p=>YhCw p||YhD3 p)(creation_body second)=Some(YhD4 second) /\
YhD3(Y8h second)=false/\YhD3(YhD4 second)=true/\
YhD4 second=YhCz second(Y8h second).
Proof. destruct second;vm_compute;repeat split;reflexivity. Qed.
Theorem creation_charge_site(h u:S)second ev:mapped h ->YH ev ->caller_path Yjk(YCd second)u(creation_body second)h ->YF h ev ->exists next,caller_path Yjk(YCd second)u(Y8h second)next/\
caller_path YhCw(Y8h second)next(creation_body second)h/\
reached(creation_body second)h(Y8h second)next/\YF next ev/\
spendable next ev+12000<=spendable h ev.
Proof.
intros M Fr P Pre;destruct(YhD5 second)as(First&Different&Marked&Shape).
assert(Cut:prefix_target(fun p=>Yjk p||YhCw p) [] (creation_body second)=Some(Y8h second))by(destruct second;reflexivity).
destruct(YUt _ _ _ _ _ _ _ P Cut ltac:(destruct second;reflexivity))as(site&ToTail&Tail).
destruct(YelZ YhCw YhD3 _ _ _ _ ToTail)as[L|(nd&x&_&To&Rest)].
{ pose proof(Yeh2 _ _ _ _ _ L)as F;rewrite First in F;injection F as Eq;rewrite Eq in Marked;congruence. }
pose proof(Yeh2 _ _ _ _ _ To)as F;rewrite First in F;injection F as<-.
pose proof(cut_path_reaches _ _ _ _ _ To)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx.
assert(Check:prefix_gas(fun p=>YhCw p||YhD3 p)YhD1(creation_body second)=true)by(destruct second;vm_compute;reflexivity).
pose proof(Yh9Q(Yh9q ev)(Yh9r ev)(Yh9s ev)_ _ _(YhD2(before_price second)h ev M Fr)_ _ _ _ _ To Check(reached_root _ h))as Seen.
change(Yh9q ev h x)in Seen;destruct(Seen Pre)as(Act&C).
rewrite Shape in Rest,R.
destruct(YhD0 true _ x site ev second _ Mx Fr Act Rest)as(next&More&Visit&E&Debit).
assert(Here:caller_path(YhCx true)(Y8h second)next(Y8h second)next)by(apply at_mark;destruct second;reflexivity).
pose proof(YY6 _ _ _ _ _ _ More Here)as Eq;subst site.
exists next;refine(conj Tail(conj ToTail(conj(Yn _ _ _ _ _ _ R Visit)(conj E _)))).
exact(N.le_trans _ _ _ Debit C).
Qed.
End Qbth.
Module Qbti.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCV QbdC QbbV Qhe QbbE QHV Q1z QbbY Qee Qbbu Qyq Qbt6 Qar QY QT QU Qkd Qd5 Qgq Qqy Qb0 Qan QZ Qap QaD QgB Qa6 Qhy Qai QJ Qac Qaa Qm3 QN QG Qa8 Qf9 Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhD6 input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in
reached QG.entry_call start main sys ->reached main sys YbF en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YIF en x ev ->reached YbF en(Yi guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yi guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
Yd1 pre post ev rec/\Yj post ev 32=Yj pre ev 32/\
spendable post ev=spendable pre ev.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(Ykg s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa5.Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YIF pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YIF;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en),
(f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgeX s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ destruct Mode as[Mode|Mode].
- assert(KeyArg:Yd6 g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YoS g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
exact(YhBV input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- assert(Key:Ycb g bs tx msg fence first target).
{ refine(Yca en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yi0 en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yqj;[exact Fr|cbn in I;lia|lia]. }
destruct(Ygb3 input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_&Lz&High).
exact High. }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory post q=memory pre q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Frame))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q(See&_);apply Watch.
+destruct See as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia.
+intros i I;apply YSY;[exact(Y72 ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->Yj post ev i=Yj pre ev i).
{ intros i I;apply Watch;[rewrite Yq by lia;lia|].
intros j J Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
split;[apply W;auto|unfold spendable,Ybj;rewrite !W by auto;reflexivity].
Qed.
End Loss.
End Qbti.
Module Qbtj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import asm.
Import QbbZ QMK QNP QY QU QaL QaG Qak QaF QCF QQ QiO Qbk QJ Qac QN Qa8 Qf9 Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition YhD7:=Op asm.Sub[Var Local(strlit "gl");panLang.Shift ast.Lsr(Var Local(strlit "gl"))(panLang.Const(n2w 6))]:exp 64.
Definition YhD8:=panLang.Store(Yfs(strlit "ev")64)
(Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")]).
Definition YhD9:=Dec(strlit "gl")One(Ya9(strlit "ev")64)
(Dec(strlit "create_gas")One YhD7(Seq YhD8 YGc)).
Theorem YhDA(s t:S)ev r:mapped s ->YF s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YhD9,s)=(r,t) ->exists u last gas,reached YhD9 s YGc u/\gas_step s u ev/\YZz s u/\
Ya u(strlit "create_gas")gas/\spendable u ev+w2n gas=spendable s ev/\
evaluate(YGc,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Act F E.
unfold YhD9 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Ya9(strlit "ev")64))as[v|]eqn:A in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
destruct(YRn _ _ _ A)as([gl] & ->).
pose proof(Yme _ _ _ _(YdC s _ ev 64 Act)A)as Reg.
set(x:=set_var(strlit "gl")(ValWord gl)s).
set(gas:=(gl-word_lsr gl 6)%w).
assert(G:Ya x(strlit "gl")gl)by(unfold x,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(B:eval x YhD7=Some(ValWord gas)).
{ unfold YhD7;cbn[eval extra.OPT_MMAP];rewrite !G;reflexivity. }
destruct(bool_decide _)in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
lazymatch type of E with context[evaluate(Dec _ _ _ _,?st)]=>change st with x in E end.
destruct(evaluate(Dec(strlit "create_gas")One YhD7(Seq YhD8 YGc),x))as[o z]eqn:D in E;injection E as -> <-.
rewrite evaluate_eqn in D;cbn[evaluate_body]in D;rewrite B in D.
set(y:=set_var(strlit "create_gas")(ValWord gas)x).
destruct(bool_decide _)in D;[|destruct F as[(v0& ->)|(v0& ->)];discriminate D].
lazymatch type of D with context[evaluate(Seq _ _,?st)]=>change st with y in D end.
destruct(evaluate(Seq YhD8 YGc,y))as[o last]eqn:R in D;injection D as -> <-.
destruct(seq_split _ _ _ _ _ R)as[(u&Store&Run)|(Ne&Store)].
2:{
unfold YhD8 in Store;rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
destruct(eval y _)as[[[ptr]| |]|]in Store;try(destruct F as[(v0& ->)|(v0& ->)];discriminate Store).
destruct(eval y _)in Store;try(destruct F as[(v0& ->)|(v0& ->)];discriminate Store).
destruct(mem_stores _ _ _ _)in Store;[injection Store as Eq _;congruence|destruct F as[(v0& ->)|(v0& ->)];discriminate Store]. }
exists u,last,gas.
assert(Y:Ya y(strlit "create_gas")gas)by(unfold y,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(X:Ya y(strlit "gl")gl)by(unfold y,Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact G]).
split.
- unfold YhD9;refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Store)).
eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;[exact A|repeat constructor]]|eapply dec_run;[exact B|repeat constructor]].
- split;[exact(gas_store y u ev(Yfs(strlit "ev")64) (Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")])eq_refl Act Store)|].
split.
+intros name I;rewrite(proj1(Ybl _ _ _ _ Store)).
unfold y,x,set_var;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity.
+split;[unfold Ya;rewrite(proj1(Ybl _ _ _ _ Store));exact Y|].
split;[|exact(conj Run eq_refl)].
assert(V:eval y(Op asm.Sub[Var Local(strlit "gl");Var Local(strlit "create_gas")])=Some(ValWord(gl-gas)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite X,Y;reflexivity. }
destruct(YbK _ _ _ _ _ _(YdC y _ ev 64 Act)V Store)as(_&Balance&Keep).
unfold spendable,Ybj,Yj;rewrite Balance,Reg,Keep by(intro Bad;apply Yds in Bad;change(dimword 64)with 18446744073709551616 in*;lia).
assert(L:w2n gas<=w2n gl).
{ unfold gas;rewrite word_sub_w2n;[lia|apply WORD_LS;rewrite w2n_lsr;change(w2n gl/64<=w2n gl);apply N.div_le_upper_bound;lia]. }
rewrite word_sub_w2n by(now apply WORD_LS);unfold y,x;cbn[set_var set_locals memory];lia.
Qed.
End Qbtj.
Module Qbtk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbbZ QMK QU7 QT Qkd QaL QbU QaF QaZ QCF QUH QQ Qbk Qab QJ Qac QN Qam QNP Qbtj QbrR Qap Qf9 QU Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition creation_fee ev(p:prog 64):=forall(s t:S)r,mapped s ->YH ev ->YF s ev ->
(r=None \/ (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(p,s)=(r,t) ->spendable t ev<=spendable s ev.
Lemma creation_charge ev args:creation_fee ev(panLang.Call(Some(None,None))(strlit "charge_state_gas")args).
Proof.
intros s t r M Fr Act F E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
destruct(clock s=?0)eqn:Tick in E;[(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "charge_state_gas")args b ls rt).
{ exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
destruct(evaluate(b,set_locals ls(dec_clock s)))as[o z]eqn:Body in E.
pose proof(Yh85 s z ev _ args b ls rt o M Fr Act(or_intror eq_refl)Entry Body)as Bound.
destruct o as[[| | | |v|tag ex|evt]|];try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E).
- destruct(negb _)in E;[(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)|];injection E as _<-;exact(Bound Logic.I).
- injection E as<- <-;apply Bound.
destruct F as[Bad|[(z0&Bad)|(ex0&Eq)]];[discriminate Bad|discriminate Bad|injection Eq as ->_;reflexivity].
Qed.
Lemma YhDB ev k e:creation_fee ev(Assign Local k e).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]in E;[|(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)].
repeat match type of E with context[if ?b then _ else _]=>destruct b eqn:? in E;try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E)end.
injection E as<- <-;reflexivity.
Qed.
Lemma YhDC ev c k e args:creation_fee ev(If c(Seq(Assign Local k e)(panLang.Call(Some(None,None))(strlit "charge_state_gas")args))panLang.Skip).
Proof.
intros s t r M Fr Act F E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s c)as[[[w]| |]|]in E;try(destruct F as[->|[(v0& ->)|(v0& ->)]];discriminate E).
destruct(negb _)in E.
2:{ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;reflexivity. }
destruct(seq_split _ _ _ _ _ E)as[(u&A&B)|(N&A)].
- assert(Au:YF u ev).
{ rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(eval s e)in A;[|discriminate A].
repeat match type of A with context[if ?b then _ else _]=>destruct b eqn:? in A;try discriminate A end.
injection A as<-;exact Act. }
exact(N.le_trans _ _ _(creation_charge ev args u t r(YQ _ _ _ _ A M)Fr Au F B)
(YhDB ev k e s u None M Fr Act(or_introl eq_refl)A)).
- exact(YhDB ev k e s t r M Fr Act F A).
Qed.
Definition creation_charge_site:=match YTd with|Dec _ _ _(Seq q _) =>q|_=>panLang.Skip end.
Lemma YhDD ev:Ygaj ev creation_charge_site/\creation_fee ev creation_charge_site.
Proof.
split.
- apply gas_if,Ygan;[apply Ygal;unfold Ygag;intros[H|H];discriminate H|apply Ygak].
- apply YhDC.
Qed.
Theorem YhDE(s t:S)ev r:mapped s ->YH ev ->YF s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YTd,s)=(r,t) ->
(gas_step s t ev/\spendable t ev<=spendable s ev) \/exists u last gas,reached YTd s YGc u/\gas_step s u ev/\YZz s u/\
Ya u(strlit "create_gas")gas/\spendable u ev+w2n gas<=spendable s ev/\
evaluate(YGc,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Act F E.
change(evaluate(Dec(strlit "new_account_charged")One(panLang.Const(n2w 0))
(Seq creation_charge_site YhD9),s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)in E;[|destruct F as[(v0& ->)|(v0& ->)];discriminate E].
set(x:=set_var(strlit "new_account_charged")(ValWord(n2w 0))s).
lazymatch type of E with context[evaluate(Seq _ _,?st)]=>change st with x in E end.
destruct(evaluate(Seq creation_charge_site YhD9,x))as[o z]eqn:R in E;injection E as -> <-.
destruct(YhDD ev)as[Steps Debit].
destruct(seq_split _ _ _ _ _ R)as[(y&A&B)|(N&A)].
- destruct(Steps x y None M Act(or_introl eq_refl)A)as(Move&Loc).
pose proof(Debit x y None M Fr Act(or_introl eq_refl)A)as Bound.
assert(Ay:YF y ev)by(unfold YF;rewrite(proj1 Move);exact Act).
destruct(YhDA y z ev r(YQ _ _ _ _ A M)Ay F B)as(u&last&gas&Visit&Tail&Names&Arg&Credit&Run&End).
right;exists u,last,gas.
split.
+refine(Yn _ _ _ _ _ _ _ Visit).
refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ A)).
eapply reached_child;[apply reached_root|eapply dec_run;reflexivity].
+split;[exact(Ygai x y u ev Move Tail)|].
split.
*intros k H;rewrite(Names k H),(Loc eq_refl k H);destruct H as[->| ->];reflexivity.
*refine(conj Arg(conj _(conj Run End)));rewrite Credit;exact Bound.
- left;exact(conj(proj1(Steps x z r M Act(or_intror F)A))(Debit x z r M Fr Act(or_intror F)A)).
Qed.
End Qbtk.
Module Qbtl.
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
Import Qbbo QMK QZc QNP QbbG Q1z QIy Qar QY QU QZ Qap Q0E QaD QQ Qab QJ Qac Qaa QaR QN Qa5 Qbtk Qf9 Qa8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
 
Definition creation_frame(post u:S)ev(rec:word 64):Prop:=forall q,w2n rec<=w2n q ->(forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w) ->memory u q=memory post q.
Theorem YhDF post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygac s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->
(Live ev rec(ev+n2w 112)%w last/\creation_frame post last ev rec/\spendable last ev<=spendable post ev) \/exists u stop gas,reached after_sender post YGc u/\Ya u(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w u/\creation_frame post u ev rec/\
(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\
Ya u(strlit "create_gas")gas/\spendable u ev+w2n gas<=spendable post ev/\
evaluate(YGc,u)=(o,stop) /\Yl last=Yl stop.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Same:spendable v ev=spendable post ev).
{ destruct Fr as(_&End&_);change(w2n ev+280<=2965299200)in End.
unfold spendable,Ybj,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
destruct(YhDE v final ev o(path_mapped _ _ _ _ M At)Fr(proj1(proj1 St))F Run)as[(Step&Bound)|(u&stop&gas&Site&Move&Loc&Arg&Bound&Tail&End)].
- left.
assert(StepLast:gas_step v last ev)by(change(gas_step v(Yl last)ev);rewrite Exit;exact Step).
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v last Fr Gap Before After StepLast L)as(Next&Keep&_).
split;[exact Next|split].
+intros q H Away;rewrite Keep by assumption;exact(High q H).
+change(spendable(Yl last)ev<=spendable post ev);rewrite Exit,<-Same;exact Bound.
- right;exists u,stop,gas.
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&Keep&Hold).
rewrite Same in Bound.
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj _(conj Arg(conj Bound(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+intros q H Away;rewrite Keep by assumption;exact(High q H).
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qbtl.
Module Qbtm.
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
Import QCV QZc QbZc Qbtl Qbbv Qbc3 Qbbw QNP QbbE Q1z QbbY Qbc7 Qyq QbcA Qar QY QT QU Qkd Qb0 Qan QZ Qap QaD QQ Qa6 QSw Qab Qai QJ Qac Qah Qaa QaR QN QG Qa8 Qf9 Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhDG input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->forall w fin gas,reached after_sender post YGc w ->Ya w(strlit "contract_address")ca ->Live ev rec(ev+n2w 112)%w w ->creation_frame post w ev rec ->
(exists owns,Y7 w bs tx msg fence first owns/\owns ca 24) ->Ya w(strlit "create_gas")gas ->spendable w ev+w2n gas<=spendable post ev ->evaluate(YGc,w)=(o,fin) ->Yl last=Yl fin ->exists v final,reached after_sender post gc_t2 v/\Ya v(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w v/\creation_frame post v ev rec/\
(exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\
Ya v(strlit "create_gas")gas/\spendable v ev+w2n gas<=spendable post ev/\
evaluate(gc_t2,v)=(o,final) /\Yl last=Yl final.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
w fin gas At Key L Rec(owns&R&Own)ArgGas Budget Run Exit.
destruct(Ygb6 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(Ykg s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa5.Yds in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygb4 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(Yhg w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&FirstKeep&Rest&Done).
destruct Held as(group&Group&Field).
assert(Path:reached after_sender post deploy_checks x)by
exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first group).
set(Ok:=fun u:S=>C u/\Hold u/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Keep).
refine(conj(YkT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yy HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(Yhg a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj Lx(conj Group(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
assert(Result:Ok exit).
{ destruct(Ygbe _ _ _ _ _ _(reached_root _ _) (proj1 Mx)KeyX Rest)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&RootRead&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YUH m bs tx msg fence first ca(ex_intro _ group(conj Rm Field))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res group Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La&Ra&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Root))U P Time Floor Before After Fr Gap Cls Layout La RootRead)as(Held&Hb&Lb).
exact(Move b exit Eb(conj Lb(conj(Held group Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit v Done Result)as(Lv&Rv&HighV).
assert(High:forall q,w2n rec<=w2n q ->memory v q=memory w q)by
exact(fun q Q=>eq_trans(HighV q Q)(FirstKeep q Q)).
exists v,final.
refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj Lv(conj _(conj(ex_intro _ group(conj Rv Field))(conj _(conj _(conj Eval(eq_trans Exit End))))))))).
- intros q Q Away;rewrite High by exact Q;exact(Rec q Q Away).
- unfold Ya,v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact ArgGas.
- destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
unfold spendable,Ybj,Yj;rewrite !High by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
Qed.
End Loss.
End Qbtm.
Module Qbtn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB QbeV Qbrd QbbG QB9 QbHV Qbs9 QbsA QbsW QY QqV Qb0 Qap QaG QbU Qak QbDI QQ Qfb Qrq QN Qa8 Qf9 QbDM Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example collision_shape:nonce_tail true=Seq(YuF 184 "create_gas")(Seq YpL YIX).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeH YpL=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhDH(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->Yj t ev 32=Yj s ev 32/\spendable t ev<=spendable s ev.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(YuF 184 "create_gas",s)=(None,u) /\
evaluate(YpL,u)=(None,v) /\evaluate(YIX,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaD(YuF 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD YpL _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YFL(YuF 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFL _ _ u t ex(proj1(YQ _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YQ _ _ _ _ A M)as Mu.
pose proof(Yghi s u ev rec Fr Gap St A)as X.
pose proof(YgZ2 ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
pose proof(YQ _ _ _ _ B Mu)as Mv.
assert(Keep:forall i,i<>184 ->i<=192 ->Yj u ev i=Yj s ev i).
{ intros i Ne Small.
pose proof(proj1(proj1 St))as Ev.
pose proof A as E;unfold YuF in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:Addr;try discriminate E.
destruct(eval s(Op asm.Add[Ya9(strlit "ev")184;Var Local(strlit "create_gas")]))as[w|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:Write in E;try discriminate E.
destruct(YAq[184] (Yfs(strlit "ev")184)
(Op asm.Add[Ya9(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr w eq_refl Ev Addr V)as(j&scalar& [<-|[]] & -> & ->).
apply(proj2(proj2(YbK _ _ _ _ _ _ Addr V A))).
intro Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
split.
- refine(eq_trans(Yfgq YIX v t ev rec 2 r reject_push_effect Mv Fr Gap(proj1(proj1 Y))C _)_).
+destruct Flow as[(val& ->)|(ex& ->)];[exact Logic.I|reflexivity].
+rewrite(Yh9V u v ev Mu Fr(proj1(proj1(proj1(proj1 X))))B);apply Keep;lia.
- assert(Push:spendable t ev=spendable v ev).
{ destruct Flow as[(val& ->)|(ex& ->)].
- exact(Yh9S v t ev rec val Mv Fr(proj1(proj1(proj1 Y)))C).
- exact(YhAO v t ev rec ex Mv Fr(proj1(proj1(proj1 Y)))C). }
rewrite Push.
refine(N.le_trans _ _ _(Yh8V u v ev Mu Fr(proj1(proj1(proj1(proj1 X))))B)_).
unfold spendable,Ybj;rewrite !Keep by lia;reflexivity.
Qed.
End Qbtn.
Module Qbto.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QMK QNP QB9 QY Qkd QaL QaG Qak QaF QCF QQ Qbk QJ Qac QN Qa8 Qf9 Qa5.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Lemma YhDI(s t:S)ev r:mapped s ->YF s ev ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(gc_t2,s)=(r,t) ->exists hit u last,reached gc_t2 s(YMS hit)u/\gas_step s u ev/\YZz s u/\
FLOOKUP(locals u)(strlit "create_gas")=FLOOKUP(locals s)(strlit "create_gas") /\
spendable u ev=spendable s ev/\
evaluate(YMS hit,u)=(r,last) /\Yl t=Yl last.
Proof.
intros M A F E.
destruct(Yghc _ _ _ F E)as[(Site&Done)|(Site&Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj eq_refl(conj eq_refl(conj Done eq_refl))))));repeat split;intros;reflexivity. }
set(slot:=match YcT with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcT with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YMS false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YMS false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s(Seq store(YMS false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:Ygaj ev store)by(apply Ygam;vm_compute;reflexivity).
assert(L:YZz s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u&Write&Tail)|(Bad&Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step&Loc).
exists false,u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj _(conj _(conj Tail eq_refl)))))).
+intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
+change(evaluate(panLang.Store(Yfs(strlit "ev")72)(panLang.Const(n2w 0)),x)=(None,u))in Write.
rewrite(proj1(Ybl _ _ _ _ Write));unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(YbK _ _ _ _ _ _(YdC x _ ev 72 A)
(eq_refl:eval x(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))Write)as(_&_&Keep).
unfold spendable,Ybj,Yj;rewrite !Keep by(intro Bad;apply Yds in Bad;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity.
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0& ->)|(v0& ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0& ->)|(v0& ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
End Qbto.
Module Qbtp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QIx QFa QbeQ QMK QZc Qbtl Qbto QCd QB9 Q1z Qbfi Qee Qb6 Qyq Qar QY QT QU Qkd Qb0 Qan QaJ QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qah Qaa QaR QN QkC QdC QG Qa8 Qf9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhDJ(post last:S)ev rec ca o gas:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yi guestFn_increment_nonce)en/\
Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\
Live ev rec(ev+n2w 112)%w en/\
creation_frame post en ev rec/\
Ya after(strlit "create_gas")gas/\spendable en ev+w2n gas<=spendable post ev/\
(exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\
evaluate(Yi guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\
Ya after(strlit "sender_address")addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem YhDK(x z last:S)ls rt val addr ev rec ca o gas:code x=Yh ->QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists p final,reached after_sender post gc_t2 p/\Ya p(strlit "contract_address")ca/\
Live ev rec(ev+n2w 112)%w p/\creation_frame post p ev rec/\
(exists owns,Y7 p bs tx msg fence first owns/\owns ca 24) /\
Ya p(strlit "create_gas")gas/\spendable p ev+w2n gas<=spendable post ev/\
evaluate(gc_t2,p)=(o,final) /\Yl last=Yl final) ->YhDJ post last ev rec ca o gas.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&final&At&CA&L&Frame& (owns&R&Own) &Gas&Budget&Run&End).
pose proof(Ygha x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(YhDI p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&GLoc&Paid&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(Yghd u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(Ygaf s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ylu bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj _(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros q Q Away;exact(eq_trans(proj2(proj2(proj2 G))q Away)(Frame q Q Away)).
- unfold Ya;rewrite Names,GLoc;exact Gas.
- change(spendable(Yl en)ev+w2n gas<=spendable post ev);rewrite Init;change(spendable u ev+w2n gas<=spendable post ev);now rewrite Paid.
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
Definition YhDL(post last:S)ev rec ca o gas(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\creation_frame post u ev rec/\
Ya after(strlit "create_gas")gas/\spendable after ev+w2n gas<=spendable post ev/\
(exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\
Ybv after bs pl rows n bo arr tx log builder msg fence first/\
Yaz after ev rec/\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
Ym7 u after bs tx msg fence first/\
Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\
Ycv bs tx msg fence first after addr/\
reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.
Theorem YhDM input ctxt s0 k sys lower kb ev rec(post last d:S)ca o gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->YhDJ post last ev rec ca o gas ->exists hit,YhDL post last ev rec ca o gas hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Frame&Gas&Budget&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(Ygkh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(Ygki s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yy _)E:Yy after=Yy t)as Data.
pose proof(YeO u t after bs tx msg fence first Keep(Ya4 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros q Q Away;exact(eq_trans(Hi q Q)(Frame q Q Away)).
- split;[exact Gas|split].
+assert(W:forall q,w2n rec<=w2n q ->memory after q=memory en q).
{ destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Q;rewrite(f_equal memory E:memory after=memory t).
exact(eq_trans(High q ltac:(lia))(Hi q Q)). }
destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
unfold spendable,Ybj,Yj;rewrite !W by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Budget.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yel t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yep t after ev rec Data St)|].
split.
*destruct(YeX s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(Ygw t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgW u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End Qbtp.
Module Qbtq.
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
Import QbeV Qbbo QZc Qbtl Qbtm Qbtn Qbtp Q1z Qee Qyq Qar QY QT QU Qd5 Qgq Qqy Qj2 Qb0 Qan QaJ QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qf9 Qa5.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YPu(post last:S)ev rec:Prop:=YdA post last ev rec/\Yj last ev 32=Yj post ev 32/\
spendable last ev<=spendable post ev.
Lemma YhDN(post u:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->creation_frame post u ev rec ->Yd1 post u ev rec/\Yj u ev 32=Yj post ev 32.
Proof.
intros(_&Roof&_)Gap Keep.
assert(Top:w2n ev+280<=dimword 64)by(change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
split.
- intros q(Watch&_);apply Keep.
+destruct Watch as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia.
+intros i I;apply YSY;[exact(Y72 ev rec q Gap Watch)|exact Top|cbn in I;lia].
- apply Keep;[rewrite Yq by lia;lia|].
intros i I Eq;apply Yds in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
Qed.
Theorem YhDO post last ev rec ca o gas:mapped post ->YH ev ->w2n rec+104<=w2n ev ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YhDL s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas true ->YPu post last ev rec.
Proof.
intros M Fr Gap Flow(u&after&stop&addr&_&Keep&_&Bound&_&_&St&Hi&_&_&_&_&Next&Run&End).
pose proof(path_mapped _ _ _ _ M Next)as Ma.
destruct(YhDH after stop ev rec o Ma Fr Gap St Flow Run)as(Len&Debit).
pose proof(proj1(Yghj after stop ev rec o Ma Fr Gap St Flow Run))as Bank.
destruct(YhDN post after ev rec Fr Gap(fun q Q Away=>eq_trans(Hi q Q)(Keep q Q Away)))as(Obs&Size).
change(YPu post(Yl last)ev rec);rewrite End.
split.
- split;[exact(proj1 Bank)|intros q W;exact(eq_trans(proj2 Bank q W)(Obs q W))].
- split;[exact(eq_trans Len Size)|change(spendable stop ev<=spendable post ev);lia].
Qed.
Theorem YhDP input ctxt s0 k sys lower kb ev rec(x z last d:S)ca o ls rt val addr:code x=Yh ->QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygac s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->YPu post last ev rec \/exists gas,YhDL s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false.
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive.
destruct(YhDF s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap Before After Flow Alive)as[(L&Keep&Bound)|(w&fin&gas&Site&CA&LiveW&Frame&Own&Arg&Bound&Run&End)].
- left;destruct(YhDN post last ev rec Fr Gap Keep)as(Obs&Size).
exact(conj(conj(proj1(proj2(proj1(proj1 L))))Obs)(conj Size Bound)).
- pose proof(YhDG s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Dispatch Body)U P Time Floor Order Before After Layout M Fr Gap St Al Flow
w fin gas Site CA LiveW Frame Own Arg Bound Run End)as Account.
pose proof(YhDK s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls rt val addr ev rec ca o gas
C Ent A Key M Fr Gap Before After Flow Account)as Entry.
destruct(YhDM s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec post last d ca o gas
D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Entry)as[[]Case].
+left;exact(YhDO post last ev rec ca o gas M Fr Gap Flow Case).
+right;exists gas;exact Case.
Qed.
End Loss.
End Qbtq.
Module Qbtr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhe Qbed Qbeh Qyf QQG QbeZ QBp QbeY Qbet Qbfl Qb6 Qbev Qyq QeH Qar QY QT QU Qan QaJ QFy QCC QaD QQ Qa6 Qab Qai QJ QaV Qac Qaa QN Qaq QdC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).
 
Theorem YhDQ input ctxt s0 k d kb(entry result:S)m ca o lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d(Yi guestFn_start_child)entry ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped entry ->Tables entry ->Key entry ca ->Ya entry(strlit "cm")m ->Ya entry(strlit "kind")(n2w 2) ->Yj entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->Yqp o ->evaluate(Yi guestFn_start_child,entry)=(o,result) ->exists z last,Yl result=Yl last/\Y69 entry z/\YZe entry z/\
(forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\
Tables z/\Key z ca/\Yb8 entry z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory entry a) /\
reached(Yi guestFn_start_child)entry YTo z/\evaluate(YTo,z)=(o,last).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(Ygii entry result m ca o(proj1 M)Cm Kind Cell Flow EntryRun)as(z&last&Loc& (a&b&c&mid&e&f&A& (Del&_&rv&Done) &B&
(MarkSite&AddrC&markval&Mark) &E& (VisitE&Arg&ret&Run) &F) &Guard&Tail&Exit).
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta&Ka).
destruct(YgiC input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv
D Site(Yn _ _ _ _ _ _ Route Del)Eq Layout(path_mapped _ _ _ _ M Del)Ta Ka SK Before After Done)as(Tb&Kb&Step&HighB&MsgB).
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc0).
pose proof(path_mapped _ _ _ _ M MarkSite)as Mc.
destruct(YSP c mid bs pl rows n bo arr tx log builder msg fence first ca markval Mc Tc AddrC Kc0 Mark)as(Tv&KeepV&HiV&WordsV).
pose proof(Yca c mid bs tx msg fence first ca KeepV Kc0)as Kv.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first mid e ca E Tv Kv)as(Te&Ke).
pose proof(Yn _ _ _ _ _ _ Route VisitE)as At.
pose proof(path_mapped _ _ _ _ M VisitE)as Me.
assert(Keys:YZe entry e).
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals mid),
(Ygi0 c mid guestFn_mark_account_created markval(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem),
(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals entry).
exact(Ygi0 a b guestFn_destroy_storage rv(proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl)Done k0 Mem). }
assert(Pass:Yb8 entry e bs tx msg fence first).
{ intros X H;exact(Ya4 mid e _ _ _ _ _ E X(KeepV X(Ya4 b c _ _ _ _ _ B X(proj1(proj2 Step X(Ya4 entry a _ _ _ _ _ A X H)))))). }
assert(High:forall q,scratchStart<=w2n q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),HiV,(f_equal memory B:memory c=memory b),HighB,(f_equal memory A:memory a=memory entry);auto. }
assert(Msg:forall q,YB msg 176 q ->memory e q=memory entry q).
{ intros q H;rewrite(f_equal memory E:memory e=memory mid),WordsV,(f_equal memory B:memory c=memory b),MsgB,(f_equal memory A:memory a=memory entry);auto. }
pose proof(YaO _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(YgiB input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret
D(Yn _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Message&Scratch&Body&End).
pose proof(Yn _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&BlockKey&_).
destruct(Ylm input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite BlockKey in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(Ygi5 en fin bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)as(New&Idx&Fields&All&Keep&Hi&Words).
pose proof(eq_trans F End)as Final.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first fin z ca Final(conj New(conj Idx(conj Fields All))) (Yca en fin _ _ _ _ _ _ Keep Kc))as(Tz&Kz).
exists z,last;split;[exact Exit|split;[exact Loc|]].
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys;[exact Ptr|cbn[frame_keys List.map List.In];auto 8]).
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(Ygi0 en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit))
(or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
{ intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above);exact(High q Low). }
refine(conj Tz(conj Kz(conj _(conj _(conj Guard Tail))))).
- intros X H;exact(Ya4 fin z _ _ _ _ _ Final X(Keep X(Own X(Pass X H)))).
- intros q In;rewrite(f_equal memory Final:memory z=memory fin),Words,Message,Msg;assumption||reflexivity.
Qed.
End Entry.
End Qbtr.
Module Qbts.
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
Import Q2m Qbsf QBp QRw QB9 QuB QkU Qqi QY QT QU QQ Qaw Qbk Qab QJ Qac Qaa QN QnT.
Open Scope N_scope.
Local Opaque evaluate Yh dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Theorem YhDR(s t:S)sp fp ca sender r gas:mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "contract_address")ca ->Ya s(strlit "sender_address")sender ->Ya s(strlit "create_gas")gas ->Yqp r ->evaluate(nonce_tail false,s)=(r,t) ->exists x z,reached(nonce_tail false)s Y5g x/\Yl x=Yl s/\
Ya x(strlit "contract_address")ca/\Ya x(strlit "sender_address")sender/\
Ya x(strlit "child_mark")sp/\Ya x(strlit "child_mem_mark")fp/\
Ya x(strlit "create_gas")gas/\evaluate(Y5g,x)=(r,z) /\Yl t=Yl z.
Proof.
intros M Sp Fp Ca Sender Gas Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(Yght s t(strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr")_ _(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Run)as(a&u&last&At&Read& -> &Body&End).
rewrite Sp in Read;injection Read as<-.
destruct(Yght _ last(strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr")_ _(proj1(path_mapped _ _ _ _ M At))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Body)as(b&x&z&Next&Get& -> &Tail&Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as<-.
eexists;exists z;split;[exact(Yn _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]]].
all:unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Lemma YhDS {F}(s:state 64 F)vs ls rt gas:Ya s(strlit "create_gas")gas ->extra.OPT_MMAP(eval s)Yghr=Some vs ->lookup_code Yh(strlit "child_message")vs=Some(Yi guestFn_child_message,(ls,rt)) ->Ya(set_locals ls(dec_clock s))(strlit "gas")gas.
Proof.
intros Arg Args Look.
cbn[Yghr extra.OPT_MMAP eval]in Args.
rewrite Arg in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
reflexivity.
Qed.
Theorem YhDT(x z:S)ev sp fp ca sender r forwarded:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->Ya x(strlit "create_gas")forwarded ->Yqp r ->evaluate(Y5g,x)=(r,z) ->exists m site last bank,reached Y5g x YU1 site/\
Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\
Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\
memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\
globals site=globals x|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\
Yj site m 152=Yj x ev 168/\Yj site m 160=Yj x ev 176/\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\
Yj site m 40=panSem.Word forwarded/\Yj site m 48=panSem.Word bank/\
evaluate(YU1,site)=(r,last) /\Yl z=Yl last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Arg Flow Run.
destruct(Yghq x z _ _(strlit "child_message")Yghr YU1 r(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&t&val&last&Entry&Body&Shape&Ty&Tail&End).
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YJt(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(YgiJ x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd5D en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)as(m& -> &Valid&Low&High&A&B).
pose proof(YhDS x vs ls rt forwarded Arg Args Fn)as Input.
pose proof(proj1(proj2 Typed))as Value.
fold en in Input;unfold Ya in Input,Value;rewrite Input in Value;injection Value as<-.
destruct(YhAf en t fp sp forwarded bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(m' & [= <-] &Debit&Bank).
destruct(YgNT en t fp sp forwarded bank sender ca(ValWord m)
(proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YQy en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YWj en t fp sp forwarded bank(ValWord m)
(proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last,bank.
split;[exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Debit(conj Bank(conj Tail End)))))))))))).
intros a H;apply Outside;unfold Yxi;lia.
Qed.
End Qbts.
Module Qbtt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZc Qbtq QBp Qbts Qbtp QB9 Q1z Qee Qar QY QU Qgq Qb0 QZ Qap QQ Qab QJ Qac Qaa QaR QN QkC QdC Qa8 Qf9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhDU post last ev rec ca o gas:mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yqp o ->YhDL s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->exists a site final m sp fp sender bank,reached after_sender post(nonce_tail false)a/\
reached(nonce_tail false)a YU1 site/\evaluate(YU1,site)=(o,final) /\
Yl last=Yl final/\Yaz a ev rec/\
Ybv a bs pl rows n bo arr tx log builder msg fence first/\
Ycv bs tx msg fence first a sender/\
(exists owns,Y7 a bs tx msg fence first owns/\owns ca 24) /\
Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\
Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
globals site=globals a|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\
Yj site m 152=Yj a ev 168/\Yj site m 160=Yj a ev 176/\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\
Yj site m 40=panSem.Word gas/\Yj site m 48=panSem.Word bank/\
Yd1 post site ev rec/\Yj site ev 32=Yj post ev 32/\
spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow(u&a&stop&sender&_&Keep&Arg&Bound&Held&Tables&Stack&Hi&_&Ca&Sender&Key&Path&Run&Result).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(YeX a ev rec Stack)as(ptr&Ptr&_&Cap).
rewrite Sp in Ptr;injection Ptr as<-.
destruct(YhDR a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Gx&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YhDT x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Gx Flow Body)as(m&site&final&bank&Visit&Cm&Cs&Ms&Fs&_&Fits&Room&Gl&From&To&A&B&Outside&Gas&Bank&Tail&Exit).
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,site,final,m,sp,fp,sender,bank.
split;[exact Path|split;[exact(Yn _ _ _ _ _ _ At Visit)|split;[exact Tail|]]].
split;[exact(eq_trans Result(eq_trans End Exit))|].
refine(conj Stack(conj Tables(conj Key(conj Held(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Fits(conj Room(conj Cap(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Gas(conj Bank _))).
destruct(YhDN post site ev rec Fr Gap(fun q Q Away=>eq_trans(Outside q(or_intror(N.le_trans _ _ _ Cap Q)))(eq_trans(Hi q Q)(Keep q Q Away))))as(Obs&Size).
split;[exact Obs|split;[exact Size|]].
unfold spendable,Ybj,Yj;rewrite !Outside by(right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact Bound.
Qed.
End Loss.
End Qbtt.
Module Qbtu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZc Qbtq QBp Qbts Qbtp QB9 Q1z Qee Qar QY QU Qgq Qb0 QZ Qap QQ Qab QJ Qac Qaa QaR QN QkC QdC Qa8 Qf9 Qbtt Qbem QT QxW Qgw.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhDV post last ev rec ca o gas:mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yqp o ->YhDL s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->exists a site final m sp fp sender bank r,reached after_sender post(nonce_tail false)a/\
reached(nonce_tail false)a(Yi guestFn_start_child)site/\
evaluate(Yi guestFn_start_child,site)=(r,final) /\
((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\
Ya site(strlit "kind")(n2w 2) /\YiZ site YfI/\
Ya site(strlit "out_start")(n2w 0) /\Ya site(strlit "out_size")(n2w 0) /\
Yl last=Yl final/\Yaz a ev rec/\
Ybv a bs pl rows n bo arr tx log builder msg fence first/\
Ycv bs tx msg fence first a sender/\
(exists owns,Y7 a bs tx msg fence first owns/\owns ca 24) /\
Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\
Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\
scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
globals site=globals a|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\
Yj site m 152=Yj a ev 168/\Yj site m 160=Yj a ev 176/\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) /\
Yj site m 40=panSem.Word gas/\Yj site m 48=panSem.Word bank/\
Yd1 post site ev rec/\Yj site ev 32=Yj post ev 32/\
spendable site ev+w2n gas<=spendable post ev.
Proof.
intros M Fr Gap Flow Nonce.
destruct(YhDU s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)as(a&caller&stop&m&sp&fp&sender&bank&Path&Next&Run&Exit&St&Tables&Key&Held&Cm&Ca&Ms&Fs&Low&Fits&Room&Cap&G&From&To&A&B&Outside&Gas&Bank&Obs&Len&Budget).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Mc.
destruct(YgiM caller stop m sp fp ca o(proj1 Mc)Cm Ms Fs Ca Flow Run)as(site&final&r&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Body&End&Result).
exists a,site,final,m,sp,fp,sender,bank,r.
refine(conj Path(conj(Yn _ _ _ _ _ _ Next At)(conj Body(conj Result(conj Kind(conj Scalar(conj Start(conj Size _)))))))).
refine(conj(eq_trans Exit End)(conj St(conj Tables(conj Key(conj Held _))))).
refine(conj Msg(conj Contract(conj Mark(conj Mem(conj Low(conj Fits(conj Room(conj Cap _)))))))).
rewrite(f_equal globals Eq:globals site=globals caller).
unfold Yd1,spendable,Ybj,Yj;rewrite(f_equal memory Eq:memory site=memory caller).
exact(conj G(conj From(conj To(conj A(conj B(conj Outside(conj Gas(conj Bank(conj Obs(conj Len Budget)))))))))).
Qed.
End Loss.
End Qbtu.
Module Qbtv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZc Qhe Qbea Qbtr QBp Qbtp Qbtu QO1 QCd QbrE Qee Qyq Qar QY Qgw QU Qgq Qan Qe7 QaJ QZ QbD Qap Qbg QFy QaF QaD QQ Qa6 Qab Qai QAn QJ Qac Qaa Qm3 QN QdC QG Qa8 Qf9 Qbf Qb6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).
Theorem YhDW input ctxt s0 k d kb post last ev rec ca o gas lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Ydw post ev ->aligned 3 ca ->w2n msg+176<=w2n ca ->Yqp o ->YhDL s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yq5 post last ev rec) \/exists z final m bank rv sender sp,o=Some(panSem.Return(ValWord(n2w 1))) /\
reached YA d YfK z/\evaluate(YfK,z)=(Some(panSem.Return rv),final) /\
Yl last=Yl final/\Tables z/\Key z ca/\
Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\
YiZ z(strlit "csnap"::YfI) /\
Ya z(strlit "child_mark")sp/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\
Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\
Ya z(strlit "contract_address")ca/\Yj z m 32=panSem.Word ca/\
Yj z m 16=panSem.Word sender/\Ycv bs tx msg fence first z sender/\
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\
scratchStart<=w2n m/\w2n m+176<=w2n rec/\
Yj z m 40=panSem.Word gas/\Yj z m 48=panSem.Word bank/\
YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
Ybh z/\Yd1 post z ev rec/\Ydw z ev/\
spendable z ev+w2n gas<=spendable post ev.
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce.
destruct(YhDV s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas M Fr Gap Flow Nonce)as(a&entry&result&m&sp&fp&sender&bank&r&Path&Next&Run&Outcome&Kind&Scalars&Start&Size&Back&St&T&KeyA&Held&Cm&Ca&Ms&Fs&Low&Fits&Room&Cap&Gl&From&To&A&B&Outside&Gas&Bank&Obs&Length&Budget).
pose proof(Yn _ _ _ _ _ _ Path Next)as At.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(YgiO a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:Yb8 a entry bs tx msg fence first).
{ intros owns R.
refine(Yi0 a entry bs tx msg fence first owns R(YbD _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(Yca a entry bs tx msg fence first ca Pass(conj Al(conj CaLow Held)))as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:Yqp r)by(destruct Outcome as[(_&Ret)|(ex& -> & ->)];[now left|right;exists ex;reflexivity]).
pose proof(Yn _ _ _ _ _ _ Route At)as Dispatch.
destruct(YhDQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb entry result m ca r lower
D Site Dispatch U P Time Floor Eq Layout SK Before After Me Te K Cm Kind To Ptr Rflow Run)as(z&final&Exit&Loc&Keys&Hi&Tz&Kz&Hold&Words&Guard&Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->Yj z ev i=Yj entry ev i)by(intros;apply High;rewrite Yq by lia;lia).
pose proof(proj1 St)as(Ev&Cur& (w&Empty) &_).
assert(Active:YF z ev)by(unfold YF;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:Ybh z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:Yd1 post z ev rec).
{ intros q I;rewrite High;[exact(Obs q I)|].
destruct I as([(i&Small& ->)|Big] &_);[rewrite Yq by lia|];lia. }
assert(Le:Ydw z ev)by(exact(YrN post z ev Len(eq_trans(Fields 32 ltac:(lia))Length))).
assert(Paid:spendable z ev+w2n gas<=spendable post ev)by(unfold spendable,Ybj;rewrite !Fields by lia;exact Budget).
destruct(Yghz entry z final m r(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Rflow Tail)as[(ex&Err&Same)|(rv&dep&Ret&Cell&Depth&Open&Body)].
- left;exists ex.
destruct Outcome as[(_&val&V)|(_&_&V)];[rewrite Err in V;discriminate V|].
split;[now rewrite<-V|].
change(Yq5 post(Yl last)ev rec);rewrite Back,Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le(N.le_trans _ _ _(N.le_add_r _ _)Paid)))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One&_)|(ex&Err&V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(Yn _ _ _ _ _ _ Dispatch(Yn _ _ _ _ _ _ Guard Open))(conj Body(conj(eq_trans Back Exit)(conj Tz(conj Kz _)))))).
destruct Loc as(Snap&Names).
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w0&H);exists w0;unfold Ya;rewrite Names by auto;exact H. }
split;[unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfI List.map List.In];auto 8);exact Start|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfI List.map List.In];auto 8);exact Size|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfI List.map List.In];auto 8);exact Ca|].
split;[unfold Yj;rewrite High;[exact To|rewrite Yq by lia;lia]|].
split;[unfold Yj;rewrite High;[exact From|rewrite Yq by lia;lia]|].
split.
{ refine(YgW entry z bs tx msg fence first sender Hold _).
exact(YgW a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold Yj;rewrite High;[exact Gas|rewrite Yq by lia;lia]|].
split;[unfold Yj;rewrite High;[exact Bank|rewrite Yq by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End Qbtv.
Module Qbtw.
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
Import QY QT QU Qcx QcZ QZ QaiM QbD Qap QQ QV1 Qgp Qo1 Qmv QiW Qkl QN Qa8 Qf9 Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhDX(s opened entry:S)m ca ev rec child cr gas bank:mapped s ->Y8 s ->Ybh s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Yj s m 32=panSem.Word ca ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->evaluate(Yi guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~YI1 cr a ->memory entry a=memory opened a) ->Yj s m 40=panSem.Word gas ->Yj s m 48=panSem.Word bank ->Yj entry child 32=panSem.Word(n2w 0) /\spendable entry child=w2n gas.
Proof.
intros M A Em Fr Ev Prev Ptr Room Before Target Msg Kind Open G C Keep Gas Bank.
pose proof A as(hp&fp&sp& (Hp&Fp&Sp) &Ord).
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaK s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:Yqo s)by(exists rec;exact Prev).
pose proof(YGE s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)Open)as CodeRoom.
destruct(YdbO s opened ev(n2w 2)m _ M A Ev Cont Kind Msg Open)as(ch& [= <-] &_&Fc&Zero&_).
destruct(Yawj s opened ev(n2w 2)m fp m _ gas bank _ M Ev Cont Kind Msg Fp Ptr Low(N.le_refl _)Room(Ybp s m 120)CodeRoom Gas Bank Open)as(ch&_& [= <-] &_&Cut&_&Charge&_).
destruct(Yaym s opened ev(n2w 2)m fp m _ gas bank _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom Gas Bank Open)as(ch& [= <-] &_&_&_&Spill).
pose proof(YG7 s opened _ M A Open Logic.I)as Post.
destruct(YT0 s opened ev(n2w 2)m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybp s m 120)CodeRoom Open Post)as(cc&rc& [= <-] &_&Cur&Bottom&Gap&_).
rewrite G,Cur in C;injection C as<-.
assert(Fields:forall i,i<280 ->Yj entry child i=Yj opened child i).
{ intros i I;apply Keep;intros(j&Small&Eq);apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
split;[rewrite Fields by lia;exact Zero|].
unfold spendable,Ybj;rewrite !Fields by lia;rewrite Charge,Spill;change(w2n gas+0=w2n gas);lia.
Qed.
End Qbtw.
Module Qbtx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrD QY Qd2 Qgq Qe7 QcZ QZ Qap QaF Qpv Qah QN Qa8 Qf9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhDY(s en head last fin:S)ev rec m c r kind:YH ev ->w2n rec+104<=w2n ev ->w2n m+176<=w2n rec ->YH c ->w2n r+104<=w2n c ->w2n c+280<=w2n m ->kind<>n2w 0 ->YiM head r ev rec kind m ->Yj head c 32=panSem.Word(n2w 0) ->
(forall a,w2n m<=w2n a ->memory head a=memory en a) ->Yy fin=Yy last ->Yd1 s en ev rec ->Ydw en ev ->spendable en ev+spendable head c+2<=spendable s ev ->
(YF last c/\FLOOKUP(globals last)(strlit "cur_cont")=Some(ValWord r) /\
spendable last c<=spendable head c/\
(forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c<=w2n a) ->Yg5g c a ->YeF c r a ->memory last a=memory head a)) ->Yly s fin ev rec.
Proof.
intros Fr Gap Below Fc Sep EndC Kind Link Zero High End Obs Len Credit(Al&Cl&Paid&Protect).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(Ext:forall a,w2n r<=w2n a ->(w2n a<=w2n r+103 \/w2n c+280<=w2n a \/a=(c+n2w 32)%w) ->a<>(r+n2w 32)%w ->memory fin a=memory head a).
{ intros a A Place Apart;rewrite(f_equal fst End:memory fin=memory last).
apply Protect;[exact A| | |].
- destruct Place as[L|[H| ->]];[auto|right;lia|right;rewrite Yq by lia;lia].
- destruct Place as[L|[H|Eq]];[left;left;left;lia|left;left;auto|right;exists 32;auto].
- split;[|exact Apart].
intros i I Eq;assert(B:i<280/\i<>32)by(cbn in I;intuition lia).
destruct Place as[L|[H| ->]].
+rewrite Eq,Yq in L by lia;lia.
+rewrite Eq,Yq in H by lia;lia.
+apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(Above:forall a,w2n m<=w2n a ->memory fin a=memory en a).
{ intros a B;rewrite Ext;[apply High;exact B|lia|right;left;lia|intros ->;rewrite Yq in B by lia;lia]. }
assert(Fields:forall i,i<280 ->Yj fin ev i=Yj en ev i).
{ intros i I;apply Above;rewrite Yq by lia;lia. }
split.
- intros a H;rewrite Above;[exact(Obs a H)|].
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yq by lia;lia|lia].
- split;[apply(YrN en fin ev Len);exact(Fields 32 ltac:(lia))|].
right;exists c,r,kind,m.
unfold YF;rewrite(f_equal snd End:globals fin=globals last).
split;[exact Al|split;[exact Cl|split;[exact Fc|split;[exact Sep|split;[lia|split;[exact Kind|]]]]]].
split.
+assert(K:forall i,i<104 ->i<>32 ->Yj fin r i=Yj head r i).
{ intros i I Ne;apply Ext;[rewrite Yq by lia;lia|left;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold YiM;rewrite !K by lia;rewrite Ext;[exact Link|lia|left;lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
+split.
*apply YdIJ;unfold Yj;rewrite Ext;[exact Zero|rewrite Yq by lia;lia|auto|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
*assert(Parent:spendable fin ev=spendable en ev)by(unfold spendable,Ybj;rewrite !Fields by lia;reflexivity).
assert(Same:spendable fin c=spendable last c)by(unfold spendable,Ybj,Yj;rewrite(f_equal fst End:memory fin=memory last);reflexivity).
lia.
Qed.
End Qbtx.
Module Qbty.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZc Qhe Qbtv Qyf QOy QBp Qbtp Qbf2 Qbtw QOz Qbf1 QCd QbrE QbrD Qbtx Qbsv Qbfl QbfS Qee Qb6 Qyq QeH Qar QY Qgq Qan Qe7 QaJ QZ QbD Qap Qbg Qaj QaD QbG QQ Qa6 Qab Qai QJ QaV Qac Qah Qaa QN QdC QG Qf9 Qbf Qau.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybv x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Ycb x bs tx msg fence first ca).
Theorem YhDZ input ctxt s0 k d kb post last ev rec ca o gas lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YA,d))) ->w2n YG<=w2n bs ->Yl d=Yl s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Ydw post ev ->aligned 3 ca ->w2n msg+176<=w2n ca ->Yqp o ->YhDL s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o gas false ->Yd1 s post ev rec ->spendable post ev+2<=spendable s ev ->
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yq5 s last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yly s last ev rec).
Proof.
intros D start Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit.
destruct(YhDW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower
D Site Route U P Time Floor Eq Layout SK Before After M Fr Gap Len Al CaLow Flow Nonce)as[(ex&Err&Ev&Cur&Em&Obs&Length&Debit)|
(z&done&m&bank&rv&sender&sp&Ret&Reach&Eval&Back&Tbl&K&Cm&Kind&Sc&Sp&Room&Cap&Off&Size&Ca&Target&From&Sender&Ptr&Low&Below&Gas&Bank&Ez&Cz&Empty&Obs&Length&Budget)].
{ left;exists ex;refine(conj Err(conj Ev(conj Cur(conj Em(conj _(conj Length _)))))).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- lia. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
destruct(Ygir YA d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YXH input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YU3 op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Sep&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower.
destruct(YL8 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YU2 op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
destruct(YhDX op opened entry m ca ev rec child cr gas bank Mop
ltac:(change(Y8(Yl op));now rewrite E)ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other
ltac:(unfold Yj;rewrite Me;exact Gas)ltac:(unfold Yj;rewrite Me;exact Bank))as(Zero&Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ refine(YgW z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(Ya4 z op bs tx msg fence first E owns Rt)). }
assert(Start:Yyw entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
pose proof(Yez input ctxt s0 k _ _ entry(strlit "evm_empty")D Visit ltac:(cbn;auto))as Em.
pose proof(YhBD input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(YhDY s z entry final last ev rec m child cr(n2w 2)Fr Gap Below Fc Sep Cut ltac:(discriminate)Record Zero Upper(eq_trans(f_equal(@Yy _)Back)End)_ Length _ Paid).
- intros q Q;exact(eq_trans(Obs q Q)(Prior q Q)).
- rewrite Total;lia.
Qed.
End Entry.
End Qbty.
Module Qbtz.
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
Import Qbbo QbbW QZc QU7 Qbtq Qbty QbrE QbrD QbbG Q1z QbHV Qee Qbs9 Qyq QbsW Qar QY QT QU Qgq Qb0 Qan Qe7 QaJ Qap QbDI QaD Qbn QQ Qa6 Qai QJ QaV Qac Qby Qadl Qaa QaR QN QG Qf9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhDa(initial t:S)ev rec r:mapped initial ->YH ev ->w2n rec+104<=w2n ev ->Yaz initial ev rec ->
((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,initial)=(r,t) ->YPu initial t ev rec \/Yga0 initial t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(Yga1 _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code initial),
(f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs initial);exact M).
pose proof(YJO ev rec initial u Eq St)as A.
change(evaluate(YIX,u)=(r,last))in Rej.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(v& ->)];[exact Logic.I|reflexivity]).
pose proof(YgYz ev rec Fr Gap _ u last 2 _ reject_push_effect Mu(proj1(proj1 A))Rej Fl)as B.
pose proof(Yfgq _ u last ev rec 2 r reject_push_effect Mu Fr Gap(proj1(proj1 A))Rej Fl)as Len.
split;[exact(proj1(YwF ev rec initial u t A(YwF ev rec u last t B(YJO ev rec last t Exit(proj1(proj1 B))))))|].
change(Yj(Yl t)ev 32=Yj(Yl initial)ev 32/\spendable(Yl t)ev<=spendable(Yl initial)ev).
rewrite Exit,<-Eq;split;[exact Len|].
change(spendable last ev<=spendable u ev).
destruct Flow as[(v& ->)|(ex& ->)].
- rewrite(Yh9S u last ev rec v Mu Fr(proj1(proj1(proj1 A)))Rej);reflexivity.
- rewrite(YhAO u last ev rec ex Mu Fr(proj1(proj1(proj1 A)))Rej);reflexivity.
Qed.
Theorem YhDb input ctxt s0 k sys lower kb ev rec(x z last d:S)ca o ls rt val addr:code x=Yh ->QJ.entry_call x(strlit "get_account")sender_args(Yi guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d after_sender post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Yl d=Yl s ->w2n msg+176<=w2n ca ->Ya post(strlit "contract_address")ca ->Yw7 post(Yaa(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post ->
(exists owns,Y7 post bs tx msg fence first owns/\owns ca 24) ->Ydw post ev ->Yd1 s post ev rec ->spendable post ev+2<=spendable s ev ->evaluate(after_sender,post)=(o,last) ->YPu post last ev rec \/
(exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Yq5 s last ev rec) \/
(o=Some(panSem.Return(ValWord(n2w 1))) /\Yly s last ev rec).
Proof.
intros C Ent A Key post D start main Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow
Eq CaLow LocalKey Safe L Held Len Prior Credit Run.
destruct(YhDa post last ev rec o M Fr Gap(proj1(proj2(proj1(proj1 L))))Flow Run)as[Bad|Warm];[now left|].
pose proof(Ygad s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb post last ev rec ca o
D Sys(Yn _ _ _ _ _ _ Dispatch Body)U P Time Floor Order Before After Layout M Fr Gap St Al Flow(YgaF s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St
Before After LocalKey Safe L Flow Held Warm))as Alive.
destruct(YhDP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls rt val addr
C Ent A Key D Sys Dispatch Body U P Time Floor Order Before After Layout M Fr Gap St Al Flow Alive)as[Bad|(gas&Nonce)];[now left|].
right;exact(YhDZ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb post last ev rec ca o gas lower
D(Yn _ _ _ _ _ _ Sys Dispatch)Body U P(N.le_trans _ _ _ Time(YaO _ _ _ _ Dispatch))Floor Eq Layout Order Before After M Fr Gap Len Al CaLow Flow Nonce Prior Credit).
Qed.
End Loss.
End Qbtz.
Module Qbu0.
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
Import Qbtq Qbei QBp QbrE QbrD QbHV QbsA QbtP Qe0 QU Qgq Qe7 Qap QEr Qbn QQ QB2 QeF Qac QN Qf9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhDc(s post last:S)ev rec r:Yqp r ->Yd1 s post ev rec ->Ydw post ev ->spendable post ev<=spendable s ev ->YPu post last ev rec ->YUB s last ev rec r.
Proof.
intros Flow Prior Len Credit((Stack&Obs) &Size&Debit).
pose proof(proj1 Stack)as(Ev&Cur&Em&_).
assert(Seen:Yd1 s last ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(YrN post last ev Len Size)as Align.
destruct Flow as[(v& ->)|(ex& ->)].
- change(Yly s last ev rec);split;[exact Seen|split;[exact Align|left;split;[exact Ev|split;[exact Cur|lia]]]].
- change(Yq5 s last ev rec);refine(conj Ev(conj Cur(conj Em(conj Seen(conj Align _)))));lia.
Qed.
Lemma YhDd(s post last u mid t:S)ev rec v r:mapped mid ->YH ev ->w2n rec+104<=w2n ev ->Yqp r ->Yd1 s post ev rec ->Ydw post ev ->spendable post ev<=spendable s ev ->Yl mid=Yl last ->evaluate(QEr.after_started,set_var(strlit "started")v(set_locals(locals u)mid))=(r,t) ->
(YPu post last ev rec \/
(v=ValWord(n2w 1) /\Yly s last ev rec)) ->YUB s t ev rec r.
Proof.
intros M Fr Gap Flow Prior Len Credit Frame Tail[Reject|[->Success]].
- apply(YhDc s post t ev rec r Flow Prior Len Credit).
set(x:=set_var(strlit "started")v(set_locals(locals u)mid))in*.
assert(Mx:mapped x)by exact M.
assert(Fl:YaX r)by(destruct Flow as[(w& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
assert(Rx:YPu post x ev rec)by(change(YPu post(Yl mid)ev rec);rewrite Frame;exact Reject).
destruct Rx as(B&Size&Bound).
split;[exact(Yh9Y x t post ev rec r Mx Fr Gap B Tail Fl)|].
split;[exact(eq_trans(Yfgq _ _ _ _ _ _ _ started_tail_checked Mx Fr Gap(proj1 B)Tail Fl)Size)|].
assert(Static:Yeh(effect_function Yzi 1)QEr.after_started=true)by reflexivity.
rewrite(proj2(YfLq _ _ _ ev rec _ _ Static Mx Fr(proj1(proj1 B))Tail Fl));exact Bound.
- destruct(YgiE(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid))t r ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(Exit&w& ->).
change(Yly s(Yl t)ev rec);rewrite Exit.
change(Yly s(Yl mid)ev rec);rewrite Frame;exact Success.
Qed.
End Qbu0.
Module Qbu1.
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
Import QbcF QHs Qbcl Q0m Qbcn Qhe Qbti QBp Qbtz Qbu0 Q1z Qbfb Qbfh QbfL Q8Y Qee Qyq QbtP Qar QY QT Qkd Qav Qgq Qb0 Qsq Qan Qe7 QaJ QaF Qaj QaD QbEM Qcd QYH QaN QQ Qa6 Qab Qai QJ Qac Qaa QaR QN QG Qf9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Ygjd bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YeA bs tx msg fence first).
Theorem YhDe input ctxt s0 k sys lower kb(d h pre u mid t:S)second r ls rt o ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Launch s ->Yaz s ev rec ->Yqp r ->let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjk(YCd second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt ->reached(creation_body second)h YbF en ->Y1c u en mid t r ->Ready s h pre second ->evaluate(YbF,en)=(o,mid) ->Yqp o ->YgkR en mid ev bs tx msg fence first o ->Yd1 s pre ev rec ->Ydw pre ev ->spendable pre ev+2<=spendable s ev ->YUB s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
en Exec Eq Origin Entry At Out Setup Body Flow Get Prior Len Budget.
pose proof(Yn _ _ _ _ _ _ Dispatch Via)as Handler.
destruct Setup as(ev0&rec0&Fr&Gap&Stack0&PreStack&Slot&_&_&_& (Current&_) &_&_&LivePre&Early&_).
pose proof(proj1 Stack0)as(E0&C0&_);pose proof(proj1 Stack)as(Ev&Cur&_).
unfold YF in E0,Ev;rewrite Ev in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
destruct Get as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A& (Key&pm&Ptr&MsgAt) &Read&Post&Tail&Exit).
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0&addr0&P0&A0&K0&_).
destruct Current as(pm1&addr1&P1&_&A1&B1&_).
unfold Yj in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
rewrite P0 in P1;injection P1 as<-.
rewrite A0 in A1;injection A1 as<-.
rewrite B1 in MsgAt;now injection MsgAt as<-. }
destruct(Ygkg s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
destruct(YhD6 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(Yn _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(Obs&Size&Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in*.
assert(Seen:Yd1 s post ev rec)by exact(fun q Q=>eq_trans(Obs q Q)(Prior q Q)).
pose proof(YrN pre post ev Len Size)as AlignPost.
assert(Credit:spendable post ev+2<=spendable s ev)by(rewrite Debit;exact Budget).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
destruct(Ygbs h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yc3 prior ca q Hp Q)as Equal;subst q.
pose proof BeforeAlloc as((_&_& (((RM&_) &_) &_) &_) &_).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start _ YA M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Dispatch))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YgdR h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first
Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgdV h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak
Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(ex_intro _ more(conj Rp(Ext ca 24 Own)):exists owns,Y7 post bs tx msg fence first owns/\owns ca 24)as Held.
pose proof(YgVp prior post bs tx msg fence first ca pl rows n bo arr log builder RM Hp Align Held)as Known.
pose proof(path_mapped _ _ _ _ Me Xsite)as Mx.
pose proof(YhDb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec x z last d ca o ls' rt' val addr(proj1 Mx)Xentry A OriginKey D Sys Dispatch(Yn _ _ _ _ _ _ Via(Yn _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow State(proj1(proj2 Known))LocalKey(Transfer ca Safe)L Held AlignPost Seen Credit Tail)as Result.
destruct Out as[(ex& -> &Err&Back)|(v&w&Return&Started&Back)].
- rewrite Body in Err;injection Err as ->.
change(YUB s(Yl t)ev rec(Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0&_&Fault)|(Bad&_)]];[|exact Fault|discriminate Bad].
exact(YhDc s post last ev rec _ Flow Seen AlignPost ltac:(lia)Reject).
- rewrite Body in Return;injection Return as ->.
change(YUB s(Yl t)ev rec r);rewrite Back.
refine(YhDd s post last u mid w ev rec v r(YQ _ _ _ _ Body Me)Fr Gap Fl Seen AlignPost ltac:(lia)Exit Started _).
destruct Result as[Reject|[(ex&Bad&_)|(Ok&Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right.
Qed.
End Loss.
End Qbu1.
Module Qbu2.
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
Import QbbS QHs Q0m Qbu1 QBp QbrE Q1z Qbfb QbfL Q8Y Qyq QbtP Qar QT Qkd Qgq Qb0 Qan Qe7 QaJ QbD QaF Qaj QaD QYH QaN QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qf9.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Ygjd bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YeA bs tx msg fence first).
Theorem YhDf input ctxt s0 k sys lower kb(d h pre u mid t:S)second r ls rt ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Launch s ->Yaz s ev rec ->Yqp r ->let en:=set_locals ls(dec_clock u)in
evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjk(YCd second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbF ls rt ->reached(creation_body second)h YbF en ->Y1c u en mid t r ->Ready s h pre second ->Yd1 s pre ev rec ->Ydw pre ev ->spendable pre ev+2<=spendable s ev ->YUB s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
en Exec Eq Origin Entry At Out Setup Prior Len Budget.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Via)))as M.
pose proof Setup as(ev0&rec0&Fr&_&Stack0& ((Ev&Cur&Emp&_) &_) &_&_&_&Good&_&_&
(tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(proj1 Stack0)as(E0&C0&_);pose proof(proj1 Stack)as(Ev0&Cur0&_).
unfold YF in E0,Ev0;rewrite Ev0 in E0;injection E0 as<-;rewrite Cur0 in C0;injection C0 as<-.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Ynu bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:Ybh en)by(unfold Ybh;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbF,en)=(o,mid) /\
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\
(forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgZn en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- pose proof(eq_trans(eq_trans(Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R:r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e& -> &Err&_)|(v&w&Ok&_)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(Yq5 s(Yl t)ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _(N.le_add_r _ _)Budget).
- exact(YhDe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt o ev rec
D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Origin Entry At Out Setup Body Flow(YgkS en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run)Prior Len Budget). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
End Qbu2.
Module Qbu3.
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
Import Qbe QhN QbsH QB3 QJb QyR QT Qot Qe7 Qcx QZ Qap QaG QbU Qbn Qqv QpP Qyw QQ QjI Qfb QeF Qab QJ Qah Qby Qkx QN Qam.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import QbsI QbsF QbsG QbrE QAS Qh2 QjV QWG QaF Qf9 Qa8 QY QiF.
Definition YhDg f:=arithmetic_reader 5 f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "stack_pop").
Lemma YhDh {F}(h t:state 64 F)stmt ev r:Yj9(fun _=>false)(effect_function YhDg 5)stmt=true ->mapped h ->YH ev ->YF h ev ->evaluate(stmt,h)=(r,t) ->YaX r ->spendable t ev<=spendable h ev.
Proof.
intros Kind M Fr Ev Run Flow.
set(Q:=fun x:state 64 F=>YF x ev/\spendable x ev<=spendable h ev).
assert(Same:forall x y,Yy y=Yy x ->Q x ->Q y).
{ intros x y E;unfold Q,YF,spendable,Ybj,Yj;rewrite(f_equal snd E:globals y=globals x),(f_equal fst E:memory y=memory x);auto. }
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z E _ _;exact(Same x z E)).
refine(proj2(YAp _ h Q T _(Yo1 _ _ Q T YhDg _ M 5)M(fun _=>false)_ _
Kind h r t(reached_root _ _)(conj Ev(N.le_refl _))Run Flow)).
- intros site f args B Here x p ls rt rr z At(E&I)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(reached_child _ _ _ _ _ _ At(call_child site x f args p ls rt Here Enter))as Hit.
unfold YhDg in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ h Q f Ar T M site args Here x p ls rt rr z At(conj E I)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh9t ev _ h M Fr x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*assert(Fn:FLOOKUP Yh(strlit "charge_gas")=Some([(strlit "amount",One)],(Yi guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Fn)as ->.
exact(Same x z(YbND(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
+apply bool_decide_spec in Pop;subst f.
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction.
*destruct(Yh9v _ h ev(strlit "stack_pop")M Fr eq_refl x args p ls rt z v Enter Hit Body E)as(V&J).
exact(conj V(N.le_trans _ _ _ J I)).
*pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter QAS.YeXj)as ->.
exact(Same x z(YO4(set_locals ls(dec_clock x))z tag ex(proj1 Mx)Body)(conj E I)).
- intros;discriminate.
Qed.
Lemma YhDi {F} stmt(e y o:state 64 F)ev rec r:Yj9(fun _=>false)(effect_function YhDg 5)stmt=true ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->YlW o ev rec e ->evaluate(stmt,e)=(r,y) ->YaX r ->YlW o ev rec y.
Proof.
intros Check M Fe Gap Ie Run Flow.
set(Q:=YlW o ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z).
{ intros x z E _ _(I&L);split;[exact(rjbL_data o x z ev rec E I)|].
apply(YrN x z ev L);now rewrite(f_equal fst E:memory z=memory x). }
refine(YAp _ e Q T _(Yo1 _ _ Q T YhDg _ M 5)M(fun _=>false)_ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix&Len).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx&Ox) &Bf&Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YhDg in B;repeat rewrite orb_true_iff in B;destruct B as[[Ar|Chg]|Pop].
+exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At(conj Ix Len)Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
pose proof(Ykf _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(Yfgv _ e ev rec M Fe Gap site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
+apply bool_decide_spec in Pop;subst f.
pose proof(Ykf _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YvA _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
split;[exact(conj Bz0(conj Bz Az))|].
exact(proj2(Yfgv _ e ev rec M Fe Gap site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Sx Len)Enter Body Fl)).
- intros;discriminate.
Qed.
End Qbu3.
Module Qbu4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsZ QbsH QbsI QbrE Q1z QRi QbsM QbXz QTS Qyq QbtX QbtV Qbt8 QbtE Qar Qx7 QjF QyR QT Qb0 Qe7 Qap Qbp QaF Qf1 QbK QaD Qqv Qk3 QaN QQ Qfb QeF QJ Qac Qah QN Qf9 Qa53 QR9 Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qbu3 QHs Qbth Q0m QYH QbcD Qaa QbcF Qab.
Import Qbtg QTl.
Definition YhDj second:=before_mark Yjk(Y8h second).
Definition YhDk second:=before_mark YhCw(creation_prefix second).
Lemma YhDl second:prefix_target YhCw[] (creation_prefix second)=Some(YhDj second).
Proof. destruct second;reflexivity. Qed.
Lemma YhDm second:Yj9(fun _=>false)(effect_function YhDg 5)(YhDk second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Lemma YhDn second:evm_free YeH(YhDj second)=true.
Proof. destruct second;vm_compute;reflexivity. Qed.
Theorem YhDo {F}(s h t:state 64 F)second ev rec err:Yl h=Yl s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YlW s ev rec s ->evaluate(creation_prefix second,h)=(Some(Exception evm_tag err),t) ->Yq5 s t ev rec.
Proof.
intros H M Fr Gap View Run.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
pose proof(YHX s s h ev rec(f_equal(@Yy _)H)View)as Start.
destruct(YDJ _ _ _(YhDl second)_ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- pose proof(YhDi _ h t s ev rec _(YhDm second)Mh Fr Gap Start Early eq_refl)as(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al).
pose proof(YhDh h t _ ev _(YhDm second)Mh Fr(proj1(proj1(proj1(proj1(proj1 Start)))))Early eq_refl)as Pay.
change(spendable t ev<=spendable(Yl h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))).
- exfalso;exact(YjE(YhDj second,v)(proj1(path_mapped _ _ _ _ Mh Site))(YhDn second)_ _ Body err eq_refl).
Qed.
Lemma YhDp {F}(s h next:state 64 F)second ev rec:Yl h=Yl s ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YlW s ev rec s ->caller_path YhCw(Y8h second)next(creation_body second)h ->YlW s ev rec next.
Proof.
intros H M Fr Gap View To.
destruct(Yz0 _ _ _ _ _ To)as(z&Exec&Same).
assert(Id:before_mark YhCw(creation_body second)=YhDk second)by(destruct second;reflexivity).
rewrite Id in Exec.
pose proof(YHX s s h ev rec(f_equal(@Yy _)H)View)as Start.
exact(YHX s z next ev rec(f_equal(@Yy _)(eq_sym Same))
(YhDi _ h z s ev rec None(YhDm second)M Fr Gap Start Exec Logic.I)).
Qed.
End Qbu4.
Module Qbu5.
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
Import QbsI QSa QbbE QY Qe7 Qap Qah QN Qa8 Qf9.
Open Scope N_scope.
Local Opaque Yh evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhDq(s x z:S)hp stop ev rec:fresh_output x z hp stop ->YH ev ->w2n rec+104<=w2n ev ->YlW s ev rec x ->YlW s ev rec z/\spendable z ev=spendable x ev.
Proof.
intros Out Fr Gap(((St&Obs) &Buf&Arena) &Len).
destruct(Ykg x ev rec 112 Fr Gap St eq_refl)as(_&_&_&Level&Cell).
destruct(Ygav x z hp stop ev rec Out Fr Gap x _ Level Cell Buf Arena)as((Sz&_) &Bz&Az&Rec).
pose proof(Ygau x z hp stop ev rec Out Fr Gap)as Slots.
split.
2:{ unfold spendable,Qa8.Ybj;rewrite !Slots by lia;reflexivity. }
refine(conj(conj(conj Sz _)(conj Bz Az))(YrN x z ev Len(Slots 32 ltac:(lia)))).
intros a W;rewrite<-(Obs a W);destruct W as[[(i&I& ->)|Hi]_].
- exact(Rec i ltac:(lia)).
- apply(fresh_high _ _ _ _ Out);destruct Fr as(L&_);change(scratchStart<=w2n ev)in L;lia.
Qed.
End Qbu5.
Module Qbu6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcC QbsC QT QU Q6u QYH QaN QQ Qab QJ Qah QN Qae Qay Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh.
Lemma YhDr(x u:S)mark target k size f args tail:mapped x ->fills_output k size f args=true ->mark(output_pair k size f args tail)=false ->mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->caller_path mark target u(output_pair k size f args tail)x ->exists hp en b ls rt val z mid,Yo x hp/\w2n(Yab hp size)<=w2n Yz/\
(w2n hp<=w2n Yz ->w2n hp+w2n size<=w2n(Yab hp size)) /\
memory en=memory x/\globals en=globals x|+(strlit "heap_ptr",ValWord(Yab hp size)) /\
memaddrs en=memaddrs x/\be en=be x/\Ya en k hp/\
mapped en/\QJ.entry_call en f args b ls rt/\
evaluate(b,set_locals ls(dec_clock en))=(Some(panSem.Return val),z) /\
Yy mid=Yy z/\
reached(output_pair k size f args tail)x(panLang.Call(Some(None,None))f args)en/\
reached(output_pair k size f args tail)x tail mid/\
caller_path mark target u tail mid.
Proof.
intros M Fill Off1 Off2 Path.
destruct(Yh9m mark target u x k One(strlit "alloc")[panLang.Const size]_ Off1 Path)as(b&ls&rt&v&y& (vs&A&L&_) &B&More&Visit).
injection A as<-.
assert(Fd:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fd in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(YdU st y size v(proj1 M)eq_refl B)as(hp&Ptr&Room&Limit& -> &Mem&G)end.
destruct(evaluate_invariants _ _ _ _ B)as(D&_&Byte&_).
set(en:=set_var k(ValWord hp)(set_locals(locals x)y))in*.
destruct(Y04 _ _ _ _ _ _ More Off2)as(mid&Write&Rest).
destruct(YbE _ _ _ _ _ Write Logic.I)as(ws&p&l&sh&val&z&Args&Look&Run&_&End).
assert(Tick:clock en<>0).
{ intro Z;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Args,Look,Z in Write;discriminate Write. }
exists hp,en,p,l,sh,val,z,mid.
refine(conj Ptr(conj Limit(conj Room(conj Mem(conj G(conj D(conj Byte(conj _(conj(path_mapped _ _ _ _ M Visit)(conj _(conj Run(conj _(conj _(conj _ Rest)))))))))))))).
- unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- exists ws;auto.
- rewrite End;reflexivity.
- exact(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _)).
- exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Write)).
Qed.
End Qbu6.
Module Qbu7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsI Qbch Qbcg QbcC Qbu5 Qbu6 QSa QbcI QY Qsq Qan Qap Qcd QYH QaN QQ QJ QN Qa8 Qf9 Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Lemma YhDs(s x u:S)mark target k size f args tail ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YlW s ev rec x ->fills_output k size f args=true ->
(size=n2w 24 ->Scratch x/\forall hp,Yo x hp ->w2n YG<=w2n hp) ->mark(output_pair k size f args tail)=false ->mark(Seq(panLang.Call(Some(None,None))f args)tail)=false ->caller_path mark target u(output_pair k size f args tail)x ->exists mid,reached(output_pair k size f args tail)x tail mid/\
caller_path mark target u tail mid/\YlW s ev rec mid/\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Fill Floor Off1 Off2 Path.
destruct(YhDr x u mark target k size f args tail M Fill Off1 Off2 Path)as(hp&en&b&ls&rt&val&z&mid&P&Cap&Fit&Mem&Gl&D&B&Key&Me&Enter&Run&Same&At&Visit&Rest).
destruct(proj2(proj2(proj1 View)))as(q&fp&sp& (H&_) &_&Top&_).
pose proof(Yc3 x hp q P H)as Eq;subst q.
pose proof(Fit Top)as Room.
assert(Out:fresh_output x z hp(Yab hp size)).
{ destruct(Ygbz en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
refine(Ygbx x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yo e(Yab hp size)).
{ change(Yo en(Yab hp size));unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygby e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
change(w2n Yz)with scratchStart in Cap;lia.
- destruct(Floor eq_refl)as(Scr&Low).
refine(YgdB e z hp(Yab hp(n2w 24))val Me _ Ptr ltac:(unfold Yab;apply aligned_align) (Low hp P)Room Cap Dest Run).
change(Scratch en);unfold Yb5;rewrite Gl,!FLOOKUP_UPDATE;exact Scr.
- destruct(Floor eq_refl)as(Scr&Low).
refine(YgdD e z hp(Yab hp(n2w 24))val Me _ Ptr ltac:(unfold Yab;apply aligned_align) (Low hp P)Room Cap Dest Run).
change(Scratch en);unfold Yb5;rewrite Gl,!FLOOKUP_UPDATE;exact Scr. }
destruct(YhDq s x z hp _ ev rec Out Fr Gap View)as(V&Debit).
exists mid;refine(conj Visit(conj Rest(conj(YHX s z mid ev rec Same V)_))).
unfold spendable,Qa8.Ybj,Yj;rewrite(f_equal fst Same:memory mid=memory z);exact Debit.
Qed.
End Qbu7.
Module Qbu8.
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
Import Qmf QbsI QKY QB3 QbsP Qcf Qh7 Qap QaZ QpP QaN QQ Qbk Qab QbdS QaE QJ Qk7 QN SiteEm QG Qat Qf9.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import Qbu7 QbsQ Qbth QbcC Q0m QbcF QbcD QYH Qaa Q6u.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhDt(second:bool) :prog 64:=match Y8h second with|DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|Seq _ tail=>tail|_=>panLang.Skip end.
Definition YhDu second:=Seq(discard "extend_memory"[RField 1(Var Local(strlit "x"))])(YhDt second).
Definition YhDv:list(exp 64):=[Var Local(strlit "saltv");Var Local(strlit "salt")].
Lemma YhDw(s x u:S)second ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YlW s ev rec x ->caller_path YLK(YUR second)u(Y8h second)x ->exists mid,reached(Y8h second)x(YhDu second)mid/\
caller_path YLK(YUR second)u(YhDu second)mid/\
YlW s ev rec mid/\spendable mid ev=spendable x ev.
Proof.
intros M Fr Gap View Path;destruct second.
- exact(YhDs s x u YLK(YUR true)(strlit "salt")(n2w 32)(strlit "u256_to_be32")YhDv(YhDu true)ev rec M Fr Gap View eq_refl ltac:(discriminate)eq_refl eq_refl Path).
- exists x;exact(conj(reached_root _ _)(conj Path(conj View eq_refl))).
Qed.
Theorem YhDx(start s x u:S)second ev rec:mapped start ->reached QG.entry_call start(Y8h second)x ->YH ev ->w2n rec+104<=w2n ev ->YlW s ev rec x ->caller_path YLK(YUR second)u(Y8h second)x ->exists mid,reached(Y8h second)x(YhDt second)mid/\
caller_path YLK(YUR second)u(YhDt second)mid/\
YlW s ev rec mid/\spendable mid ev<=spendable x ev.
Proof.
intros M At Fr Gap View Path.
destruct(YhDw s x u second ev rec(path_mapped _ _ _ _ M At)Fr Gap View Path)as(y&Visit&Tail&V&Pay).
destruct(Y04 _ _ _ _ _ _ Tail eq_refl)as(mid&Expand&Rest).
pose proof(Yn _ _ _ _ _ _ At Visit)as Hit.
destruct(YhAF start y mid s ev rec _ M(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ _))Fr Gap V Expand)as(_&W&Low).
rewrite Pay in Low.
exists mid;exact(conj(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Expand))(conj Rest(conj W Low))).
Qed.
End Qbu8.
Module Qbu9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbsI Qbch Qbcg QbcC Qbu5 Qbu6 QSa QbcI QY Qsq Qan Qap Qcd QYH QaN QQ QJ QN Qa8 Qf9 Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qah.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yh.
Import alignment.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Import Qbu7 QbcF Q0m Qab Qaw4 Qbe QbsC QYH.
Definition YhDy(q:prog 64):=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]q.
Lemma YhDz(x y:S)mark tail:mapped x ->mark(YhDy tail)=false ->mark tail=true ->caller_path mark tail y(YhDy tail)x ->Yy y=Yy x.
Proof.
intros M Off Stop Path.
destruct(Yh9m mark tail y x(strlit "s")One(strlit "sat_word")[Var Local(strlit "mstart")]tail Off Path)as(b&ls&rt&val&mid& (vs&Args&Look&_) &Run&More&Visit).
pose proof(YY6 _ _ _ _ _ _ More(at_mark _ _ _ Stop))as ->.
rewrite(proj1 M)in Look.
exact(YbV 5(strlit "sat_word")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))mid _(proj1 M)Run).
Qed.
Definition YhE0 second:=match YUR second with|DecCall _ _ _ _(Seq(panLang.Call _ _ args)_)=>args|_=>[]end.
Definition address_tail second:=if second:bool then YCd true else YhDy(YCd false).
Definition YhE1(second:bool):=if second then strlit "compute_create2_contract_address" else strlit "compute_contract_address".
Theorem YhE2(s x u:S)second ev rec:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YlW s ev rec x ->Scratch x ->(forall hp,Yo x hp ->w2n YG<=w2n hp) ->caller_path Yjk(YCd second)u(YUR second)x ->YlW s ev rec u/\spendable u ev=spendable x ev.
Proof.
intros M Fr Gap View Layout Floor Path.
assert(Shape:YUR second=output_pair(strlit "ca")(n2w 24)(YhE1 second)(YhE0 second)(address_tail second))by(destruct second;reflexivity).
rewrite Shape in Path.
destruct(YhDs s x u Yjk(YCd second)(strlit "ca")(n2w 24)
(YhE1 second)(YhE0 second)(address_tail second)ev rec M Fr Gap View
ltac:(destruct second;reflexivity)(fun _=>conj Layout Floor)eq_refl eq_refl Path)as(mid&Visit&Tail&V&Pay).
assert(Same:Yy u=Yy mid).
{ destruct second.
- pose proof(YY6 _ _ _ _ _ _ Tail(at_mark Yjk(YCd true)mid eq_refl))as ->;reflexivity.
- exact(YhDz mid u Yjk(YCd false)
(path_mapped _ _ _ _ M Visit)eq_refl eq_refl Tail). }
split;[exact(YHX s mid u ev rec Same V)|].
unfold spendable,Qa8.Ybj,Yj;rewrite(f_equal fst Same:memory u=memory mid);exact Pay.
Qed.
End Qbu9.
Module QbuA.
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
Import QbbS QHs Q0m Qbu1 QBp QbrE Q1z Qbfb QbfL Q8Y Qyq QbtP Qar QT Qkd Qgq Qb0 Qan Qe7 QaJ QbD QaF Qaj QaD QYH QaN QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qf9 Qbu2 Qbu4 QbsI Qbth Qap QTl QbEZ QWN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Import Qbtg Qbu8 Qbu9 QbcF QbcD QbsE Qaw4 QRv Qbp Qkc Qag Qcd Qad Qae QbcZ Qsq Qd6 QRV Qbcb Qbu5.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x Yc9 Yc8 YG).
Definition YhE3(s h:S)second ev rec:Prop:=forall next x,caller_path YhCw(Y8h second)next(creation_body second)h ->caller_path YLK(YUR second)x(creation_body second)h ->caller_path YLK(YUR second)x(Y8h second)next ->YlW s ev rec next ->YlW s ev rec x/\spendable x ev<=spendable next ev.
Import Q6h Qah QY.
Lemma YhE4(start s h:S)ev rec:mapped start ->reached QG.entry_call start(creation_body true)h ->YH ev ->w2n rec+104<=w2n ev ->YhE3 s h true ev rec.
Proof.
intros M At Fr Gap next x Early To More View.
pose proof(cut_path_reaches _ _ _ _ _ Early)as First.
destruct(YhDx start s next x true ev rec M(Yn _ _ _ _ _ _ At First)Fr Gap View More)as(mid&Visit&Tail&Vm&Paid).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ First Visit)))as Mm.
destruct(YUS _ _ _ _ _ _ _ _ Tail eq_refl)as(v&Val&Path).
pose proof(YhDz(set_var(strlit "msg")v mid)x YLK(YUR true)Mm eq_refl eq_refl Path)as E.
change(Yy x=Yy mid)in E.
split;[exact(YHX s mid x ev rec E Vm)|].
unfold spendable,Qa8.Ybj,Yj;rewrite(f_equal fst E:memory x=memory mid);exact Paid.
Qed.
Theorem YhE5(start s h u next pre:S)second ev rec bs pl rows n bo arr tx log buf address msg fence first lo:mapped start ->reached QG.entry_call start(creation_body second)h ->Scratch h ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->caller_path Yjk(YCd second)u(creation_body second)h ->caller_path YhCw(Y8h second)next(creation_body second)h ->YlW s ev rec next ->evaluate(creation_prefix second,h)=(None,pre) ->Ygjd bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->YhE3 s h second ev rec ->Yd1 s pre ev rec/\Ydw pre ev/\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Floor Fr Gap Stack Path Early View Exec Ready Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target(fun p=>Yjk p||YLK p) [] (creation_body second)=Some(YUR second))by(destruct second;reflexivity).
destruct(YUt _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x&To&Rest).
assert(Cut2:prefix_target(fun p=>YLK p||YhCw p) [] (creation_body second)=Some(Y8h second))by(destruct second;reflexivity).
destruct(YUt _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y&To2&More).
pose proof(YY6 _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YTe(creation_body second)=true/\
keeps_key(strlit "keccak_pad")YTe(creation_body second)=true)by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yal _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(Yal _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold Yb5;rewrite A,B;exact ScratchH. }
destruct(Yz0 _ _ _ _ _ To)as(prior&Prior&Same).
assert(Id:before_mark YLK(creation_body second)=creation_cut true second)by(destruct second;reflexivity).
rewrite Id in Prior.
destruct Ready as(ev0&rec0&_&_&Stack0&_&_&_&_&_&_&_&_&_&PriorLive&_).
pose proof(proj1 Stack0)as(E0&C0&_);pose proof(proj1 Stack)as(Ev&Cur&_).
unfold YF in E0,Ev;rewrite Ev in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
assert(Low:forall hp,Yo x hp ->w2n YG<=w2n hp).
{ intros hp P.
pose proof(PriorLive prior Prior)as((_&_& (Ix&_) &_) &_).
destruct(YAV prior _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(q&old&fresh&warm& (H&_&_&T&F&A&Top&FH&_) &_).
unfold Yo in H;rewrite(f_equal globals Same:globals prior=globals x)in H.
pose proof(Yc3 x hp q P H)as Eq;subst q;clear - Floor T F A Top FH;lia. }
destruct(YhE2 s x u second ev rec(path_mapped _ _ _ _ Mh Site)Fr Gap Vx Layout Low Rest)as((((_&Obs) &_) &Al) &Cost).
destruct(Yz0 _ _ _ _ _ Path)as(z&Normal&End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
change(Yd1 s(Yl pre)ev rec/\Ydw(Yl pre)ev/\
spendable(Yl pre)ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End QbuA.
Module QbuB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbcb QCV Qbch Qbcg QbdB QbcZ QHs QbbR Qbdj Qbca QbcJ Q7E QHV Q1z QbbY QRi QbcD QbfI Qee QIy Qbbu QbbQ QbXz QTS Qyq Q8h Qar QY Q6h QT Qag QU Qkh Qav Qd2 Qb0 Qan QaJ QZ Qap Qak QaF QbK Qaj QaD QgB Qgv QbEM Qcd QYH Qbn Qk3 QQ Qa6 Qfb QSw Qab Qai Qao QJ Qac Qaa Qkc QN QG QhO Qam Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbt6 QbfJ QaN Qah Qa5 Qbtc Qbtd QbcF Q0m Q7E QbcD QbbR QRv Qbp QTl QCV QbbE Qbte Qbth Qbtg QbuA QbsE QbsQ Qaw4 QbsC Q6u QbsI Qe7 QaZ QY Qa8 Qf9 Q6h.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Ywp s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(YuH s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(Yu7 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Yj4 bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhE6 input ctxt s0 k sys h ev rec lower kb:let f0:=guestFn_op_create in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi f0)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->Yj4 bs pl rows n bo arr tx log buf msg fence first s ->YcB bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->Yaz s ev rec ->Yad s ev ->Y8 s ->YjS s bs pl rows n bo arr tx log builder msg fence first ev ->YhE3 s h false ev rec.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack
Buffer Arena Init next x Early To More View.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Handler)as At.
assert(Cut:prefix_target(fun p=>YLK p||account_mark p) [] (creation_body false)=Some YhCr)by reflexivity.
destruct(YUt _ _ _ _ _ _ _ To Cut eq_refl)as(y&ToY&Bind).
assert(First:prefix_target(fun p=>account_mark p||YhCw p) [] (creation_body false)=Some(Y8h false))by reflexivity.
destruct(YUt _ _ _ _ _ _ _ ToY First eq_refl)as(z&ToZ&Rest).
pose proof(YY6 _ _ _ _ _ _ ToZ Early)as ->.
destruct(Y04 _ _ _ _ _ _ Rest eq_refl)as(mid&Extend&DecMsg).
pose proof(Yn _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(YhAF start next mid s ev rec[RField 1(Var Local(strlit "x"))]M0(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))Fr Gap View Extend)as(Mm&Vm&Paid).
destruct(YUS _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v&ReadMsg&Last).
pose proof(YY6 _ _ _ _ _ _ Last(at_mark account_mark YhCr(set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(Yh9m YLK(YUR false)x y(strlit "a")One(strlit "get_account")[YTF](YUR false)eq_refl Bind)as(p&ls&rt&val&out&Entry&Run&Final&_).
pose proof(YY6 _ _ _ _ _ _ Final(at_mark YLK(YUR false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(YhCt s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb
D Sys Handler U P Time Floor Order Before After Layout Mh E Seed Target Fr Gap Stack Buffer Arena Init y p ls rt val out ToY Entry Run)as(LiveOut&Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->Yj x ev i=Yj mid ev i).
{ intros i Bound;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qa8.Ybj;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St&Obs) &Bf&Ga) &Len).
refine(conj(conj(conj _ _)_)(YrN mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj2(proj1(proj1 LiveOut)))).
- intros q W;rewrite<-(Obs q W);apply High;destruct W as[[(i&I& ->)|Hi]_];[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End Loss.
End QbuB.
Module QbuC.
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
Import QbbS QHs Q0m Qbu1 QBp QbrE Q1z Qbfb QbfL Q8Y Qyq QbtP Qar QT Qkd Qgq Qb0 Qan Qe7 QaJ QbD QaF Qaj QaD QYH QaN QQ Qa6 Qab Qai QJ Qac Qaa QN QG Qf9 Qbu2 Qbu4 QbsI Qbth Qap QTl QbEZ QWN QbuA Qcd QbEM Qav.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Ye9 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Ygjd bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YeA bs tx msg fence first).
Theorem YhE7 input ctxt s0 k sys lower kb(d h t:S)second r ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YA d ->reached YA d(creation_body second)h ->Yl d=Yl s ->Yl h=Yl s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Launch s ->Yaz s ev rec ->Yqp r ->YH ev ->w2n rec+104<=w2n ev ->YlW s ev rec s ->
(forall pre,evaluate(creation_prefix second,h)=(None,pre) ->Ready s h pre second) ->
(second=false ->YhE3 s h false ev rec) ->evaluate(creation_body second,h)=(r,t) ->YUB s t ev rec r.
Proof.
intros D start main Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl
Fr Gap View Setup Suffix Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Via)))as M.
destruct(YPv h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target Yjk[] (creation_body second)=Some(YCd second))by(destruct second;[exact create2_cut|exact YfZr]).
destruct(YgK _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(Yz0 _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+assert(Ms:mapped s)by(change(mapped(Yl s));rewrite<-E;exact M).
exact(YhDo s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(Yz0 _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YF h ev)by(change(YF(Yl h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next&Tail&Early&Visit&V&Pay).
pose proof(Setup pre Exec)as Ready0.
pose proof(YhDp s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YGX start _ YA M0 Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Dispatch))as Scratch.
assert(ScratchH:Yb5 h Yc9 Yc8 YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Via))as AtH.
assert(Middle:YhE3 s h second ev rec).
{ destruct second;[exact(YhE4 start s h ev rec M0 AtH Fr Gap)|exact(Suffix eq_refl)]. }
destruct(YhE5 start s h u next pre second ev rec bs pl rows n bo arr tx log buf address msg fence first lo
M0 AtH ScratchH Floor Fr Gap Stack Path Early Start Exec Ready0 Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yl h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(YhDf s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb d h pre u mid t second r ls rt ev rec
D Sys Dispatch Via State E U P Time Floor Order Before After Layout Initial Stack Fl Exec Eq Path Entry At Out Ready0 Seen Len Budget).
Qed.
End Loss.
End QbuC.
Module QbuD.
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
Import QbrF Qnc QoU QbrJ Qbr9 QbrE Qbs5 QbrD Qp6 Q6P QgR QfP QRi Qwc Qbt4 Qbtb Q8Y Qyq Qdb Qar QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QcM QaD QoT Qbx Qk3 Qa1 QQ QaK Qa6 Qcg Qab Qai QaE Qcr QJ Qac Qaa QN QiR QG Qat Qaz Qau.
Import QbuB QbuC QbfL QbVo QBp QbtP Q0m QbuA QbsI Qf1 Qoc Qb0 QbK Qe7 Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhE8 lower input ctxt s0 k sys x kb en ev rec(b:word 8)h z r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->Qbx.driver_prefix head x ->Yam Yap x=true ->YfE start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbS start x ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->YeA bs tx msg fence first x ->YfB x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Y8 x ->List.In(w2n b)[240;241;242;244;245;250] ->reached YU(dec_clock x)YA en ->Yad x ev ->Yl en=Yl x ->Yaz x ev rec ->Ydw x ev ->reached YA en(Yi(YaA(w2n b)))h ->Yl h=Yl en ->evaluate(Yi(YaA(w2n b)),h)=(r,z) ->match r with|Some(panSem.Return _) =>Yly en z ev rec|Some(Exception tag _) =>tag=strlit "EvmErr" ->Yq5 en z ev rec|_=>True
end.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body.
destruct(YeL x On)as(w&Guard&Pos&Tick).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
destruct(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)x eq_refl Joint)as(Ix& (child&cur&aa&ak&Fr&Small&Gap& (E' &R' &_) &L) &_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(ex_intro _ aa(ex_intro _ ak L):YjS x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj(proj2(proj1(proj2 Gx)))(proj1(proj2 Read))):Yj4 bs pl rows n bo arr tx log buf msg fence first x)as Seed.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in Sys,U,P,Layout.
destruct(List.in_dec N.eq_dec(w2n b)[241;242;244;250])as[Kind|Other].
2:{ assert(Cre:exists second,YaA(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ cbn[List.In]in Bytes,Other.
assert(Two:w2n b=240 \/w2n b=245)by intuition congruence.
destruct Two as[->| ->].
- exists false;reflexivity.
- exists true;reflexivity. }
destruct Cre as(second&Op).
rewrite Op in Hit,Body.
rewrite Equal in Sep,Bank.
pose proof(Ynu bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(Yjj _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(Ygjf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Old)))as Setup.
pose proof(Yn _ _ _ _ _ _ Iter Inside)as Disp.
assert(Out:Yqp r ->YUB(dec_clock x)z ev rec r).
{ intro Flow.
refine(YhE7(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower kb en h z second r ev rec D Sys Disp Hit Frame(eq_trans H Frame)U P Time ltac:(lia)Order Before After TickLayout TickRead Live Flow Fr Gap(conj(conj(conj Live(fun _ _=>eq_refl))(conj Buffer Arena))Aligned)
(fun pre Exec=>Setup en second h pre None Inside Frame Hit(eq_trans H Frame)Exec Logic.I)_ Body).
intro Is;subst second.
exact(YhE6 x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys h ev rec lower kb D Sys(Yn _ _ _ _ _ _ Disp Hit)U P Time ltac:(lia)Order Before After Layout(path_mapped _ _ _ _(Mx:mapped(dec_clock x)) (Yn _ _ _ _ _ _ Inside Hit))
(eq_trans H Frame)Seed(proj1 Read ev E)Fr Gap Live Buffer Arena Init). }
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(Yly(Yl en)z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(Yq5(Yl en)z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Kind.
destruct(List.in_dec N.eq_dec(w2n b)[241;242])as[Value|Quiet].
{ cbn[List.In]in Value.
pose proof(YhCl x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower h(w2n b)ev rec kb z r D Sys(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Inside Hit))U P Time ltac:(lia)Order
ltac:(intuition congruence) (eq_trans H Frame)Before After Buffer Arena Fr Gap Live Layout Init Seed(proj1 Read ev E)KeyGap Aligned Body)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(Yly(Yl en)z ev rec);rewrite Frame;exact(Out(or_introl(ex_intro _ value eq_refl))).
- intro Tag;subst tag;change(Yq5(Yl en)z ev rec);rewrite Frame;exact(Out(or_intror(ex_intro _ err eq_refl))). }
cbn[List.In]in Quiet.
pose proof(YhBQ x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower h(w2n b)z r ev rec kb D Sys(Yn _ _ _ _ _ _ Iter(Yn _ _ _ _ _ _ Inside Hit))U P Time ltac:(lia)KeyGap Order
ltac:(intuition congruence) (eq_trans H Frame)Body Before After Buffer Arena Mx Fr Gap Live Layout Init Seed Aligned)as Out.
destruct r as[[| | | |value|tag err|event]|];try exact Logic.I.
- change(Yly(Yl en)z ev rec);rewrite Frame;exact Out.
- intro Tag;change(Yq5(Yl en)z ev rec);rewrite Frame;exact(Out Tag).
Qed.
End Cleanup.
End QbuD.
Module QbuE.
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
Import QbrF Qnc QoU QbrJ Qbr9 QbrE Qbs5 QbrD Qp6 Q6P QgR QfP QRi Qwc Qbt4 Qbtb Q8Y Qyq Qdb Qar QT Qan QaJ QcW FrameIterationWork Qba QbZ Qak QaF QcM QaD QoT Qbx Qk3 Qa1 QQ QaK Qa6 Qcg Qab Qai QaE Qcr QJ Qac Qaa QN QiR QG Qat Qaz Qau.
Import QbuB QbuC QbfL QbVo QBp QbtP Q0m QbuA QbsI Qf1 Qoc QbuD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Definition YhE9(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=forall cut,lower<=cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yra head cut ->Yh7r start head bs pl rows n bo arr tx log buf msg fence first Extra cut/\
(Yh7r start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->Yh7Z start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
Yh7X bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem YhEA(Extra:S->Prop)lower input ctxt s0 k sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yak bs tx ->
(forall x,Extra x ->G x/\YeA bs tx msg fence first x/\
YfB x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb) ->YhE9 Extra lower ->Yh9K start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads&Next);split;[exact Heads|].
intros Seen;pose proof(Next Seen)as Rest;split;[|exact Rest].
intros prev Eq Bound x y j Pr On Run Again TimeY Bank Arena base credit Meter Limit Work NC pc b Pc Fetch NE NS Bytes.
destruct(YeL x On)as(w&Guard&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
assert(Above:cut<clock x)by lia.
destruct(Earlier x Pr On Above)as(Sep&_&Joint).
destruct(Extract x(proj1(Heads x Pr On Above)))as(Gx&Read&Old&kb&Layout).
pose proof(Yn _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
refine(Yh7l start x y base credit j pc b M(Yn _ _ _ _ _ _ Sys Visit)On Run Bank Arena Meter Limit Work NC Pc Fetch Bytes _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
exact(YhE8 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x kb en ev rec b h z r D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order
Pr On Sep Bank Joint Gx Read Old Layout Arena Bytes Inside Buffer Frame Live Aligned Hit H Body).
Qed.
End Cleanup.
End QbuE.
Module QbuF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbr9 Qtv QbVs QbVr Q6P QsQ QiM QfP Qoc QbRD QsZ QnE Qdb QY QaJ QcW FrameIterationWork Qba QbZ Qak QbV Qbx Qa1 Qcg Qbk QjN QaE Qcr Qkk QN Qaq QiR Qat.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section Boundary.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(cut:N)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Head:=(YfE start bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Good:=(fun x:S=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhEB(s:S):Prop:=exists ev rec tail,YaM s ev rec tail/\exists l data cap p r b len,Yj s ev 88=panSem.Word l/\Yj s l 0=panSem.Word data/\
Yj s l 16=panSem.Word(n2w cap) /\cap<dimword 64/\w2n data<scratchStart/\
List.In(p,r)tail/\Yev s p b len/\~YV data(8*cap)b len.
Definition YhEC(s t:S)j:Prop:=log_pending s t j bs tx \/
(~YbP s t j/\exists pc(b:word 8),eval s(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) /\
~YrK s b/\~Yrz s b/\160<=w2n b<=164/\YhEB s).
Lemma YhED(s t:S)j:Good s ->Head s ->YgG3 s t j ->
~Yh7Y s t j bs pl rows n bo arr tx log buf address msg fence first lo ->
~Yh7B s t j bs tx ->YhEC s t j.
Proof.
intros Logs(_&_&Tail) [Done|(NC&pc&b&Pc&Fetch&NE&NS&W)]NoLog NoAct.
{ left;now left. }
destruct(classical_dec(160<=w2n b<=164))as[Range|Off].
- right;refine(conj NC(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch(conj NE(conj NS(conj Range _)))))))).
destruct(classical_dec(YhEB s))as[C|C];[exact C|].
exfalso;apply NoLog;split;[exact NC|exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Range|right]]]].
set(en:=Ybk(Ya0 s)pc).
apply(YgNB en bs pl rows n bo arr tx log buf address msg fence first lo(proj1(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Logs))).
intros ev rec tail(E&K&Ch).
assert(Chain:YaM s ev rec tail)by
exact(conj E(conj K(Yie en s _ _ _ eq_refl Ch))).
split.
+change(YTR s ev tail).
intros l data cap Slot Data Cap Small Low p r base len In Rel.
destruct(classical_dec(YV data(8*cap)base len))as[A|A];[exact A|].
exfalso;apply C;exists ev,rec,tail;split;[exact Chain|].
exists l,data,cap,p,r,base,len;exact(conj Slot(conj Data(conj Cap(conj Small(conj Low(conj In(conj Rel A))))))).
+exact(YgAw s en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Tail ev rec tail Chain)).
- left;right;split;[exact NC|exists pc,b].
refine(conj Pc(conj Fetch(conj NE(conj NS _)))).
assert(Reject:~((w2n b=49 \/w2n b=63 \/w2n b=59) \/w2n b=60 \/
(w2n b=71/\selfbalance_ready(Ybk(Ya0 s)pc)bs tx))).
{ intro H;apply NoAct;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch H))]. }
split.
+apply YgGM;[apply Yh7W;[exact W|..];tauto|exact Off].
+intros Eq Ready;apply Reject;right;right;split;[exact Eq|intros ev Act;exact(Ready ev Act)].
Qed.
Definition YhEE:Prop:=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->clock y=cut ->YkE x ->Head(dec_clock x) ->YbS start x ->source_work YI YU(dec_clock x)=Some j ->YhEC(dec_clock x)y j ->Head y/\YbS start y.
Lemma YhEF:
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Good x) ->YhEE ->Yh7Z start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Earlier Step x y j Pr On Run Next Time Meter Sep Bank Work Pending ExLog ExAct.
apply(Step x y j Pr On Run Next Time Meter Sep Bank Work).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeL x On)as(w&G&Pos&Tick).
exact(YhED _ _ _(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo
x(dec_clock x)eq_refl(Earlier x Pr On ltac:(lia)))Sep Pending ExLog ExAct).
Qed.
End Boundary.
End QbuF.
Module QbuG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QoU Qbr9 QbrA QbVs Q6P QiM QgR QbuE Qwc QiE Qlw Q8Y Qyq Qar QU QUe QaJ FrameIterationWork Qba QaF Qqf Qbx Qa1 QaK Qbk Qfq Qcr QJ Qr2 QN Qa8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import QbuF QsQ.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Yl3 HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Yet x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YtP(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YhEG(head:state 64 HostMemory.HostMemory)lower:Prop:=
(forall a b,reached driver head Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->clock b=lower ->YYs head a b ->~YewP a ->
~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->clock b=lower ->YYs head a b ->RH a ->~Ymy a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(~Ykn op ->w2n op<>64 ->w2n op<>92 ->~Ydgc a op ->~YeK a op ->List.In(w2n op)YgGL ->
(forall ev,YF a ev ->Ybj a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->~Yf89 a op ->~YeK a op ->List.In(w2n op)YgGL ->W b)).
End Residual.
Section Snapshot.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf msg fence first packet address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Earlier:=(YBe start head bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhEH(Extra:S->Prop)lower:Prop:=forall cut,lower<=cut ->Earlier cut ->Yra head cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Extra x) /\
((forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Extra x) ->YhEE start head cut bs pl rows n bo arr tx log buf address msg fence first lo/\
YhEG bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).
Theorem YhEI(Extra:S->Prop)lower cell dir floor stop:
(forall x,Extra x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YeA bs tx msg fence first x/\
YfB x bs pl rows n bo arr tx log buf address msg fence first lo/\
exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yef=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhEH Extra lower ->YhE9 start head bs pl rows n bo arr tx log buf msg fence first packet address Extra lower.
Proof.
intros Extract Steps cut Le Prior Past.
destruct(Steps cut Le Prior Past)as(Snap&Next).
split.
- intros x Pr On Time.
pose proof(Snap x Pr On Time)as X.
destruct(Extract x X)as(G&Targets&_&kb&_&Key&Layout).
exact(conj X(conj(conj(proj2(proj1(proj2 G)))(proj1 Targets))
(layout_head_cache start x bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout))).
- intros _;destruct(Next Snap)as(Packet&Finish&Dispatch).
refine(conj(YhEF start head cut bs pl rows n bo arr tx log buf address msg fence first lo _ Packet)(conj Finish _)).
{ intros x Pr On Time;exact(proj1(proj2(proj2(Extract x(Snap x Pr On Time))))). }
intros a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self NoLog.
assert(Off:~(160<=w2n op<=164)).
{ intro Range;apply(NoLog Range).
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Extract x(Snap x Pr On ltac:(lia)))as(_&_&Good&_).
exact(proj1(proj1(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Good))). }
destruct(Dispatch a b op Hit Fetch Run Time Origin Read Mem Ne49 Ne63 Ne59 Ne60 Self)as(Ix&Warm).
split.
+intros A B C D E I;exact(Ix A B C D E(YgGM _ I Off)).
+intros I A B C D E In;exact(Warm I A B C D E(YgGM _ In Off)).
Qed.
End Snapshot.
End QbuG.
Module QbuH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QoU QbmE QiM QgR QiE Qlw Q8Y Qbqz QbuG Qar QY QT QU Qan QaJ FrameIterationWork Qba QaF Qqf Qbx Qa1 QaK Qa6 Qbk Qfq Qai Qcr QJ Qr2 QN QG Qa8 Qea.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W:= (@Yl3 HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix:= (fun x:state 64 HostMemory.HostMemory=>Yet x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation RH:= (YtP(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YhEJ(codes:list N) (head:state 64 HostMemory.HostMemory)lower:Prop:=
(forall a b,reached driver head Ybu a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybu,a)=(None,b) ->clock b=lower ->YYs head a b ->~YewP a ->
~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,b) ->clock b=lower ->YYs head a b ->RH a ->~Ymy a(w2n op) ->List.In(w2n op)codes ->
(~Ykn op ->w2n op<>64 ->w2n op<>92 ->~Ydgc a op ->~YeK a op ->
(forall ev,YF a ev ->Ybj a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~Ykn op ->w2n op<>64 ->w2n op<>92 ->~Yf89 a op ->~YeK a op ->W b)).
End Residual.
Definition YhEK:list N:=[84;85;93;240;241;242;244;245;250;255].
Theorem YhEL input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->lower<=edge ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->edge<clock x ->Yb1 x tx/\YeA bs tx msg fence first x) ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhEK head edge ->YhEG bs pl rows n bo arr tx log builder msg fence first head edge.
Proof.
intros D start main builder Sys Path U P Time Floor Order Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem _ _ _ _ _.
assert(Act:w2n op=71 ->YtP bs pl rows n bo arr tx log builder msg fence first b).
{ intro Code.
pose proof(Ygyg start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields&Targets).
unfold w2w in Fetch;rewrite Code in Fetch.
refine(Yh75 input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Path Hit U P Time Floor Order _(Ynu bs tx msg fence first x a Frame Targets)Funding Read Fetch Run).
apply(YhK x a tx Fields);intros spec I;unfold Yj;now rewrite(f_equal(@memory 64 _)Frame:memory a=memory x). }
split.
- intros A B C E F0[Eq|Rest]Stack;[exact(proj1(Act(eq_sym Eq)))|].
exact(proj1(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest)A B C E F0 Stack).
- intros Ix A B C E F0[Eq|Rest];[exact(proj2(Act(eq_sym Eq)))|].
exact(proj2(Dispatch a b op Hit Fetch Run End Origin Read Mem Rest)Ix A B C E F0).
Qed.
End QbuH.
Module QbuI.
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
Import QbXi Qba2 QT QU Qe5 Qd2 QaJ Qap QaF QaU Qgv QQ Qbk QaE QJ Qac Qah QoF Qil QN QGf Qat Qgx QbqO QbqP.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Lemma YhEM {F} main(start a out:state 64 F)ev rec op addr bs pl rows n bo arr tx log builder msg fence first:List.In op YA5 ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YeF ev rec addr ->let Q:=Yh6C bs pl rows n bo arr tx log builder msg fence first a in(forall h y r,reached main start(Yi(Yt7 op))h ->Yl h=Yl a ->evaluate(Yi(Yt7 op),h)=(r,y) ->Yaf r ->Q y/\cellP y ev rec addr(memory a addr)) ->evaluate(YA,a)=(None,out) ->Q out/\YF out ev/\memory out addr=memory a addr.
Proof.
intros Byte Site Fetch M Fe Gap Low Hand Q Body Call.
set(en:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x/\cellP x ev rec addr(memory a addr) ->Q y/\cellP y ev rec addr(memory a addr)).
{ intros x y SF(I&St);split;[exact(Yh6G bs pl rows n bo arr tx log builder msg fence first a x y SF I)|].
exact(cellP_data x y ev rec addr _(f_equal(@Yy _)SF)St). }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z/\cellP z ev rec addr(memory a addr)).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YFW op Byte)(YFV op Byte)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YFW op Byte)(YFV op Byte)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(I& ((E&_) &_) &_&Same).
exact(conj(Yh6G bs pl rows n bo arr tx log builder msg fence first a z(set_locals(locals a)z)eq_refl I)(conj E Same)).
- destruct(Act z _ Run eq_refl)as(Qz& ((Ez&Cz&Bz&Sz) &_) &_&Same).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
destruct(YnS entry u ev rec err v[strlit "ev"]eq_refl Mz Bz Ez Cz Fe Gap Arg Exec)as(KeysEv&Keep).
split.
2:{ split.
- unfold YF;rewrite(f_equal globals End:globals out=globals u),KeysEv by(now left);exact Ez.
- rewrite(f_equal memory End:memory out=memory u),Keep by exact Hand;exact Same. }
apply(Yh6G bs pl rows n bo arr tx log builder msg fence first a u out End).
refine(Yh6H bs pl rows n bo arr tx log builder msg fence first a z u Qz D B _ _).
+intros key I;apply Keys;apply in_or_app;now left.
+intros loc Hi;apply Words;lia.
Qed.
End QbuI.
Module QbuJ.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW QbqO QgJ Qbb Qaz Qa9 Qac Qbd Qcp QeQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YhEN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:Yao s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->YS bs pl rows n bo arr tx log builder fence first reg len ->w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->Yh67 s t bs tx msg.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)H D B Own Before After Keep base off P.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
split.
- unfold Yj;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yeq s t h r Tr D B).
pose proof(Yh6B s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold YB in Cell;unfold YV in Apart;apply Keep;lia.
Qed.
Lemma YhEO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yh67 s t bs tx msg.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp&old&fresh&warm&H&_).
refine(YhEN s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
End QbuJ.
Module QbuK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QIx Qba5 Qbab Qbac Qar QY QT QU Qr8 QaD QQ Qab QJ Qgl QbL4 Qi5 QaI QN QG Qaz QaQ QbqO Qbqf QbuJ QgU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhEP {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yi guestFn_jset)s/\
evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yi guestFn_jdel)s/\
evaluate(Yi guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yao t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yh67 s t bs tx msg.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDE QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgXO s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Yh68 s en t bs tx msg(YhEN s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yh68 en fin t bs tx msg _(Yh6A fin t bs tx msg Ft)).
refine(Yh6d en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen(Ycm t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)ltac:(cbn;auto 10)eq_refl Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(Yfse QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Yh69 s t bs tx msg(f_equal fst Same)Dom Byte).
+destruct(YgXO s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Yh68 s en t bs tx msg(YhEN s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yh68 en fin t bs tx msg _(Yh6A fin t bs tx msg Ft)).
refine(Yh6d en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen(Ycm t fin _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Ft)Post)ltac:(cbn;auto 10)eq_refl Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QbuK.
Module QbuL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbqO QDN QbuK QbMy Qar QU QIS Qvl Qr8 Qh2 QaD QQ QiF Qaf Qao QbLA QJ Qgl QaI QN QG Qaz Qay Qamr.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YhEQ {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=YfyA::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Ya u(strlit "k")(YE bs) ->Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yh67 u t bs tx msg.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbE _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXY u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy9 u f YfyA rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Yh68 u en _ bs tx msg(Yh6A u en bs tx msg eq_refl)_).
refine(Yh68 en z _ bs tx msg _(Yh6A z(empty_locals(set_locals(locals u)z))bs tx msg eq_refl)).
refine(YhEP start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycm(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiF.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXa)as ->.
destruct(Yfsk false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXb)as ->.
right;exact(conj Visit Body).
Qed.
End QbuL.
Module QbuM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbI Qbe QaB QbqO QbuJ QaA QDN QbN0 QbHo QbEj QbuL Qd0 Qar QT QU QtW QdI Qsq Qr8 QmI Qh2 QaD QQ Qa6 Qaw Qab QFp QiF QJ Qgl Qaa QaI QN SiteTracker QG Qaz Qbv QFs Qae Qad.
Import QzJ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Theorem YhER {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start YAj e ->Yak bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAj,e)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->Yh67 e t bs tx msg.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YE2 in Hi;lia).
cbn[YAj Yi guestFn_set_transient_storage body]in Run.
destruct(YwB YAj e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh2.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXe)as ->.
destruct(Yjw(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YED(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(YwB _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbV 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDw e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YhEO e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-Yh67 _ ?last _ _ _=>pose proof(Ycm last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;refine(Yh68 e t2 last bs tx msg _(Yh6A t2 last bs tx msg eq_refl))end.
destruct(YfiX _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(Yh68 e x2 t2 bs tx msg Pair2 _).
exact(YhEQ start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(YwB _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd2 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8S _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnN in D.
injection D as<-;injection E as<-;apply YeN7;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YwG x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-Yh67 _ ?last _ _ _=>pose proof(Ycm last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;refine(Yh68 e t4 last bs tx msg _(Yh6A t4 last bs tx msg eq_refl))end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Yh68 e x2 t4 bs tx msg Pair2 _).
refine(Yh68 x2 x5 t4 bs tx msg _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(YhEN x2 x5 bs pl rows n bo arr tx log builder msg fence first h log YJ RM2 _(eq_trans D5 D4') (eq_trans B5 B4)ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After(fun a E _=>Keep a E)).
unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YhEQ start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QbuM.
Module QbuN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QiX Qei Qbe QbXi QbYA QIx QbN4 Qwd QOZ QbN2 Qba2 QDN QbHn QbuM QbN1 QbHq QbNW QbHp Qar QY QT Qa2 QAS Qr8 QZ Qap QFy Qh2 QaD QaU Qgv Qor QQ Qa6 QB2 Qfb Qab QdT QiF QJ Qah QhC Qb53 Qaa QN Qaq QvT SiteTracker QG QEL QkJ Qaz Qbv Qae Qad.
Import QbqO QbqP.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhES {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yi guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEM ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab) ->scratchStart<=w2n rec ->(YlY ev rec addr/\w2n rec<=w2n addr) ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yi guestFn_op_tstore,h)=(r,t) ->Yaf r ->Yh6C bs pl rows n bo arr tx log builder msg fence first h t/\cellP t ev rec addr(memory h addr).
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_&
(hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
assert(Adr:YB tx 72(tx+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YB in Cell;change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\Yh6C bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Yfzs bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ exact(Yh6I bs pl rows n bo arr tx log builder msg fence first h x y(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory y=memory x)))))PairX). }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(Yyr x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
pose proof(Yh6D bs pl rows n bo arr tx log builder msg fence first h h RM0 eq_refl)as Id.
refine(Y06(Yi guestFn_op_tstore)h P Move YKE _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKE in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytu;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(Yh6H bs pl rows n bo arr tx log builder msg fence first h x z PairX D B _ LowW).
intros name I;apply Keys;cbn in I|-*;tauto. }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YCq _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbV 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Ywr guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFz;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7n x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof(Y7n x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(proj1 PairX)as(top&_&_&_&Ptr&_).
refine(Yh6E bs pl rows n bo arr tx log builder msg fence first h x z PairX(Yh6F bs pl rows n bo arr tx log builder msg fence first x z top(proj1 PairX)RMz Ptr D B _)).
intros;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YNO x z ev rec addr _ Fr Gap(proj2 Clear)Current(YJy x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXn h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YfiZ h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YNO x z ev rec addr _ Fr Gap(proj2 Clear)Current(YJy x z ev rec Fr Gap(YfiV x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QvT.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YeXo)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YfyD start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfzt bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Yh6E bs pl rows n bo arr tx log builder msg fence first h x z PairX(conj RMz _)).
refine(Yh68 x en z bs tx msg(Yh6A x en bs tx msg eq_refl)_).
exact(YhER start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiF.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QbuN.
Module QbuO.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW Qa9 Qac Qbd Qcp QeQ QbqO QbqP Qfq QaH Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YhET {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yh6C bs pl rows n bo arr tx log builder msg fence first s t ->memaddrs t=memaddrs s ->Yet s bs pl rows n bo arr tx log builder msg fence first ->Yet t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&P)Dom((_& (hc&c&_&Sc&Rc&Wc) &
(ha&a&_&Sa&Ra&Wa) & (hb&b&_&Sb&Rb&Wb)) &O).
pose proof R as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&Bl&Tx&W&Group&_).
assert(Move:forall base off h r,YYt bs tx msg base off ->Yan s base off(Yx r) ->YaP s h r ->Yan t base off(Yx r) /\YaP t hp r).
{ intros base off h r Kind(Addr&Slot)Tr.
destruct(P base off Kind)as(E&Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite<-E in Slot.
pose proof(Yh6B t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
split;[split;[now rewrite Dom|exact Slot]|exact(conj(proj1(proj1 Group r I))(proj2 Post))]. }
split.
- split;[exact R|];split;[|split].
+destruct(Move tx 40 hc c ltac:(unfold YYt;auto 6)Sc Rc)as(S&T).
exists hp,c;exact(conj H(conj S(conj T Wc))).
+destruct(Move tx 8 ha a ltac:(unfold YYt;auto 6)Sa Ra)as(S&T).
exists hp,a;exact(conj H(conj S(conj T Wa))).
+destruct(Move bs 72 hb b ltac:(unfold YYt;auto 6)Sb Rb)as(S&T).
exists hp,b;exact(conj H(conj S(conj T Wb))).
- destruct(P msg 152 ltac:(unfold YYt;auto 6))as(A&_).
destruct(P msg 160 ltac:(unfold YYt;auto 6))as(B&_).
unfold Yj in A,B;unfold QajJ.ordered_message_handles,Yaa in*;now rewrite A,B.
Qed.
End QbuO.
Module QbuP.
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
Import QaA QIx QY QT QU QGl QZ QaD QgU QQ Qb9 Qkt Qoy Qbh QaI QN Qaq Qas Qb90 QaQ Qae Qbq QaW Qa9 Qac Qbd Qcp QeQ QbqO QbqP Qfq QaH Qby Qb5 QhF QdE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Lemma YhEU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:Yh6C bs pl rows n bo arr tx log builder msg fence first s t ->
(forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i) ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ydc t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros(R&P)Keep(RM& (hp&A&B&Sa&Sb&Ta&Tb&Sep) &La&Lb).
destruct(P msg 152 ltac:(unfold YYt;auto 6))as(Ma&Ha).
destruct(P msg 160 ltac:(unfold YYt;auto 6))as(Mb&Hb).
pose proof(Keep 168(or_introl eq_refl))as Ea.
pose proof(Keep 176(or_intror eq_refl))as Eb.
unfold Yj in Ma,Mb,Ea,Eb.
split;[exact R|];split.
2:{ unfold Ybg,Yaa in*;rewrite Ea,Eb,Ma,Mb;auto. }
exists hp;split;[unfold Yaa;rewrite Ea;exact A|].
split;[unfold Yaa;rewrite Eb;exact B|].
split;[exact Sa|split;[exact Sb|]].
pose proof RM as(_&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&W&_).
assert(WordAt:forall spec,List.In spec message_access_rows ->Yj s msg(record_offset spec)=Word(Yaa(memory s)msg(record_offset spec))).
{ intros spec I;destruct(Ybn _ _ _ _ spec W I)as(pre&q&rest&E& ((_&Slot) &_)).
unfold Yj in*;unfold Yaa;now rewrite Slot. }
split.
- apply Ha;[rewrite A,La;exact(WordAt(Build_record_table 152 20 24 4)ltac:(now left))|exact Ta].
- split;[|exact Sep].
apply Hb;[rewrite B,Lb;exact(WordAt(Build_record_table 160 52 56 4)ltac:(right;now left))|exact Tb].
Qed.
End QbuP.
Module QbuQ.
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
Import QbXi QbuI QDN QbuN Qar QY QT Qag QUe Qd2 Qt2 QRq QGZ QayV QayU QAS QGc Qr8 QaJ QZ Qap QaF QayX Qwo QaD Qaww Qgv QQ Qbk Qab Qai Qce Qaf Qc2 QJ Qah Qaa Q8D QN QG QkJ QaQ Qea QbqO QbqP.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Theorem YhEV input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya5 s ev rec ->Yb1 s tx ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->
(YlY ev rec addr/\w2n rec<=w2n addr) ->YeF ev rec addr ->cellP s ev rec addr(memory s addr) ->Yh6C bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields Rows Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeYF input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YKh input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
rename Key into Kbuf.
refine(YhEM main sys s t ev rec 93 addr bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Hit Eq Body Good.
change(reached main sys(Yi guestFn_op_tstore)h)in Hit.
change(evaluate(Yi guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YSm h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YSo h bs pl rows n bo arr tx log builder msg fence first ev kb(YSn h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(Yh7 s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yy _)Eq)Cell)).
destruct(YhES start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr
M(Yn _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
exact(Yh6E bs pl rows n bo arr tx log builder msg fence first s h y(Yh6D bs pl rows n bo arr tx log builder msg fence first s h R Eq)Reg).
Qed.
Theorem YhEW input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Y1o s ev rec ->Yb1 s tx ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->forall i,i=168 \/i=176 ->Yh6C bs pl rows n bo arr tx log builder msg fence first s t/\YF t ev/\Yj t ev i=Yj s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call slot Where.
set(x:=(ev+n2w slot)%w).
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+slot)by(apply Off;lia).
assert(Ne:forall i,i<=232 ->i<>slot ->x<>(ev+n2w i)%w)by(intros i I Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YlY ev rec x)by(split;[right;lia|intros i I;apply Ne;cbn in I;lia]).
assert(Hd:YeF ev rec x)by(split;[intros i I;apply Ne;cbn in I;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YhEV input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items x
D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Fields Rows Fetch Call(conj Cls RxBound)Hd Cell).
Qed.
End QbuQ.
Module QbuR.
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
Import QbXi QbuI QDN QbuN Qar QY QT Qag QUe Qd2 Qt2 QRq QGZ QayV QayU QAS QGc Qr8 QaJ QZ Qap QaF QayX Qwo QaD Qaww Qgv QQ Qbk Qab Qai Qce Qaf Qc2 QJ Qah Qaa Q8D QN QG QkJ QaQ Qea QbqO QbqP Qlw QbuO QbuP QbuQ QbXL.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Import extra.
Theorem YhEX input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n log+YJ<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Y1o s ev rec ->Yb1 s tx ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->YtP bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows(Ix&child&r&a&b&_&_&_& (St&L))Fetch Call.
pose proof(proj1 Sx)as(E&R&_).
destruct St as(E' &R' &_);unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(YhEW input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys Path Time U P After Fr Gap Lo Sx Fields Rows Fetch Call)as Access.
pose proof(proj1(Access 168(or_introl eq_refl)))as Post.
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_).
exact(YhET s t bs pl rows n bo arr tx log builder msg fence first Post Dom Ix).
- exists ev,rec,a,b;split;[exact Fr|split;[exact Lo|split;[exact Gap|split]]].
+assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(YgQx input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first(n2w 0)address lo items
D M Base Sys Path Time U P After Fr Gap Lo(proj1 Sx)Floor Rows Fetch Call)as(_&_&_&_&Live).
exact Live.
+exact(YhEU s t bs pl rows n bo arr tx log builder msg fence first ev a b Post(fun i I=>proj2(proj2(Access i I)))L).
Qed.
End QbuR.
Module QbuS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QoU QbmE QiM QgR QiE Qbqz QbuG QU FrameIterationWork Qba Qqf Qbx Qa1 Qfq Qcr Qr2 Qa8.
Import QbT3 Qlw Q8Y Qbqy QbSI Qar QY QT Qkd Qav Qan QaJ QaF Qaj Qqv QQ QaK Qa6 QbO Qbk Qab Qai QJ Qaa QN QG Qea QbK Qac QbuH QbuR QDN Qyq QaD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Definition YhEY:list N:=[84;85;240;241;242;244;245;250;255].
Lemma YhEZ i:List.In i YhEK ->i<>93 ->List.In i YhEY.
Proof. unfold YhEK,YhEY;cbn[List.In];intros H Ne;assert(93<>i)by congruence;tauto. Qed.
Theorem YhEa input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<=edge ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->edge<clock x ->Yb1 x tx/\exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhEY head edge ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhEK head edge.
Proof.
intros D start main builder Sys Path U P Time Before After Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)93)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(YhEZ _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Ygyg start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qav.Yae guestAst _ s0 D)as Base.
destruct(YWJ start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path Hit Time Funding)as(_&_&root&stack&ev&rec&tail&l&N&X&C&Buf).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof Read as(_&child&r&aa&ak&_&Low&_& ((_&R&_) &_)).
pose proof(proj1(proj1 X))as(_&Cur&_);rewrite Cur in R;injection R as<-.
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Snap x Pr On ltac:(lia))as(Fields&kb&ws&item&items&_&_&_&_&_&_&Rows).
unfold w2w in Fetch;rewrite Code in Fetch.
assert(Fa:Yb1 a tx).
{ apply(YhK x a tx Fields);intros spec J;unfold Yj;now rewrite(f_equal(@memory 64 _)Frame:memory a=memory x). }
pose proof(YhEX input ctxt s0 k sys a b ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Sys(Yn _ _ _ _ _ _ Path Hit)ltac:(destruct(evaluate(main,sys))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);cbn in Time;lia)U P After Fr Gap Low(proj1 X)Fa(YcN x a bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Frame Rows)Read Fetch Run)as(Ix&Warm).
split;intros;assumption.
Qed.
End QbuS.
Module QbuT.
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
Import QaA QbNC QlS QGo Qjp QIx QbXh QPl QbZ9 QbZH QOZ Q9Q QbHl QbN3 QbHm QbHn Qar QB4 QhF Qb5 QY QT QBQ Qa2 Quw Qci QdI FirstDirectRows QzE Qvl QAS QCy QZ Qap Qh2 QFY Qet QdE QQ Qa6 QgH QmA Qbb Qaw Qab Qih QaC Qao QJ Qac Qby Qoy QaI QN Qaq Qas SiteTracker Qaz Qbv QFs QaQ QuY Qa3 Qea QaW Qay Qad.
Import QzJ QbqR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qb8V Qb8X QbqQ QbuJ Qbqk Qbiv.
Lemma YhEb {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->Yao c bs pl rows n bo arr tx log builder msg fence first ->Yby c msg ->Yoo origin c bs tx msg ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yoo origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Rx Warm0 Reads Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
cbn[Yi guestFn_warm_storage_key body]in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yh)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yh)by exact C;rewrite Cst,YDa in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdD9 c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yiv c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbE _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yh)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeZ2 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yx b=tab)by(rewrite Pb1;unfold Yaa;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yx b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8U x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yao e bs pl rows n bo arr tx log builder msg fence first)by exact(YhM z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YUi e hp fl ev msg old fresh warm a b _ Wm Gr(Yiv z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
change(Yj e msg 160=Word(Yx b))in Field.
pose proof Layout as(_&_&_&_&TF&FM&MF&FH&_).
pose proof(w2n_lt hp)as Max.
pose proof(proj2 Order)as Gap.
assert(WarmOrder:Yby e msg).
{ apply(Yrv c e msg ltac:(lia));[intros ptr Cptr;apply U1;right;unfold YB in Cptr;lia|exact Warm0]. }
rewrite<-Tb in T.
assert(Final:Yl(YcQ c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
apply(pinned_frame origin u2 _ bs tx msg Final).
refine(Yh6l origin e u2 bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b(YE bs)_ v2 Layout _ Tb2 _ Me T K V Run2 _).
- apply in_or_app;right;rewrite Warm;right;now left.
- apply(Ygs5 e hp b _ Tb2).
destruct WarmOrder as(A&B).
unfold Yaa in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Yaa(memory e)msg 152)+88<=w2n(Yx b))in B.
rewrite Wb0;lia.
- apply(pinned_frame origin z1 e bs tx msg eq_refl).
exact(Y57 origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1 Rz1(YhEO c1 z1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order) (proj2 Order)G1 D1 B1 U1 Rc1)D1(pinned_frame origin c c1 bs tx msg eq_refl Reads)).
Qed.
Lemma YhEc {F}(origin c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YeV c fl ev a b ->Ybg c ev msg ->Yak bs tx ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yby c msg ->Yoo origin c bs tx msg ->evaluate(Yi guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yoo origin t bs tx msg.
Proof.
intros M Fr Ev Sk Car Links Order Prefix.
refine(YhEb origin c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v M Fr Ev Sk Car Links Order _).
destruct Prefix as(_&_&_&h&o&f&w&Lay&_);exists h,o,f,w;exact Lay.
Qed.
End QbuT.
Module QbuU.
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
Import QaA QbNC QlS QGo Qjp QIx QbXh QPl QbZ9 QbZH QOZ Q9Q QbHl QbN3 QbHm QbHn Qar QB4 QhF Qb5 QY QT QBQ Qa2 Quw Qci QdI FirstDirectRows QzE Qvl QAS QCy QZ Qap Qh2 QFY Qet QdE QQ Qa6 QgH QmA Qbb Qaw Qab Qih QaC Qao QJ Qac Qby Qoy QaI QN Qaq Qas SiteTracker Qaz Qbv QFs QaQ QuY Qa3 Qea QaW Qay Qad.
Import QzJ QbqR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qb8V QbuT Qb8X QbqP QbuJ QbqQ.
Section Prelude.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64) (a b:table_instance).
Variables ws:word 64.
Variable cache:table_instance.
Hypothesis M:mapped h.
Hypothesis Links:Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b.
Hypothesis Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev).
Hypothesis Fr:YH ev.
Hypothesis Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb).
Hypothesis K88:88<=w2n kb.
Hypothesis Kpl:w2n kb+128<=w2n pl.
Hypothesis Sk:FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)).
Hypothesis Order:Yak bs tx.
Hypothesis PL:w2n pl+64<=w2n bs.
Local Abbreviation Cx:=(fun x:state 64 F=>YbG x ws cache kb bs pl rows n bo arr tx log builder msg fence first).
Lemma YhEd(origin x y:state 64 F)site f args body ls rt v:lreach(Yi guestFn_op_sload)h site x ->YN site f args ->YF4 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->Cx x ->Yby x msg ->Yao y bs pl rows n bo arr tx log builder msg fence first ->Yoo origin x bs tx msg ->Yoo origin y bs tx msg.
Proof.
intros At Here Allow En Run Ex Sx Cache Warm Ry Reads.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YF4 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En Yv7)as ->.
pose proof(YX5 h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfiS h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
exact(YhEc origin c y bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb
Mx Fr Ex Sx(Yiv x c fl ev a' b' eq_refl Car)L Order(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Warm(pinned_frame origin x c bs tx msg eq_refl Reads)Run). }
assert(Foot:globals y=globals x/\
((forall u,w2n u+8<=w2n Yz ->memory y u=memory x u) \/YdH x y(w2n kb)32 \/YdH x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YWb x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YJB)as ->.
destruct(YKi c y v(YE bs)C Sx ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En QAS.charge_lookup)as ->.
destruct(YID c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yz)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
assert(Rx:Yao x bs pl rows n bo arr tx log builder msg fence first).
{ destruct Cache as(_&_&_&top&o&f' &w&Lay&_);exists top,o,f',w;exact Lay. }
pose proof Rx as(hp&_&_&_&H&_&Lim&_).
refine(Y57 origin x y bs pl rows n bo arr tx log builder msg fence first Rx Ry _ D Reads).
destruct W as[W|[W|W]].
- refine(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;lia.
- refine(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y hp Rx Ry H D B _));intros;apply W;right;lia.
- exact(YhEO x y bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl D B W Rx).
Qed.
End Prelude.
End QbuU.
Module QbuV.
Import QzJ.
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
Import Qeb QbTv QhF Qb5 QY QT QBQ QU Quw QdI FirstDirectRows Qvl QCy Qap QFY QQ Qa6 QgH Qaw QaC Qaj0 QeI Qgl Qac Qby QaI QN Qas Qaz Qbv QFs QaQ Qbq QaW Qay.
Import QbqO Qbqf QbqQ Qb8V QbuJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate.
 
Lemma YhEe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yao s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ya s(strlit "k")key ->evaluate(YdZ 24 "k",s)=(None,t) ->Yh67 s t bs tx msg.
Proof.
intros G M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybn s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t(record_offset row) "k" tx(Yx item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
refine(Yh68 s en t bs tx msg(Yh6A s en bs tx msg Entry)_).
refine(Yh68 en fin t bs tx msg _(Yh6A fin t bs tx msg Exit)).
refine(Yh6c en fin bs pl rows n bo arr tx log builder msg fence first row(Yx item)rv(Ycm s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Member ltac:(discriminate)ltac:(discriminate)SlotE Me T _).
left;exists key,(n2w 1);exact(conj K(conj V Body)).
Qed.
End QbuV.
Module QbuW.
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
Import Qwc Qb8V Qb9G Qb92 Qbd Qar QT Qav Qb9E Qb8r QO9 Qan Qr8 Qaj QaD QQ Qcz Qab Qai Q2M QJ QeI Qcn Qaa QN Qaq QG Qb9F Qars QaQ Qae QY QZ QbqR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhEf origin input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo L nib lower ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
let X:=Yf5U s bs pl rows n bo arr tx log builder msg fence first L in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Ycq s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YEI s X ->evaluate(Ycq,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yoo origin s bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time(Idx&Pins).
pose proof Rs as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YR guestAst _ s0 Decl)).
pose proof(Yae _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yhw Ycq s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top&P&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(J:24<=YJ)by(vm_compute;discriminate).
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(W:forall b len a,X b len ->YB b len a ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf5T input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(Keep:forall a,Yf5I s bs pl rows n bo arr tx log builder msg fence first L a ->memory t a=memory s a).
{ intros a I.
assert(Fp:Yec9 s bs pl rows n bo arr tx log builder msg fence first kbuf a).
{ destruct I as[C|[C|[C|[C|(r&b&len&Rw&Sg&C)]]]];[now left|right;now left|right;right;now left|right;right;right;now left|].
right;right;right;right;exists r,b,len;split;[|auto].
destruct Rw as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data. }
pose proof(Yf4S s bs pl rows n bo arr tx log builder msg fence first kbuf a RM ltac:(lia)Fp)as B.
destruct I as[C|[C|[C|[C|(r&b&len&Lr&Sg&C)]]]].
+apply(W bs 80 a);[left;left;auto|exact C|lia|lia|lia|lia].
+apply(W tx 72 a);[left;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W msg 176 a);[left;right;right;left;auto|exact C|lia|lia|lia|lia].
+apply(W log YJ a);[left;right;right;right;left;auto|exact C|lia|lia|lia|lia].
+destruct(Yf5S s bs pl rows n bo arr tx log builder msg fence first kbuf hp r b len H ltac:(destruct Lr as(h&os&fs&ws&Data);left;exists h,os,fs,ws,L;exact Data)Sg)as(Lb&Sz&Hi).
apply(W b len a);[left;right;right;right;right;exists r;auto|exact C|exact Lb|exact Sz|exact Hi|lia].
}
pose proof RM as(h&os&fs&ws&Lay).
pose proof(proj1 Lay)as H';pose proof(eq_trans(eq_sym H)H')as Eq;injection Eq as<-.
assert(Frame:forall a,Yf3H s bs tx msg os fs ws a ->memory t a=memory s a).
{ intros a I;apply Keep;destruct I as[C|[C|[C|(r&b&len&Ir&_&Sg&C)]]];[now left|right;now left|right;right;now left|].
do 4 right;exists r,b,len;split;[|auto];exists hp,os,fs,ws;split;[exact Lay|split;[exact Ext|apply List.in_or_app;now right]]. }
split.
- exact(Yf3L s t bs pl rows n bo arr tx log builder msg fence first hp top os fs ws Lay P(proj1 Span)D Byte Idx Frame).
- intros off I;rewrite<-(Pins off I);unfold Yj;apply Frame;right;right;left.
unfold YB;destruct I as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbuW.
Module QbuX.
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
Import QbNC QGo Qjp QIx QbMi Qhe QhH QbZ8 QbMh Qxl Qwc Q9Q Qbgo Qbgv Qbgw Qbgp Qbgk Qbgf Qbgl Qqz QbNb QbTq QbTr QbTy QDN QbNG QbNJ QbTw QbN0 QbNI QbEl QbNO QbTz Qty QbEj QiA Qaiy Qar QY QT QBQ QU Qbc QdI FirstDirectRows Qvl Qan Qr8 Qap Qh2 QaD QlU QdE QQ Qa6 Qab Qai Q2M QfZ Qao QJ Qb8 Qaj0 QeI Qac Qaa QN SiteTracker QG Qaz QbNT Qbv QFs Qea QdX Qay Qad.
Import Qb8V Qb8X QbuJ QbqQ QbuV Qbqh QbuW QbqR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem YhEg {F}(origin head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->Yoo origin c bs tx msg ->
(forall before last,reached Yfz c Ycq before ->Ya before(strlit "addr")addr ->YbG before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycq,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yoo origin before bs tx msg ->Yoo origin last bs tx msg) ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->Yoo origin t bs tx msg.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
Ya mid(strlit "addr")addr/\Ygz mid bs addr/\YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\(G mid/\R mid) /\Yoo origin mid bs tx msg).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- split.
{ pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Key))as Kz.
exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhU z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
+pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyo head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
+assert(Post:G mid/\R mid).
{ refine(Yfym head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
split;[exact Post|].
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx)as Rx.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mid(proj1 Post))as Ry.
refine(Y57 origin x1 mid bs pl rows n bo arr tx log builder msg fence first Rx Ry(YhEe x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)Rx Mx(YaS _ _ _)Mark) (proj1(evaluate_invariants _ _ _ _ Mark))_).
apply(pinned_frame origin z1 x1 bs tx msg eq_refl).
exact(Y57 origin c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1(YhM x1 z1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)
(YhEO c1 z1 bs pl rows n bo arr tx log builder msg fence first BL(proj2 Order)G1 D1 B1 U1 Rc1)D1(pinned_frame origin c c1 bs tx msg eq_refl Idx)).
}
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid&last&L&End&Close&A&Km&Cm& (Gm&Rm) &Im).
apply(pinned_frame origin last t bs tx msg Close).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfzl Yfz c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(pinned_frame origin mid last bs tx msg Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Ygnw head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(pinned_frame origin done_ last bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:Yoo origin marked bs tx msg).
{ exact(Yh6f origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked(proj1 W))
(YhU mid mark bs addr Entry Km)Mk K Write(pinned_frame origin mid mark bs tx msg Entry Im)). }
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhU mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read);[|exact(pinned_frame origin marked before bs tx msg Next Ik)].
assert(Bound:clock(snd(evaluate(Yfz,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YhEh origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygz c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->G c ->R c ->Yoo origin c bs tx msg ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yoo origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YhEg origin head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(YhEf origin input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End Ib).
- destruct KeyOrd;lia.
- apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfyh before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbuX.
Module QbuY.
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
Import QiX Qei Qbe QbgV QbMV QGo Qjp QbMi QbZ8 Qwd QB3 QOZ QbN2 Qwc QB0 Q9Q Qbgj Qbgl Qb6 Qqz QbMY QbN3 QbMS QbHr Qbgc QbNF QDN QbNG QbHn QbNW QbMR QbHy QbHz QbHx QiA Qar QY QT Qag Qa2 QU QUe Qj2 Qfa QRq QayV QayU Qan Qr8 QaJ Qap Qwo QaD Qaww QaU QdE QQ QbS Qa6 QB2 Qfb Qxn Qab Qai QdT Qce Qaf Qc2 Qao QJ QaV Qb8 Qah Qb53 Qaa Q8D Qm3 QN SiteTracker Qdv QG QEL Qaz Qbv Qae QdX Qad.
Import QbqR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qb8V Qb8X QbuX.
Theorem YhEi origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->G h ->R h ->lreach(Yi guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yoo origin x bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep Gh Rh At Here En Run Time Reads.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygns head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgVE h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(Yfyf h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(Yfyg x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(YhEh origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Reads)Run Time).
Qed.
End QbuY.
Module QbuZ.
Import Qcz QdD Qas Qb9G.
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
Import QiX Qei Qbe QbgV QbMV QGo Qjp QbMi QbZ8 Qwd QB3 QOZ QbN2 Qwc QB0 Q9Q Qbgj Qbgl Qb6 Qqz QbMY QbN3 QbMS QbHr Qbgc QbNF QDN QbNG QbHn QbNW QbMR QbHy QbHz QbHx QiA Qar QY QT Qag Qa2 QU QUe Qj2 Qfa QRq QayV QayU Qan Qr8 QaJ Qap Qwo QaD Qaww QaU QdE QQ QbS Qa6 QB2 Qfb Qxn Qab Qai QdT Qce Qaf Qc2 Qao QJ QaV Qb8 Qah Qb53 Qaa Q8D Qm3 QN SiteTracker Qdv QG QEL Qaz Qbv Qae QdX Qad.
Import QbqR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QmA Qbgm Qea Qb8V QbqP QbqQ QbMh QbuU QbuY Qbgh.
Theorem YhEj origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sload)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yi guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yaw(YI9 pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->YhG h ev rec ->YO7 h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yi guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->Yby h msg ->Yb1 h tx ->Yoo origin h bs tx msg ->Yoo origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Warm Fields Reads.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(Yfie h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y:state 64 HostMemory=>Yoo origin y bs tx msg).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
assert(Op:Yln x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
split;[|exact(conj Gy(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx))].
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head y Gy)as B.
pose proof A as(top&_&_&_&H&_).
refine(Y57 origin x y bs pl rows n bo arr tx log builder msg fence first A B(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y top A B H Dom Byte _))Dom Hx).
intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Post:Q t).
2:{ exact(proj1 Post). }
refine(Y06(Yi guestFn_op_sload)h Q Move YM9 _ M sload_checked r t(conj Reads(conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YM9 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzi f=true \/f=strlit "charge_gas").
{ unfold Ytd in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
assert(Gz:G z).
{ refine(Yvb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(Ybx _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(hp&_&_&_&H&_&Lim&_).
refine(Y57 origin x z bs pl rows n bo arr tx log builder msg fence first A B(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x z hp A B H Dom Byte _))Dom LiveX).
intros loc L E;apply LowW;exact(N.le_trans _ _ _ E Lim). }
split;[exact Gz|].
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YwG x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YBf f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbV 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(Ywr guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Ygnq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)as A.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)as B.
pose proof A as(top&_&_&_&H&_).
refine(Y57 origin x z bs pl rows n bo arr tx log builder msg fence first A B(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x z top A B H Dom Byte _))Dom LiveX).
intros;apply Words;right;lia.
- apply bool_decide_spec in Ch.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(Ygo4 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia))as(Keep&Rest).
split;[|exact Rest].
exact(YhEi origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))Slot Ptr Cell Key Cache Sep Gh Rh Visit Here En Body ltac:(lia)LiveX).
+assert(Allowed:YF4 f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Ygnr head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
destruct(Ygnl h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL x site f args(fun q u L=>All q u(Yac _ _ _ _ L))Cache Warm Fields Visit Here(or_introl Allowed))as(_&Wx&_&Cx&_).
exact(YhEd h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache
M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL origin x z site f args body ls rt v
Visit Here Allowed En Body(proj1 Current) (All _ _ At)Cx Wx(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head z Gz)LiveX).
Qed.
End QbuZ.
Module Qbua.
Import Qb9H QbNb QlU.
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
Import QiX Qei Qbe QbgV QbMV QGo Qjp QbMi QbZ8 Qwd QB3 QOZ QbN2 Qwc QB0 Q9Q Qbgj Qbgl Qb6 Qqz QbMY QbN3 QbMS QbHr Qbgc QbNF QDN QbNG QbHn QbNW QbMR QbHy QbHz QbHx QiA Qar QY QT Qag Qa2 QU QUe Qj2 Qfa QRq QayV QayU Qan Qr8 QaJ Qap Qwo QaD Qaww QaU QdE QQ QbS Qa6 QB2 Qfb Qxn Qab Qai QdT Qce Qaf Qc2 Qao QJ QaV Qb8 Qah Qb53 Qaa Q8D Qm3 QN SiteTracker Qdv QG QEL Qaz Qbv Qae QdX Qad.
Import QbqR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Qb8V Qb8X QbqP QbqQ QbuZ QmA Qea Qbgm.
Theorem YhEk input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->(YLV start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->
(Yrg ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ygz s bs target ->Yba start ws ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Yks pl bs msg cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->Yby s msg ->Yb1 s tx ->YJ9 s bs tx msg ->Yoo s t bs tx msg.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run Warm Fields Reads.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(Ykk input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yef=Some(ValWord kb)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YAL pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=Yoo s t bs tx msg).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x ->
(forall name,List.In name Yl2 ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YTB x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya5 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(Y8e Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sload)h)in Body.
change(evaluate(Yi guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
assert(Entry:Yfwx start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Ygns head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yac _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(Yfap _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(Yfwz input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(Yfwe start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfit start _ rec lower M Base(Yn _ _ _ _ _ _ Sys Body)
(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfiw input ctxt s0 k x(w2n rec)D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Body)At)
(YcE s ev rec(proj1 Live))(Yfwb input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(Yn _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcE s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(Yfir input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev
D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Ygo5 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(YhU s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End)as(Reserve&Ry&Bank).
assert(Wh:Yby h msg).
{ apply(Yrv s h msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
assert(Fh:Yb1 h tx).
{ apply(YhK s h tx Fields);intros;unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
pose proof(YhEj s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(YhU s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End Wh Fh(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl))))as ReadY.
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
pose proof(Yh6H bs pl rows n bo arr tx log builder msg fence first y y t(Yh6D bs pl rows n bo arr tx log builder msg fence first y y RM eq_refl)Dm Byte
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto)Words)as(Rt&Peers).
exact(Y57 s y t bs pl rows n bo arr tx log builder msg fence first RM Rt Peers Dm ReadY).
Qed.
End Qbua.
Module Qbub.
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
Import QIx QB3 QbW5 Qq8 QbZo QbZp QbZt Qyq Qty Qar QY QT QUe Qd2 Qfa Qan QaJ QZ Qap QaF QgB Qgv QdE QQ QmA Qai QJ QN QG QkJ Qea QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhEl input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R K Layout Fetch Call i I.
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb K Layout)as Head.
unfold Yj;set(x:=(ev+n2w i)%w).
pose proof(proj1 Live)as Sx.
pose proof(YcE s ev rec Sx)as Lo.
pose proof Sx as((Ev&Cur&Empty&Stack) &Bank&Rx).
pose proof Stack as(base&sp&cap&fp&top&B&Sp&Ccap&Size&Limit&Lw&Fitb&Hpt&LowCap&BaseFloor&Ordered&Top).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Offset:w2n x=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->j<>i ->x<>(ev+n2w j)%w)by(intros j J Diff E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Cls:YlY ev rec x)by(split;[right;lia|intros j J;apply Ne;cbn in J;lia]).
assert(Hd:YeF ev rec x)by(split;[intros j J;apply Ne;cbn in J;lia|intro E;apply(f_equal w2n)in E;lia]).
assert(Cell:cellP s ev rec x(memory s x)).
{ split;[exact Sx|split;[|reflexivity]].
intros base0 c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite Ccap in Cc;injection Cc as<-;right;lia. }
assert(RxBound:w2n rec<=w2n x)by lia.
exact(YgW9 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x
D M Base Sys Path Fr Gap Live R Time U P Head Fetch Call Cls RxBound Hd Cell).
Qed.
End Qbub.
Module Qbuc.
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
Import QaA QIx QbTS QbTZ QbZT QbTf QbTe QbTa Qcs QY QU QLu QMU QGl Qr8 QZ QaD Qax0 QQ Qb9 QajH QaI QN Qaq Qas QEg Qb90 QaQ Qae Qbq QlH QaW QeQ Qad QbqO Qhe QbZd Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YhEm {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret:mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(Ycb s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->Yh67 s t bs tx msg.
Proof.
intros M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_&_&Block&Tx&Warm&G&ND&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Finish:forall stop,Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a) ->
(forall q b len a,List.In q active ->Yx q<>Yx outer ->YZ q b len ->YB b len a ->memory t a=memory s a) ->Yh67 s t bs tx msg).
{ intros stop Pt Align Grow Keep Peer.
unfold active in*.
rename G into Group.
set(sp:=Build_record_table 32 20 24 8).
assert(Sp:List.In sp tx_rows)by(unfold sp;cbn[tx_rows List.In];tauto).
destruct(Ybn _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
assert(Id0:Yx outer=Yx item).
{ pose proof(proj2 Slot)as So;pose proof(proj2 Sl)as Sq;change(Yj s tx 32=Word(Yx item))in Sq;congruence. }
intros base off P;split.
- unfold Yj;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+apply(Keep bs 80);[left;left;left;auto|left;lia|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Keep tx 72);[left;right;split;reflexivity|right;lia|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|right;lia|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r ReadSlot Tr;apply(Yeq s t h r Tr D B).
pose proof(Yh6B s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P ReadSlot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I&_)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Distinct:Yx item<>Yx r).
{ destruct Loc as[Old|[(Fresh&spec&Member&E& ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(YMR _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2(map Yx(old++pre0))(map Yx rest0)(Yx item)Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ change(record_offset sp)with 32;destruct P as[(Q&_)|[(_& [A|A])|(Q&_)]];try rewrite Q in*;lia. }
destruct(Ybn _ _ _ _ spec Tx Member)as(pre&q&rest&Eq&Binding).
rewrite map_app in ND;pose proof(proj1(YMR _ _ ND))as Dist;rewrite map_app in Dist.
apply(Yf59 s tx _ _ Tx(proj2(YMR _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yx(old++pre0))(map Yx(rest0++warm))(Yx item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell;refine(Peer r b len a I _ Seg Cell);rewrite Id0;exact(not_eq_sym Distinct). }
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YSM outer active).
assert(Group:Yc1 s hp owns(outer::(items++rest))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))]. }
assert(Width:Yau outer=20).
{ destruct(Ybn _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya8 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
destruct Query as[Created|[Early|[High End]]].
+destruct(YgJU s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro(YgVs s bs tx msg fence first hp outer target Created(proj2 Slot)H Ro)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrU;auto.
+destruct(YgJU s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro(YgJa s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrU;auto.
+destruct(YgVd s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Aln&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peer).
apply(Finish stop Pt Aln ltac:(lia)Keep);intros q b len a I Dist;apply Peer;apply List.in_or_app;right;apply YrU;auto.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSM r items).
assert(Group:Yc1 s hp owns(r::(rest++active))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrU _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&Aln&Grow&Id&_&_&Gt&Keep&Peer).
apply(Finish stop Pt Aln Grow Keep);intros q b len a I0 _;apply Peer;apply List.in_or_app;auto.
Qed.
End Qbuc.
Module Qbud.
Import Qcz QdD.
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
Import QbTE QbUM QbUT QbUV QbNG Qae QGo Qjp QhH QbTm QbUU Qxl Qwc Qqz QbTa QDN QbTJ Qar QT QU Qan Qr8 QaD QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qb8 Qac Qaa QN QG QEg QdX Qb6 QbcM QbMh QbhA Qas Qaq QaR QbZf Qbqi QbqR Qbuc Qbju QbZ8 Qm5 QeI.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem YhEn origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->account_key_phase true s tx target ->YeW s bs target ->Yoo origin s bs tx msg ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\Yoo origin en bs tx msg/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Pins Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgJo input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yoo origin after bs tx msg).
{ exact(Yh6i origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Pins)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(pinned_frame origin after x bs tx msg E Save)|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YhEo origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->YcL bs target ->Yoo origin y bs tx msg ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\Yoo origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
assert(Keys:account_key_phase true y tx target/\YeW y bs target).
{ destruct Position as[Early|Hi].
- exact(YgVw y bs pl rows n bo arr tx log builder msg fence first target(Yqh y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(YhEn origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Marks Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Rec&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(Ygtj head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
pose proof(YhEm en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia)After Older A K T ltac:(right;destruct Position;[left;lia|now right])Update)as Peers.
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame(Y57 origin en fin bs pl rows n bo arr tx log builder msg fence first(RM en Ge) (RM fin Gf)Peers(proj1(evaluate_invariants _ _ _ _ Update))Rec)).
Qed.
End Qbud.
Module Qbue.
Import SourceSemantics.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QGo Qjp QbZ8 QbMh QbSX Qwc Q9Q Qbgo Qbgp Qbgk Qbgf Qqz QbTy QDN QbNG QbTz QiA Qaiy Qar QY QT QU Qan Qr8 Qap QgT QaD QlU QdE QQ Qa6 Qab Qai Q2M QfZ Qao QJ Qb8 QeI Qac QnS Qaa QaI QN SiteTracker QG Qaz QbNT Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QbqR Qbqh QbuW.
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YhEp origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygz c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->G c ->R c ->Yoo origin c bs tx msg ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yoo origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 KeyOrd);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YZ2 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(pinned_frame origin c t bs tx msg Frame Idx).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Ygnw head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YhU c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(pinned_frame origin done_ t bs tx msg Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:Yoo origin marked bs tx msg).
{ exact(Yh6f origin mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head marked(proj1 W))
(YhU c mark bs addr Entry Key)Mk K Write(pinned_frame origin c mark bs tx msg Entry Idx)). }
pose proof(Y2b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcK c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(YhU c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcK marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Bound;change(clock t<=clock done_)in Bound.
pose proof(Yn _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
assert(End:lower<=clock done_)by lia.
refine(YhEf origin input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL Before After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End(pinned_frame origin marked before bs tx msg Next Ik)).
apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfyh before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qbue.
Module Qbuf.
Import Qb9H Qcz QdD Qas Qb9G.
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
Import QbNC QGo Qjp QIx QbMi Qhe QhH QbZ8 QbMh Qxl Qwc Q9Q Qbgo Qbgv Qbgw Qbgp Qbgk Qbgf Qbgl Qqz QbNb QbTq QbTr QbTy QDN QbNG QbNJ QbTw QbN0 QbNI QbEl QbNO QbTz Qty QbEj QiA Qaiy Qar QY QT QBQ QU Qbc QdI FirstDirectRows Qvl Qan Qr8 Qap Qh2 QaD QlU QdE QQ Qa6 Qab Qai Q2M QfZ Qao QJ Qb8 Qaj0 QeI Qac Qaa QN SiteTracker QG Qaz QbNT Qbv QFs Qea QdX Qay Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import QbqR Qbue QbuX.
Theorem YhEq origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yaw(YI9 pl)cache ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(Yoo origin x bs tx msg ->Yoo origin t bs tx msg).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YgoJ head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ygo9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- intros Ix.
exact(YhEp origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YhU x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
(pinned_frame origin x c bs tx msg eq_refl Ix)Run Time).
Qed.
Theorem YhEr origin input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Ygz x bs target ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yoo origin x bs tx msg ->(G t/\R t) /\Yoo origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMd h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgoJ head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YMc u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ygo9 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhe h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgoD input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(YhU x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJz x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
{ exact(Ygo1 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YhU z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YAL pl bs msg next ltac:(lia)ltac:(lia)LocZ)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
{
exact(YhEh origin input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YhU z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)
(pinned_frame origin x c bs tx msg eq_refl Ix)Run Time). }
Qed.
End Qbuf.
Module Qbug.
Import Qb9H Qcz QdD.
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
Import QbUF QGo Qjp QIx Qbgq Qhe Qbgu Qbgz QhH QbZ8 QB3 QbMh Qxl Qwc Q9Q Qbgv Qbgw Qbgp Qb6 Qqz Qbgy Qbh0 Qbh1 QbNb QbTq QbTr QbTt QbUE QbTu QbZN QbUa QDN QbNG Qyq Qbgb Qty QiA Qar QY QT Qag Quw QUe Qfa Qcc QRq Qvl QayV QayU Qan Qr8 QaJ Qap QaF Qwo Qh2 QaD QgB Qaww QaU QAK QdE QQ Qa6 Qab Qai Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QN SiteTracker QG Qaz Qbv QdX Qad.
Import Qao QbN6 QbMi QbqR QbqP QbuJ Qbuf QbuT Qbjv QbhE QbZM Qm5 QOZ QaI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YhEs origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->
(Ycb h bs tx msg fence first target \/YcL bs target) ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->G h ->R h items ->let Live:=fun u=>G u/\Yoo origin u bs tx msg/\YZ7 h u bs pl rows n bo arr tx log builder msg fence first in
Yoo origin h bs tx msg ->
(forall site args x p ls rt v z,lreach opcode h site x ->YN site(strlit "set_storage")args ->Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->G t/\Yoo origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_).
pose proof(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Done:Live t);[|exact(conj(proj1 Done)(proj1(proj2 Done)))].
refine(YgKT h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(fun _ _ RX=>RX)))Run Good Time).
- intros x y Mx Op(Gx&Ix&Pre).
pose proof(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
refine(conj Gy(conj _(Ygoe h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre))).
destruct Op as(_&Dm&B&W).
pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Y57 origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy)
(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx&Ix&Pre)En Body Bound.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yz)in H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- exact(YfyM head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y57 origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top&_&_&_&H&_&Cap&_).
destruct Eff as[S|[W|W]].
- refine(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- refine(proj2(Yh6F bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YhEO x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
refine(Ygod h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygoh head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_&Rx).
destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YhEb origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v
Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML Order(RM e Ge)
(proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(YgnQ head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
+destruct(YgoY input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
destruct(YhEq origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz&_) &Keep). refine(conj Gz(conj(Keep Ix)_)).
intros _;exact(YeO h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Ygz x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(Ylf x bs tx msg fence first target(Yca h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Ygtm x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(YhEr origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz&_) &Iz).
refine(conj Gz(conj Iz _)).
intros _;refine(YeO h x z bs tx msg fence first(Pre(RM x Gx))_).
destruct Position as[Created|Pos].
*exact(proj2(YgoL input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Created Pre Gh Rh At Here En Body Bound Index)).
*exact(proj2(Ygp8 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell(YgVT h bs pl rows n bo arr tx log builder msg fence first target(proj1 Links) (proj2(proj1(proj2(proj1 Ih))))Pos)Cache Sep PW Placed Loc Pos Gh Rh At Here En Body Bound Index)).
+exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix Pre))En Body Bound).
Qed.
End Qbug.
Module Qbuh.
Import Qcz QdD.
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
Import QaA QIx Qhe Qbgu QbZd QbTS QbTZ QbMh Qwc Qb6 Qbbg QZl Qqz QbTf QbTa QDN Qty QbTJ Qar Qcs QY QT QU QLu QMU QGl Qan Qr8 QZ Qco QaD Qax0 QQ QbS Qab Qai QJ QeI Qac Qb9 Qaa QajH QaI QN Qaq Qas QG QEg Qb90 QaQ Qae Qbq QlH QaW QeQ QdX Qad Qbuc Qbqm QbqR QbjX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem YhEt origin input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ycb s bs tx msg fence first target ->YbZ s bs tx ->Yoo origin s bs tx msg ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\(Yb8 s en bs tx msg fence first/\Yoo origin en bs tx msg) /\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Marks Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target Pre Created)
(YdO s account bs tx Entry Ix))as(Phase&Block).
destruct(YgoS input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yb8 s after bs tx msg fence first).
{ apply(YeO s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgaU input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Rec:Yoo origin after bs tx msg).
{ exact(Yh6n origin input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))
(pinned_frame origin s account bs tx msg Entry Marks)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[refine(conj _(pinned_frame origin after x bs tx msg E Rec));exact(YeO s after x bs tx msg fence first Save(Ya4 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YhEu origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->Ycb y bs tx msg fence first target ->Yoo origin y bs tx msg ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->G z/\Yoo origin z bs tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Above Body Bound.
destruct(YhEt origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Marks Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_& (Save&Rec) &Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgVr en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yca y en bs tx msg fence first target Save Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof(Ygt3 head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above Query A K T Update)as Gf.
pose proof(YhEm en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia)After Older A K T(or_introl(Yca y en bs tx msg fence first target Save Position))Update)as Peers.
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin z Frame Gf)|].
exact(pinned_frame origin fin z bs tx msg Frame(Y57 origin en fin bs pl rows n bo arr tx log builder msg fence first(RM en Ge) (RM fin Gf)Peers(proj1(evaluate_invariants _ _ _ _ Update))Rec)).
Qed.
End Qbuh.
Module Qbui.
Import Qcz QdD.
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
Import QbUF QGo Qjp QIx Qbgq Qhe Qbgu Qbgz QhH QbZ8 QB3 QbMh Qxl Qwc Q9Q Qbgv Qbgw Qbgp Qb6 Qqz Qbgy Qbh0 Qbh1 QbNb QbTq QbTr QbTt QbUE QbTu QbZN QbUa QDN QbNG Qyq Qbgb Qty QiA Qar QY QT Qag Quw QUe Qfa Qcc QRq Qvl QayV QayU Qan Qr8 QaJ Qap QaF Qwo Qh2 QaD QgB Qaww QaU QAK QdE QQ Qa6 Qab Qai Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QN SiteTracker QG Qaz Qbv QdX Qad.
Import QaI Qbud QbhC Qbjv Qm5 Qbug QbqR Qbuh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YhEv origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->
(Ycb h bs tx msg fence first target \/YcL bs target) ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Yf9 h tx ->G h ->R h items ->Yoo origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->G t/\Yoo origin t bs tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YhEs origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx&Pins&Pre)En Body Bound.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(Ygof input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_&Rows&_) &_);exact Rows.
- destruct(Ygtn input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All
Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_&Rows&_);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDf y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdO x y bs tx eq_refl Ix)as Iy.
assert(Result:G z/\Yoo origin z bs tx msg/\
(Yao z bs pl rows n bo arr tx log builder msg fence first ->Yb8 y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(YgoU input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YhEu origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)
(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YhEo origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz(Ygp4 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz&Iz&Post).
refine(conj Gz(conj Iz _)).
intro Rt;refine(YeO h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(YeO x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qbui.
Module Qbuj.
Import QlU Qcz QdD.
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
Import QbUF QGo Qjp QIx Qbgq Qhe Qbgu Qbgz QhH QbZ8 QB3 Qxl Qwc Q9Q Qbgv Qbgw Qbgp Qb6 Qqz Qbgy Qbh0 Qbh1 QbNb QbTq QbTr QbTt QbUE QbTu QbZN QbUa QDN QbNG Qyq Qbgb Qty QiA Qar QY QT Qag Quw QUe Qfa Qcc QRq Qvl QayV QayU Qan Qr8 QaJ Qap QaF Qwo Qh2 QaD QgB Qaww QaU QAK QdE QQ Qa6 Qab Qai Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QN SiteTracker QG Qaz Qbv QdX Qad.
Import Qb8V Qee Qbui QbqS QbqR QbMh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem YhEw input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YdR s bs pl rows n bo arr tx log builder msg fence first ->YcB bs tx msg fence first s ev ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->Yf9 s tx ->w2n msg+176<=lo ->YJ9 s bs tx msg ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->Yoo s t bs tx msg/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(Yh6K 85(or_introl eq_refl)main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Ykk input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Yf9 h tx)by(exact(proj2(Ygw s h tx msg Eq)Marks)).
assert(Mode:Ycb h bs tx msg fence first target \/Qm5.YcL bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yca s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Created). }
pose proof(YhEv s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell(YhU s h bs target Eq Account)Ch Sep Mode PW(Yoi s h ws bs Eq Placed)Location Hm
HereG(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End)as(Gy&Pins).
exact(conj(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h y Gy)Pins).
Qed.
End Qbuj.
Module Qbuk.
Import QlU Qcz QdD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QoU QbT3 QgR Qwc QB0 QbNY Qar QT Qan Qxq QaJ QaF QaD QoT QQ QaK Qai Qcr QJ Qaa QN QG Qaz QdX.
Import QbTD Qyq Qt6 QgB Qyh Q8D QUe Qjh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import QbQE Qlw Qbqv Q9Q Q8Y Qbua Qbub QbjV QbMh Qb5 QY Qby QB3 Qce Qbuj Qbjf Qbjz Qbh7 QbZk QbZ0 Qee QZ Qap.
Theorem YhEx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+32<=w2n pl ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low Older Above Packet KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof(Ykk input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
destruct(YWJ start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(YuL s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
pose proof(proj1(proj2 Before))as(Warm&Fields).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
pose proof(proj1(proj2 Target))as Marks.
assert(Align:YhG s ev rec)by exact(conj(proj1 X)(ex_intro _ _(conj H32 Al))).
destruct(YhEw input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix) (proj1 Target ev E)Before KeyGap After O BA Low Older Marks Above Reads Key Layout Fetch Call)as((Post&Pins) &_).
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Safe:forall i,i=168 \/i=176 ->YKB ev(ev+n2w i)%w).
{ intros i I j J Eq;apply(f_equal w2n)in Eq;cbn[List.In]in J;rewrite !Off in Eq by lia;lia. }
assert(PlacedPost:G t/\Ya5 t ev rec).
{ destruct Position as[Pos|Pos].
- destruct(Ygtr input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
- destruct(YgtF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 168)%w
D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos
Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe _(or_introl eq_refl))ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia))as(Gt&Stack&_);exact(conj Gt Stack).
}
destruct PlacedPost as(Gt&Stack).
refine(Yh71 t ev rec bs pl rows n bo arr tx log builder msg fence first(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt)))Post Fr Lo Gap Stack _).
assert(Cells:forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj.
assert(Diff:(ev+n2w i)%w<>(rec+n2w 32)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Off,R32 in Eq by lia;lia).
destruct Position as[Pos|Pos].
- refine(proj2(YgW5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache(ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe i I)ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
- refine(proj2(Ygoy input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache(ev+n2w i)%w D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Pos Work PW Placed Loc Prefix Sep Rows Before Fetch Call(Safe i I)ltac:(rewrite Off by lia;lia)ltac:(rewrite Off by lia;lia) (conj _ Diff))).
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia.
}
unfold Ybg,Yaa;unfold Yj in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)),
(Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qbuk.
Module Qbul.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QoU QbT3 QgR Qwc QB0 QbNY Qar QT Qan Qxq QaJ QaF QaD QoT QQ QaK Qai Qcr QJ Qaa QN QG Qaz QdX.
Import QbTD Qyq Qt6 QgB Qyh Q8D QUe Qjh.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import QbQE Qlw Qbqv Q9Q Q8Y Qbua Qbub QbjV QbMh Qb5 QY Qby.
Theorem YhEy input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YA s ->lower<=clock(snd(evaluate(main,sys))) ->Yu5 start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->G s ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+32<=w2n pl ->YeA bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YtP bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time Funding Joint
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target
Layout.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
destruct(YWJ start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time Funding)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(YuL s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
pose proof(proj1(proj2 Before))as(Warm&Fields).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint)as Reads.
destruct(YhEk input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low
Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key(or_introl Slot)Ptr Cell Account
Work Prefix Sep Loc Rows Before Fetch Call Warm Fields Reads)as(Post&Pins).
destruct(Ygsx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low
Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key(or_introl Slot)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(Gt&Stack&_).
refine(Yh71 t ev rec bs pl rows n bo arr tx log builder msg fence first(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt)))Post Fr Lo Gap Stack _).
pose proof(YhEl input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec a b kb
D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key Layout Fetch Call)as Cells.
unfold Ybg,Yaa;unfold Yj in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)),
(Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qbul.
Module Qbum.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QoU QbmE QiM QgR QiE Qbqz QbuG QU FrameIterationWork Qba Qqf Qbx Qa1 Qfq Qcr Qr2 Qa8.
Import QbT3 Qlw Q8Y Qbqy QbSI Qar QY QT Qkd Qav Qan QaJ QaF Qaj Qqv QQ QaK Qa6 QbO Qbk Qab Qai QJ Qaa QN QG Qea QbK Qac QbuH QbuR QDN Qyq QaD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import QbVo Qqz QbuS Qbul Qwc Qyq Q8Y Q62 QbMh QbT3 QoT Qan QdX Qaz QUe.
Definition YhEz:list N:=[85;240;241;242;244;245;250;255].
Lemma sload_partition i:List.In i YhEY ->i<>84 ->List.In i YhEz.
Proof. unfold YhEY,YhEz;cbn[List.In];intros H Ne;assert(84<>i)by congruence;tauto. Qed.
Theorem YhF0 input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->lower<=edge ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->edge<clock x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YeA bs tx msg fence first x/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yef=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhEz head edge ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhEY head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low KeyGap Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)84)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(sload_partition _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Ygyg start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qav.Yae guestAst _ s0 D)as Base.
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx&Targets&kb&Early&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(Ypv bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)Yef=Some(ValWord kb))by(now rewrite(f_equal(@globals 64 _)Frame:globals a=globals x)).
destruct(YhEy input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low KeyGap Early Fetch Run(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)Ka ltac:(lia) (Ynu bs tx msg fence first x a Frame Targets)
(Yjj start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix&Warm).
split;intros;assumption.
Qed.
End Qbum.
Module Qbun.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh8 QoU QbmE QiM QgR QiE Qbqz QbuG QU FrameIterationWork Qba Qqf Qbx Qa1 Qfq Qcr Qr2 Qa8.
Import QbT3 Qlw Q8Y Qbqy QbSI Qar QY QT Qkd Qav Qan QaJ QaF Qaj Qqv QQ QaK Qa6 QbO Qbk Qab Qai QJ Qaa QN QG Qea QbK Qac QbuH QbuR QDN Qyq QaD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Import QbVo Qqz QbuS Qbuk Qbum Qwc Qyq Q8Y Q62 QbMh QbT3 QoT Qan QdX Qaz QUe.
Definition YhF1:list N:=[240;241;242;244;245;250;255].
Lemma YhF2 i:List.In i YhEz ->i<>85 ->List.In i YhF1.
Proof. unfold YhEz,YhF1;cbn[List.In];intros H Ne;assert(85<>i)by congruence;tauto. Qed.
Theorem YhF3 input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YE bs)+64<=w2n log ->lower<=edge ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->edge<clock x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YeA bs tx msg fence first x/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yef=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhF1 head edge ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhEz head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low Older Above Packet KeyGap Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)85)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(YhF2 _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Ygyg start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qav.Yae guestAst _ s0 D)as Base.
destruct Origin as(x&y&Pr&On&_&_&Frame&_&_&Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx&Targets&kb&Early&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(Ypv bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
assert(Ka:FLOOKUP(globals a)Yef=Some(ValWord kb))by(now rewrite(f_equal(@globals 64 _)Frame:globals a=globals x)).
destruct(YhEx input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb
D M Base U P Sys Path Hit Time Funding J SP Nib PL Before After O BA Low Older Above Packet KeyGap Early Fetch Run(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)Ka ltac:(lia) (Ynu bs tx msg fence first x a Frame Targets)
(Yjj start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout))as(Ix&Warm).
split;intros;assumption.
Qed.
End Qbun.
Module Qbuo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoU Qbqw QbmE QbVs Q6P QgR QbTI Qwc QbuH Q8Y Qqz Qyq QbVo Qbun Qdb Qar QT Qav QUe Qan Qba Qaj QaD QoT Qbx Qa1 QQ QaK Qbk Qai QJ QN QG QdX.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Definition YhF4:list N:=[240;241;242;244;245;250].
Lemma YhF5 i:List.In i YhF1 ->i<>255 ->List.In i YhF4.
Proof. unfold YhF1,YhF4;cbn[List.In];intros H Ne;assert(255<>i)by congruence;tauto. Qed.
Theorem YhF6 input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->lo=w2n packet+96 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
(forall y,Qbx.driver_prefix head y ->Yam Yap y=true ->edge<=clock y ->YbS start y) ->lower<=edge ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yra head edge ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->edge<clock x ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\
YeA bs tx msg fence first x/\YfB x bs pl rows n bo arr tx log buf address msg fence first lo/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)Yef=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhF4 head edge ->YhEJ bs pl rows n bo arr tx log builder msg fence first YhF1 head edge.
Proof.
intros D start main builder Sys Path U P Time Before After SP Nib PL O BA Low L0 FP FB Bank Le Prior Credit Snap(Clean&Dispatch).
split;[exact Clean|].
intros a b op Hit Fetch Run End Origin Read Mem I.
destruct(N.eq_dec(w2n op)255)as[Code|Other].
2:{ exact(Dispatch a b op Hit Fetch Run End Origin Read Mem(YhF5 _ I Other)). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Ygyg start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first lo
Le(N.eq_le_incl _ _(eq_sym End))Origin Prior Credit)as Funding.
pose proof(Qav.Yae guestAst _ s0 D)as Base.
destruct Origin as(x&y&Pr&On&Step&Next&Frame&Exit&Tick&Strict).
destruct(Snap x Pr On ltac:(lia))as(Gx&Targets&Logs&kb&Early&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
pose proof(Ypv bs pl rows n bo arr tx log builder msg fence first(dec_clock x)a Frame(proj2(proj2(Prior x Pr On ltac:(lia)))))as J.
destruct(Bank y(Qbx.prefix_next head x y Pr On Step)Next ltac:(lia))as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x a Frame Gx)as Ga.
destruct(Yh72 cell dir floor packet stop input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Sys Path Hit Time Funding ltac:(lia)Fetch Run After Before J(proj1(proj2 Ga))
(Ynu bs tx msg fence first x a Frame Targets)
(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo x a Frame Logs)
(Yjj start x a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)L0 PL O BA Low SP Nib FP FB Ga(ex_intro _ ev(ex_intro _ rec(Yqw y b ev rec Exit St))))as(Ix&Warm).
split;intros;assumption.
Qed.
End Qbuo.
Module Qbup.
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
Import QbAA QOd QG1 QY QT QU QzS QAT QZ QfQ QQ QbO QwS Qby QeN Qkk QoS Qad.
Open Scope N_scope.
Theorem YhF7 {F}(entry finish:state 64 F)root stack ev rec tail bs tx msg fence first key val v:nested_frames root stack((ev,rec)::tail) ->mapped entry ->Yuh entry ev rec tail ->Ycr entry bs tx msg fence first((ev,rec)::tail) ->Ya entry(strlit "t")(Yaa(memory entry)ev 136) ->Ya entry(strlit "key")key ->FLOOKUP(locals entry)(strlit "value")=Some(Val val) ->evaluate(Yi guestFn_htab_set,entry)=(Some(panSem.Return v),finish) ->Ycr finish bs tx msg fence first((ev,rec)::tail) /\Yuh finish ev rec tail.
Proof.
intros N Me(Pk&Tf' &Sep)Cq Tl K V Set_.
pose proof Pk as(tab&keys&nodes&ord&cap&size&stride&Q136&Re&Order&_).
pose proof(YfAe entry ev tail tab keys nodes ord cap size stride Sep Q136 Re)as Sp'.
assert(T:Ya entry(strlit "t")tab).
{ unfold Yaa in Tl;change(memory entry(ev+n2w 136)%w)with(Yj entry ev 136)in Tl;rewrite Q136 in Tl;exact Tl. }
destruct(ready_heap entry tab keys nodes ord cap size stride Re)as(hp&Hp&_).
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
assert(Keep:forall x,w2n ev+88<=w2n x ->memory finish x=memory entry x).
{ intros x A;apply(Yf7n entry finish tab keys nodes ord key x cap size stride val v Re Me T K V Set_);
[change(w2n Yz)with scratchStart;lia|unfold YFl,Yth;repeat split;right;lia]. }
split;[|split;[|split]].
- destruct Cq as(owns&Rt&Res).
destruct(YfAY entry finish bs tx msg fence first owns ev tab keys nodes ord cap size stride key val v Rt Fe Q136 Re Order(Res ev rec(or_introl eq_refl))Me T K V Set_)as(Rt' &Act).
eexists;split;[exact Rt'|].
intros q r'[E|I]b len Seg;[injection E as E1 E2;subst q r';exact(Act b len Seg)|].
destruct(YlG _ _ _ _ _ N q r' I)as(Above&Fq).
pose proof(YeM entry q r'(Tf' q r' I))as(tq&ok&on&oo&oc&sz&st&Pq&_&Oq&_&Rq104&_).
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Fq as(_&Rq&_);change scratchEnd with 2965299200 in Rq.
assert(Rs:Yev entry q b len).
{ apply(YBY entry finish q tq b len Pq).
- apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I2;apply Keep;rewrite Yq by(cbn in I2;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I2;intuition lia.
- exact Seg. }
destruct(Res q r'(or_intror I)b len Rs)as(O&A);split;[left;exact O|exact A].
- exact(YfAQ entry finish ev rec key val v Pk Me Fe Tl K V Set_).
- exact(YfAZ entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v hp N Tf' Hp Re Order Me T K V Sp' Set_).
- intros addr st A S H.
unfold Yj in A;rewrite Keep in A by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
unfold Yj in Q136;rewrite Q136 in A;injection A as<-.
destruct(Yf7m entry finish tab keys nodes ord key cap size stride val v Re Me T K V Set_)as(Rf&_).
destruct(YfAc finish tab keys nodes ord cap size stride Rf)as(S8&Sb).
rewrite S8 in S;injection S as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
subst st.
exact(YfAa entry finish root stack ev rec tail tab keys nodes ord cap size stride key val v N Tf' Re Order Me T K V Sp' Set_).
Qed.
End Qbup.
Module Qbuq.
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
Import SourceSemantics Parameters.
Import Qbup QY QT QU QzS QAT Qrk Qb0 QZ QbD Qap QaF Qqv Qsi QQ QbO Qbk Qby QN Qad.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Definition frame_keys:=map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
 
Lemma YhF8 {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->(w2n addr+8<=w2n rec+104 \/w2n ev<=w2n addr) ->memory t addr=memory s addr) ->Yaz s ev rec ->Yaz t ev rec.
Proof.
intros(Lo&Roof&_)Gap Gk Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybh in*;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia));rewrite !Gk by(cbn;tauto);exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite !Gk by(cbn;tauto);split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off).
{ intros off Small;apply Mem;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Yaa in*.
change(YYL(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.
Theorem YhF9 {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first key val v:nested_frames root stack((ev,rec)::tail) ->mapped s ->rj_inv o ev rec tail l bs tx msg fence first s ->Ya s(strlit "t")(Yaa(memory s)ev 136) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val val) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return v),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N M((Ex&Pk&Place&L) &C&Obs)Tl K V Run.
destruct(YhF7 s t root stack ev rec tail bs tx msg fence first key val v N M Pk C Tl K V Run)as(Ct&Pt).
pose proof(proj1 Pk)as(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&Rec&_).
assert(T:Ya s(strlit "t")tab).
{ unfold Yaa in Tl;change(memory s(ev+n2w 136)%w)with(Yj s ev 136)in Tl;rewrite Pub in Tl;exact Tl. }
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Ex))as(ev' &rec' &A&B&_&H&_).
pose proof(proj1(proj2(proj1 Ex)))as Cur;rewrite Cur in B;injection B as<-;exact H. }
assert(Keep:forall p,w2n rec<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory s p).
{ intros p High Band;apply(Yf7n s t tab ok on oo key p oc size stride val v R M T K V Run).
- change(w2n Yz)with scratchStart;lia.
- destruct Order as(Floor&O&N1&Kt&Tab);unfold YFl,Yth;lia. }
assert(Hi:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split;[exact Ct|]].
- split;[exact(YhF8 s t ev rec Fr Gap(YWB s t _(proj1 M)Run)Keep Ex)|].
split;[exact Pt|split;[intros base cap;rewrite !Hi by lia;exact(Place base cap)|now rewrite Hi by lia]].
- intros p H;rewrite<-(Obs p H);apply Keep.
all:destruct H as([(i&Small& ->)|Above] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia);lia|lia].
Qed.
End Qbuq.
Module Qbur.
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
Import QbYS Qbuq QDc Qd0 QY QT Qcc QaF Qqv QAK QQ Qiw QbO Qab Qbl Qao QJ Qby QN SiteTracker QcY QhO Qam.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YhFA {F}(o h x t:state 64 F)root stack ev rec tail l bs tx msg fence first site args body ls rt ret:mapped h ->YF h ev ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M Ev N J At Here(vs&Args&Look&Tick)Run.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj2(proj1 J))))as(tab&ok&on&oo&oc&size&stride&Slot&_).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
refine(YhF9 y t o root stack ev rec tail l bs tx msg fence first key(Word val)ret N Mu(YUg o x y root stack ev rec tail l bs tx msg fence first N eq_refl eq_refl eq_refl J)_ K V Run).
unfold Yaa;change(memory y(ev+n2w 136)%w)with(Yj x ev 136);rewrite Slot;exact T.
Qed.
End Qbur.
Module Qbus.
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
Import Qjt QbYS Qbra QDc QbZ3 QbYO QbXf Qb83 QbhZ QbhV QbhX Qee QHf Qbha Qyq Qty Qar QY QT Qa2 Qan QaJ QZ QfQ QaF QbK QaU QQ Qa6 QbO Qab Qai Qao QJ Qac Qby Qaa QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YhFB input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yl h=Yl s ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Yad h ev ->Yad t ev.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh8Q input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgV7 input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Ygpi input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgU7 s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
assert(GL:call_global_check(strlit "frame_mem_ptr")(preserves_key(strlit "frame_mem_ptr")22)opcode=true)by(vm_compute;reflexivity).
pose proof(YbI _ _(Ybx(strlit "frame_mem_ptr")22)_ GL h t r(proj1(path_mapped _ _ _ _ M Hit))Run)as Keep.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Cells:forall off,List.In off[24;32;40] ->Yj t ev off=Yj h ev off).
{ intros off I.
assert(Small:off<=40)by(cbn in I;intuition lia).
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(Ygpo h t ev r lower(ev+n2w off)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i J E;apply(f_equal w2n)in E;cbn in I,J;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w off)%w ltac:(lia)). }
unfold Yad,Yaa;unfold Yj in Cells.
rewrite Keep,(Cells 24 ltac:(cbn;auto)),(Cells 32 ltac:(cbn;auto)),(Cells 40 ltac:(cbn;auto));auto.
Qed.
End Qbus.
Module Qbut.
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
Import QDl QT QU Qkd Qe5 QaJ QbK QaU QbET Qqv QQ QbO Qbk QaE QJ Qac Qil QN QGf QbEw Qat.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YhFC {F} main(start a out:state 64 F)root stack ev rec tail l bs tx msg fence first:reached main start YA a ->eval a Yaq=Some(ValWord(n2w 255)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
(forall h y r,reached main start(Yi(YuI 255))h ->Yl h=Yl a ->evaluate(Yi(YuI 255),h)=(r,y) ->Yaf r ->rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) ->evaluate(YA,a)=(None,out) ->rj_inv a ev rec tail l bs tx msg fence first out/\Yad out ev.
Proof.
intros Site Fetch M N Body Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
set(P:=fun z:state 64 F=>rj_inv a ev rec tail l bs tx msg fence first z/\Yad z ev).
assert(Pcl:forall x y,Yl y=Yl x ->P x ->P y).
{ intros x y SF(I&B);split;[exact(Yjq x y a root stack ev rec tail l bs tx msg fence first N SF I)|].
change(Yad(Yl y)ev);rewrite SF;exact B. }
set(en_d:=YaZ a(n2w 255)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 255)).
{ unfold Ya,en_d,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Post:forall h y r,reached main start(Yi(YuI 255))h ->Yl h=Yl a ->evaluate(Yi(YuI 255),h)=(r,y) ->Yaf r ->P y).
{ intros h y o V Eq B G.
destruct(Body h y o V Eq B G)as((X&C&Obs) &Buf).
split;[split;[exact X|split;[exact C|]]|exact Buf].
intros addr H;rewrite(Obs addr H);exact(f_equal(fun x=>memory x addr)Eq). }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en_d z 255 _ _ ret(YUp 255(or_intror(or_introl eq_refl)))(YUo 255(or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en_d z 255 _ _ exn(YUp 255(or_intror(or_introl eq_refl)))(YUo 255(or_intror(or_introl eq_refl)))(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)). }
destruct(YaL YI YA a)as(kk&W).
destruct(Yha a out _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&HH&_)]).
- exact(Pcl z(set_locals(locals a)z)eq_refl(Transfer z _ Run Logic.I)).
- lazymatch type of Handler with evaluate(_,?st)=_=>set(u:=st)in*end.
destruct(Pcl z u eq_refl(Transfer z _ Run eq_refl))as((Xu&Cu&Ou) &Bu).
assert(Mu:mapped u)by exact(YQ _ en_d _ _ Run M).
assert(Er:FLOOKUP(locals u)(strlit "err")=Some exn).
{ unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split;[exact(YfZL a u out root stack ev rec tail l bs tx msg fence first exn Mu N Xu Cu Ou Er Handler)|].
destruct(Yhz u out exn(proj1 Mu)Er Handler)as(err&ls&z' &v& -> &Arg&Exc&End).
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
change(Yad(Yl out)ev);rewrite End.
exact(YdeO(set_locals ls(dec_clock u))z' ev rec err v Mu Emu Evu Curu Fe Gap Arg Exc Bu).
Qed.
End Qbut.
Module Qbuu.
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
Import Qei Qbe QhN QDc QiA QJb QT Qkd QZ QbU QaU QUH QJc Qqv QpQ Q1L QQ QbS QVG QbO Qab Q4s QdT Qao QJ Qac Qah Qkx QhC QN QbEw SiteTracker Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YhFD {F}(h t o:state 64 F)root stack ev rec tail l bs tx msg fence first r lower:mapped h ->nested_frames root stack((ev,rec)::tail) ->
(forall site f args x body ls rt v z,List.In f YMx ->lreach opcode h site x ->YN site f args ->rj_inv o ev rec tail l bs tx msg fence first x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->rj_inv o ev rec tail l bs tx msg fence first z) ->rj_inv o ev rec tail l bs tx msg fence first h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Write J Run Good Time.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y E D B;exact(YUg o x y root stack ev rec tail l bs tx msg fence first N E D B)).
refine(YEt opcode h Q YOC YCN M(fun x y _=>Transfer x y)_ _ destruct_checked r t J Run _).
- intros q Check x r0 z At Ix Body Flow.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Bt&_).
apply orb_true_iff in Check as[Check|Sq].
+assert(Read:YlJ(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qah.YlJ Qac.YlJ];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf7 _ NoCalls q Read x z r0(Yc2 _ _ _ _(proj1 M)At)Body)as Eq.
exact(Transfer x z Eq D Bt Ix).
+destruct q;try discriminate Sq.
refine(Yfb9 x z o root stack ev rec tail l bs tx msg fence first _ _ _ _ N Ix Body Flow).
unfold Yvv in*;destruct(frame_offset _)as[off|]eqn:E in Sq;[rewrite E|discriminate Sq].
apply andb_true_iff in Sq as[One Two];apply andb_true_iff;split;[apply orb_true_iff;right;exact One|exact Two].
- intros site f args Check Here x p ls rt r0 z L Ix Enter Body Fl.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct Enter as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbV 8 f Read vs p ls rt Lk(set_locals ls(dec_clock x))z r0(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Bt&_);exact(Transfer x z Eq D Bt Ix).
+assert(K:YcH f=true \/f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund").
{ apply Ymj in Gas;destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left|left|left|right;right|right;left];vm_compute;reflexivity. }
destruct K as[Se|[->| ->]].
*destruct Ix as(Lx&Cx&Ox).
destruct(YfIt opcode h root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Ykf opcode h o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)).
*exact(YfZl opcode h o root stack ev rec tail l bs tx msg fence first(strlit "charge_state_gas")_ _ _ YbNz M N charge_lookup(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw YfZe site args Here x p ls rt r0 z At Ix Enter Body Fl).
*exact(YfZl opcode h o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N YfZd(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw YfZf site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Mask;subst f.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
pose proof Enter as(vs&A&Lookup&_).
assert(Fn:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as Eb;subst p.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1(proj1(proj1 Ix)))).
pose proof(YdFi(set_locals ls(dec_clock x))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwL(set_locals ls(dec_clock x))z ev _(proj1 Mx)Ev Roof Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
pose proof(Yjq x(set_locals ls(dec_clock x))o root stack ev rec tail l bs tx msg fence first N eq_refl Ix)as(Lx&Cx&Ox).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfYe(set_locals ls(dec_clock x))z o root stack ev rec tail l bs tx msg fence first N Gl D B0 ltac:(intros addr[X|[X|(j&Offset& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in Offset;intuition lia);cbn in Offset;intuition lia])Lx Cx Ox)as(Lz&Cz&Oz).
assert(Iz:rj_inv o ev rec tail l bs tx msg fence first z)by exact(conj Lz(conj Cz Oz)).
exact Iz.
+apply Ymj in W.
pose proof((proj1(List.forallb_forall _ _))YgRY f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet Enter Body Fl)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here Enter)as Into.
pose proof(Ya6 _ _ _ _ _ _ _ _ Into Run Body)as Bound.
exact(Write site f args x p ls rt v z W L Here Ix Enter Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End Qbuu.
Module Qbuv.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QbH Qa2 Qax QRg QFy Qdk Qco QbL QQ Qfl QfE Qg2 QJ QaS Qcn QJe QN.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Import ListNotations.
Definition YhFE:=Yde5++map strlit["u256_is_zero";"acct_is_empty";"u256_lt";"u256_sub";"acct_copy";"u256_add";"htab_item";"htab_del";"jdel";"destroy_storage";"jset";"set_account";"destroy_account";"modify_state_commit"].
Definition YhFF:=Eval vm_compute in fold_left Yqn YhFE Yde3.
Definition YhFG(p:prog 64):=arena_check YhFF p&&forallb(fun k=>call_global_check k(enabled(YFr k))p)
(map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) &&YjY[]p&&Yhm p&&excludes_site Yl1 Ymb p.
Lemma YfrJ f:List.In f(map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->match FLOOKUP Yh f with Some(_, (p,_))=>YhFG p|None=>false end=true.
Proof. intros[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. Qed.
Theorem YhFH {F}(x z:state 64 F)f args body ls rt v sp:mapped x ->List.In f(map strlit["warm_address";"is_account_alive";"get_account";"move_ether"]) ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YlP sp(globals x) ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) /\
(forall low,YaJ low(globals x) ->YaJ low(globals z)).
Proof.
intros M Name(vs&A&L&_)Run Sp.
pose proof(YfrJ f Name)as Check.
unfold lookup_code in L;rewrite(proj1 M)in L.
destruct(FLOOKUP Yh f)as[[params[b sh]]|];[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold YhFG in Check;repeat rewrite andb_true_iff in Check.
destruct Check as((((C&G) &H) &W) &E).
set(y:=set_locals ls(dec_clock x))in*.
split.
- intros key In.
destruct(in_app_or(map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"]) [strlit "scratch_ptr"]key In)as[I|[<-|[]]].
+rewrite forallb_forall in G.
exact(YbI _ _(@YmU F _)_(G key I)y z _(proj1 M)Run).
+pose proof(YoE Yqn(@YsC(YlP sp)F) (@YCP(YlP sp)(YUm sp)F)YhFE Yde3(Yde4 sp))as Env.
transitivity(Some(ValWord sp));[exact(YpQ _(YUm sp)_ Env _ C y z _ M Sp Run Logic.I)|symmetry;exact Sp].
- intros low Init;exact(Yhw _ y z low v(proj1 M)H W E Init Run).
Qed.
End Qbuv.
Module Qbuw.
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
Import Qjh Qhe QHV QbqP Qee QbYf QCu QbhO QT QU Qan QgB QbS Qai QJ Qah Qaa Qbh QaI QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhFI input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yi guestFn_get_account in
let Tables:=fun u:S=>Yao u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YrT s t bs tx msg fence first.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\YrT s u bs tx msg fence first).
refine(proj2(YMa input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj(proj1 I) (YvM s s bs tx msg fence first eq_refl))_ _ _ _ Call)).
- intros u w Frame(L&Read).
exact(conj(proj1(Yh6D bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(Yqg s u w _ _ _ _ _ Read(YvM u w _ _ _ _ _ Frame))).
- intros u((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live&Read)F.
pose proof(YIn u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
exact(conj Post(Yqg s u w _ _ _ _ _ Read(Yxy u w _ _ _ _ _ hp next F))).
- intros en last rv At Fr Ad(L&Read)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Yis s en bs pl rows n bo arr tx log builder msg fence first I(f_equal(@Yy _)Fr)(f_equal(@memaddrs 64 _)Fr)(f_equal(@be 64 _)Fr))as(_&Cache&Ix).
assert(Step:YrT en last bs tx msg fence first).
{ destruct Key as[Key|Created].
+assert(Mode:Yd6 en bs tx key).
{ destruct Key as[Low|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first key(conj L(conj Cache Ix))Low)|now left]. }
destruct(Yf5 en bs tx key Ix Mode)as(Tx&Bl).
exact(YgUW input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L).
+destruct(Ylf en bs tx msg fence first key(Yca s en _ _ _ _ _ _(fun X V=>proj1(YvM s en bs tx msg fence first Fr X V))Created)Ix)as(Tx&Bl).
exact(YgpR input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L). }
exact(conj(proj1(Step _ L)) (Yqg s en last _ _ _ _ _ Read Step)).
Qed.
End Qbuw.
Module Qbux.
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
Import Qjh Qjt QbXn QbhT QCd QbhM QbXe Qbuw QbYs QHV QbhU Qee QbYr QbYw QCu QbYx Qb6 QiA QT QU QuJ Qav Qan QaJ QZ Qaj Qm5 QgB QQ QbS Qa6 QbO Qn5 Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Lemma YhFJ input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->reached main start YA o ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,w2n rec<=w2n p ->scratchStart<=w2n p/\w2n rec<=w2n p/\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YST q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(YA,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YyM boot o lower M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
pose proof Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaN _ _ _ N)as(((Pf&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(proj2(proj2 Exec))as R.
destruct R as(e&r&_&R&_&Lo&_).
pose proof(proj1(proj2(proj1 Exec)))as Cur;rewrite Cur in R;injection R as<-.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgRi input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
Definition YhFK:=List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"].
Theorem YhFL input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f YhFK ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n rec<=w2n p ->memory z p=memory x p/\YrT x z bs tx msg fence first.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal.
destruct(YaN _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YhFJ input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|[]]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUn y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
split;[exact(Keep addr High)|].
exact(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)
(YgUv y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)).
- destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Yf5 y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
split.
2:{ exact(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)
(YgUu input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))). }
exact(YgUp y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yis x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
split.
2:{ exact(Yqg x c z _ _ _ _ _(YvM x c _ _ _ _ _ eq_refl)
(YhFI input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v
D(Yn _ _ _ _ _ _ Visit Into)U P Tc eq_refl(YgW x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)Floor Call Bound)). }
exact(Ygpa input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Tc key(YgW x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj(Keep addr High Safe)(proj2 Cov)).
Qed.
End Qbux.
