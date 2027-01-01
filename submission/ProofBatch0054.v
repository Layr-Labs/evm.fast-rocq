From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0046 ProofBatch0040 ProofBatch0037 ProofBatch0011 ProofBatch0003 ProofBatch0002 ProofBatch0012 ProofBatch0006 ProofBatch0039 ProofBatch0038 ProofBatch0021 ProofBatch0029 ProofBatch0023 ProofBatch0036 ProofBatch0044 ProofBatch0034 ProofBatch0047 ProofBatch0024 ProofBatch0013 ProofBatch0049 ProofBatch0053 ProofBatch0032 ProofBatch0001 ProofBatch0026 ProofBatch0004 ProofBatch0008 ProofBatch0028 ProofBatch0014 ProofBatch0018 ProofBatch0005 ProofBatch0009 ProofBatch0030 ProofBatch0025 ProofBatch0031 ProofBatch0033 ProofBatch0035 ProofBatch0052 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0022 ProofBatch0020 ProofBatch0051 ProofBatch0010 ProofBatch0045 ProofBatch0019 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.
Module QaZH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qd4 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QaNo QjC QmQ.
Theorem YcxQ {F}(s t:state 64 F)cap bs tab(owns:word 64->N->Prop):Yzf s cap bs tab owns ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s -> (forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n cap -> (forall base bytes,owns base bytes ->YU base bytes b n) ->forall a,YC b n a ->memory t a=memory s a) ->Yzf t cap bs tab owns.
Proof.
intros(Bs& (D&S) &Floor&Gap&Fit&Outside&Rows)Gl Dom Byte Keep.
assert(BLo:88<=w2n bs)by(assert(88<=w2n YG)by(vm_compute;discriminate);lia).
split;[rewrite Gl;exact Bs|split;[split;[rewrite Dom;exact D|unfold Yl in*;rewrite<-S;apply(Keep bs 80 BLo ltac:(lia)ltac:(lia)Outside);unfold YC;rewrite Yo by(pose proof(w2n_lt cap);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Rows as[Empty|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
- left;pose proof Empty as(ks&ns&ord&half&_&_&_&_&_&_&_&_&Sep).
apply(YPH s t cap cap tab _ _ _ Empty(N.le_refl _)Dom);intros i I;unfold Yl;apply(Keep tab 88 ltac:(lia)ltac:(lia)Fit(fun base bytes Own=>proj1(Sep base bytes Own)));unfold YC;rewrite Yo by(pose proof(w2n_lt cap);lia);lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(YbmJ s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Range)Ak eq_refl ltac:(unfold Ylj;lia)Dom Byte).
pose proof Ready as((Lay&_) &_);pose proof Lay as((NF&NE&_) &KF&KE&_).
intros b n a Member Cell;apply(Keep b n);try exact Cell.
+destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+exact(table_segments_fit s tab ks ns ord pos 20 24(2*half)cap Lay End b n Member).
+intros base bytes Own;destruct(Sep base bytes Own)as(HT&HK&HN&HO);destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
End QaZH.
Module QaZI.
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
Import QN QT QJ QQ Qad Qae QaT QaL Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaX.
Import SourceSemantics.
Local Opaque guestAst.
Import Qmu QO3 Qaa QZ QaZG QaZF QaZH Qc7.
Theorem YcxR {F}(s t:state 64 F)hp bo arr idx bs tab(owns:word 64->N->Prop)len rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")len ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yao s bo 56 arr ->Yao s bo 64 idx ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n hp ->w2n idx<8 ->owns bo 72 ->owns arr 128 ->Yzf s hp bs tab owns ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->exists next,Yn t next/\w2n hp+w2n len+8<=w2n next<=w2n Yy/\ globals t=globals s|+(strlit "heap_ptr",ValWord next) /\Yao t bo 64(idx+n2w 1)%w/\ Yao t bo 56 arr/\Yzf t next bs tab owns.
Proof.
intros M H Hi Len Bo A K Sp Fit Ix Out Arr Rows Run.
destruct(YcxL s t hp len rv M H Hi Len Run)as(pub&fin&next&Publish&Mt&Gt&Gp&Dom&Byte&Blob&Nn&Room&Limit&Keep).
assert(Fields:forall off w,off+8<=72 ->Yao s bo off w ->Yao pub bo off w).
{ intros off w Inside(D&W);split;[rewrite Dom;exact D|unfold Yl;rewrite Keep;[exact W|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]. }
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply Yo;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yo;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(YcxP pub fin bo arr idx hp len rv Bp(Fields 56 arr ltac:(lia)A)(Fields 64 idx ltac:(lia)K)Blob Nn Ne Publish)as(G&Count&Mem).
assert(Gl:globals t=globals s|+(strlit "heap_ptr",ValWord next))by(now rewrite Gt,G,Gp).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Prior:forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a).
{ intros a Low X Y Z;rewrite Mt,Mem by assumption;exact(Keep a Low). }
exists next;split;[unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Gl|split]]].
- split;[rewrite D;exact(proj1 K)|unfold Yl;rewrite Mt;exact Count].
- split.
+split;[rewrite D;exact(proj1 A)|unfold Yl;rewrite Prior;[exact(proj2 A)|rewrite Off by lia;lia|exact Ne| |]].
all:intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
+apply(YcuM t hp next bs tab owns);[|lia].
apply(YcxQ s t hp bs tab owns Rows ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)D B).
intros b n _ _ Stop Apart a[Lo End].
destruct(Apart bo 72 Out)as[O|O];destruct(Apart arr 128 Arr)as[Away|Away];apply Prior;try lia;intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
Qed.
End QaZI.
Module QaZJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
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
Import QaM QvB QG Qah QkC.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import QY Qae Qad.
Import alignment.
Import panLang.
Import QaCn QhS QbL.
Import SourceSemantics.
Import Qc7 QaH Qai.
Import QcX Qhp Qag.
Local Opaque guestAst Yi.
Import QlU QMA Q46 QhG Qcv Qdh.
Theorem YcxS input ctxt s0 k sys en t base limit bs tab lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->Yn en base ->w2n base<=w2n Yy ->w2n limit<=w2n base ->YF4 en limit bs tab ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop,Yn t stop/\w2n base<=w2n stop<=w2n Yy/\YF4 t limit bs tab.
Proof.
intros D start Sys Site Hp Hi Within L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Ce.
destruct(YcvV input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
destruct(Yh2 after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yctj en t limit bs tab L);[|exact Dom|exact Byte|].
- exact(Yap _ _(proj1 Qdh.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- intros a Above Below;apply(YkG en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi ltac:(lia)Nib);try assumption;lia.
Qed.
End QaZJ.
Module QaZK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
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
Import QaM QvB QG Qah QkC.
Import QN QJ Qaf ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import QY Qae Qad.
Import alignment.
Import panLang.
Import QaCn QhS QbL.
Import SourceSemantics.
Import Qc7 QaH Qai.
Import QcX Qhp Qag.
Local Opaque guestAst Yi.
Import QlU QMA Q46 Q39 QhG Qcv Qdh Qyo.
Theorem YcxT input ctxt s0 k sys en t base bs tab lower rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->Yn en base ->w2n base<=w2n Yy ->YF4 en base bs tab ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists stop,Yn t stop/\w2n base<=w2n stop<=w2n Yy/\YF4 t stop bs tab/\ FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as Ce.
destruct(YcvV input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YkG en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(Yh2 after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(Yctk t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Yctj en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yap _ _(proj1 Qdh.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yap _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
Qed.
End QaZK.
Module QaZL.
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
Import QY QcX QaX QDM Qag Qyk Qai Qj9 Qu6 QMA Qah Qaf QaV.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import Qmu Q9U QaNl QO3 QaNo QaZK QaYL QHK Qa7 Qag QnX QaYd.
Definition YcxU(checked:bool):=if checked then Yh guestFn_process_checked_system_transaction else Yh guestFn_process_unchecked_system_transaction.
Theorem YcxV(checked:bool)input ctxt s0 k sys st t key rv lower cap hp bs tab owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YcxU checked)sys ->reached(YcxU checked)sys block_lookup_tail st ->Ya sys(strlit "target")key ->Ya st(strlit "addr")key ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yzf st cap bs tab owns ->w2n cap+24<=w2n hp ->Yn st hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->exists stop,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Yzf t stop bs tab owns/\ FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals st)(strlit "ts") /\ forall a,w2n cap<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Site)as Ms.
destruct(Yqn block_lookup_tail st st t key rv(reached_root _ _) (proj1 Ms)Key Run)as[Frame|(en&fin&before&last&v&At&Frame&KeyE&Mark&Next&_&After&End&Exit)].
- exists hp;split;[change(Yn(Yj t)hp);rewrite Frame;exact Hp|split;[lia|split]].
+change(Yzf(Yj t)hp bs tab owns);rewrite Frame;exact(YcuM st cap hp bs tab owns Rows ltac:(lia)).
+split;[change(FLOOKUP(globals(Yj t))(strlit "ts")=FLOOKUP(globals(Yj st))(strlit "ts"));rewrite Frame;reflexivity|intros a _ _;change(memory(Yj t)a=memory(Yj st)a);rewrite Frame;reflexivity].
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact Ms).
assert(Re:Yzf en cap bs tab owns)by(change(Yzf(Yj en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs&Slot&Low&Gap&Fit&_).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(YcvZ input ctxt s0 k sys key D Root Target)|exact(Ycup input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner&Bo&Older).
pose proof(reached_trans _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")Ydx(YcxU checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj1 QnX.block_pointer_after_init)_ _ _ _(YJ _ _(proj1 M)_ _ Root)C MarkSite)),Bo in Bs;injection Bs as<-.
destruct(YcTq en fin hp owner tab key v owns Me(YcuM en cap hp owner tab owns Re ltac:(lia))He Al Hi Bounds KeyE(YcTj en hp tab key ltac:(lia)ltac:(lia))Mark)as(markhp&Hm&Am&Span&Rm).
pose proof(proj1(YcuL en fin cap owner tab hp v Me(YcTp _ _ _ _ _ Re)He Hi Room Mark))as KeepMark.
assert(Rb:Yzf before markhp owner tab owns)by(change(Yzf(Yj before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:Yn before markhp)by(change(Yn(Yj before)markhp);rewrite Next;exact Hm).
pose proof(YaP _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(Ycvb input ctxt s0 k sys before last markhp owner tab lower rv D Root(reached_trans _ _ _ _ _ _ Site After)Hb(proj2 Span) (YcTp _ _ _ _ _ Rb)U P End ltac:(lia))|exact(YcxT input ctxt s0 k sys before last markhp owner tab lower rv D Root(reached_trans _ _ _ _ _ _ Site After)Hb(proj2 Span) (YcTp _ _ _ _ _ Rb)U P End ltac:(lia))]):exists stop,Yn last stop/\ w2n markhp<=w2n stop<=w2n Yy/\YF4 last stop owner tab/\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop&H&Lim&L&Ts&Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom&_&Byte&_).
assert(Rl:Yzf last markhp owner tab owns)by(apply(YcTv before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
exists stop;split;[change(Yn(Yj t)stop);rewrite Exit;exact H|split;[lia|split]].
+change(Yzf(Yj t)stop owner tab owns);rewrite Exit;exact(YcuM last markhp stop owner tab owns Rl(proj1 Lim)).
+split.
*change(FLOOKUP(globals(Yj t))(strlit "ts")=FLOOKUP(globals(Yj st))(strlit "ts"));rewrite Exit,<-Frame.
change(FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Ts.
change(FLOOKUP(globals(Yj before))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Next.
exact(Yap(strlit "ts")setter_member(proj1(YcRS _(or_introl eq_refl))) (Yh guestFn_record_pre_state_read,en)(proj1 Me) (proj2(YcRS _(or_introl eq_refl)))_ _ Mark).
*intros a Lo Top;change(memory(Yj t)a=memory(Yj st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by lia;change(memory(Yj before)a=memory en a);rewrite Next;exact(KeepMark a Lo Top).
Qed.
End QaZL.
Module Qhi.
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
Import QN QT QU Qbb Qax Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QU QaZF Q7r QJ.
Local Abbreviation append_body:=(Yh guestFn_requests_append).
Definition YL8 buf bo arr b n:=YcuI buf b n \/ (b=bo/\n=72) \/ (b=arr/\n=128).
Lemma YcxW {F}(s t:state 64 F)rv:evaluate(append_body,s)=(Some(panSem.Return rv),t) ->exists n,Ya s(strlit "n")n.
Proof.
intro Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&_).
change(extra.OPT_MMAP(eval s)[YcxH]=Some vs)in Args.
cbn[extra.OPT_MMAP YcxH loc eval]in Args.
destruct(FLOOKUP(locals s)(strlit "n"))as[[[n]| |]|]eqn:N in Args;try discriminate Args;exists n;exact N.
Qed.
End Qhi.
Module QaZM.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qbp Qac Qhf QaJ QbY QeV QiI QhF Qb8 Qjd QeB Qid Qjg Qix Qjj.
Theorem YcxX input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b hdr bo arr,reached QG.entry_call start YaO b/\reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\YJL b hdr bo/\w2n bo+88<=w2n arr/\Ypi b bo(w2n arr+128)[(56,arr);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycti input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&At&From&Bo&Low&Room&P&O&Tab&Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YJL s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:Ypi s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(Ycvx s sys bo Ms F0 From)as(u&First&Ru&Fu).
destruct(Ycvz u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v&arr&Second&Rv&Gap&Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(Ycw0 v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb&Third&Rb&Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(YctV _ s sys hdr bo Ms L From)as(b&B&Next&Kept).
pose proof(Ycw2 s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctf start b lower M(Yac _ _ _ D)Prior Saved Full ltac:(pose proof(Yay _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPn _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPn,_)=(None,_) |- _=>pose proof(Yctg _ _ hdr bo Mb A Kept H)as Layout;pose proof(Ycw3 _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo,arr;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap AfterFields)))].
Qed.
End QaZM.
Module Qpd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qmu Qhi QeB.
Definition YKf {F}(s:state 64 F)bo arr idx:=exists hp buf bs tab,Yn s hp/\ FLOOKUP(globals s)sk_key=Some(ValWord buf) /\ 88<=w2n buf/\w2n bo+88<=w2n arr/\Ypi s bo(w2n arr+128)[(56,arr);(64,idx)] /\ Yzf s hp bs tab(YL8 buf bo arr).
End Qpd.
Module QDZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qcb Qag Qav QaW Qc7 Qa7 Qbg QQ Qaf QJ QY QG Qby Qdo Qfi Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Example output_init_after_tail:forallb(cut_entry Yea Yim YOX)(functions guestAst)=true/\ Yfu Yea Yim YOX QG.entry_call=true/\ Yfu Yea Yim YOX Yas=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_init_observer:forallb(YaF Yim Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YcxY {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yas s ->Yn s hp ->exists key,w2n key+64<=w2n hp/\forall p u,reached Yas s p u ->FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Reach)as C.
destruct(YcTO start st M Base Reach)as(key&Buf&Floor).
destruct(YpQ Yim YeH st s Yas(w2n key+64)output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old&Ptr&Bound&Hi).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
exists key;split;[exact Bound|intros p u R];destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yai _ _ Table _ _ _ _ C Stable(reached_trans _ _ _ _ _ _ Sub R)));exact Buf.
Qed.
End QDZ.
Module QaE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QT QN Qad QaM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbl Qhg Qcr Qby QQ Qae.
Definition YbO:N:=524288.
Definition YP:N:=YbO*32.
Definition YcxZ g(buf log stop:word 64):=FLOOKUP g(strlit "sk_buf")=Some(ValWord buf) /\FLOOKUP g(strlit "journal")=Some(ValWord log) /\ FLOOKUP g(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\FLOOKUP g(strlit "heap_ptr")=Some(ValWord stop).
Lemma Ycxa {F}(s t:state 64 F)buf ret:mapped s ->Yn s buf ->w2n buf<=w2n Yy ->evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->exists log stop,YcxZ(globals t)buf log stop/\w2n buf+64<=w2n log/\w2n log+YP<=w2n stop<=w2n Yy.
Proof.
intros M H Hi Run;destruct(YaE YboM YcQJ s t ret eq_refl Run)as(a&Key&Rest).
set(log:=Yab buf(n2w 64));destruct(Ytr s a(strlit "sk_buf")64 buf(proj1 M)H Hi eq_refl Key)as(Gap&Limit&_&Ga);fold log in Gap,Limit,Ga.
destruct(YaE(Assign Global(strlit "journal_cap")(Const(n2w YbO)))_ a t ret eq_refl Rest)as(b&AssignCap&More).
change(evaluate(Assign Global(strlit "journal_cap")(Const(n2w YbO)),a)=(None,b))in AssignCap.
rewrite evaluate_eqn in AssignCap;cbn[evaluate_body eval]in AssignCap;destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as<-|discriminate AssignCap].
set(b:=set_global(strlit "journal_cap")(ValWord(n2w YbO))a)in*.
destruct(YaE(Ybo9 "journal"(Panop panLang.Mul[Var Global(strlit "journal_cap");Const(n2w 32)]))_ b t ret eq_refl More)as(c&Alloc&End).
assert(Cap:FLOOKUP(globals b)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(unfold b;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gl:globals b=(globals a|+ (strlit "journal_cap",ValWord(n2w YbO))))by reflexivity.
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord log))by(rewrite Gl,Ga;repeat rewrite FLOOKUP_UPDATE;reflexivity).
assert(ConstAlloc:evaluate(Ymg(strlit "journal")YP,b)=(None,c)).
{ unfold Ybo9 in Alloc;unfold Ymg;rewrite evaluate_eqn;rewrite evaluate_eqn in Alloc;cbn[evaluate_body extra.OPT_MMAP eval]in Alloc|-*;rewrite Cap in Alloc;exact Alloc. }
set(stop:=Yab log(n2w YP));destruct(Ytr b c(strlit "journal")YP log(eq_trans(evaluate_code_invariant _ _ _ _ Key)(proj1 M))Hb Limit eq_refl ConstAlloc)as(Span&Bound&_&Gc);fold stop in Span,Bound,Gc.
destruct(YaE(Assign Global(strlit "journal_n")(Const(n2w 0)))_ c t ret eq_refl End)as(d&N&Tail).
destruct(YaE(Assign Global(strlit "ts")(Const(n2w 0)))_ d t ret eq_refl Tail)as(e&T&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _<-.
rewrite evaluate_eqn in T,N;cbn[evaluate_body eval]in T,N;destruct(is_valid_value _ _ _ _)in T;[injection T as<-|discriminate T];destruct(is_valid_value _ _ _ _)in N;[injection N as<-|discriminate N].
exists log,stop;split;[|exact(conj Gap(conj Span Bound))].
unfold YcxZ;cbn[empty_locals set_locals set_global set_globals globals];rewrite Gc,Gl,Ga;repeat rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
End QaE.
Module QaZN.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qby QaEg Qc7 QaM QfB Qad QhS Qac Qw4.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaE Qhg.
Theorem Ycxb {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_state_init)s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->exists buf log stop,YcxZ(globals t)buf log stop/\w2n buf+64<=w2n log/\w2n log+YP<=w2n stop<=w2n Yy.
Proof.
intros M Base Site Run.
destruct(Yhd _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)as(u&last&Path&At&_&Body).
destruct(Ysl _ _ _ _ _ Path _ _ Body)as(final&E&Eq).
rewrite Run in E;injection E as<-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached QG.entry_call start YboM u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YCI YboN(proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)eq_refl eq_refl eq_refl start u YboM M Base(YboF _ _)Here)as(hp&H&_&Lim&_).
destruct(Ycxa u last hp ret(path_mapped _ _ _ _ M At)H Lim Body)as(log&stop&Facts).
exists hp,log,stop;exact Facts.
Qed.
End QaZN.
Module Qez.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcb QT Qag QaW Qa7 QaE Qbg QQ Qaf QJ QgN QaS QbF QaZN QbP QY QN QG QDZ Qby Qdo Qdm Qae Qak QaA Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem YzB {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YeH st ->exists buf log stop,YcxZ(globals st)buf log stop/\w2n buf+64<=w2n log/\w2n log+YP<=w2n stop<=w2n Yy.
Proof.
intros M Base Site.
destruct(YkT _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:YeH<>Call(Some(None,None))(strlit "state_init")YFS)by(vm_compute;discriminate);congruence. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YJ _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkA _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ycxb start _ last v M Base E Run).
Qed.
Definition Y7R key:=keeps_key key Ydx YeH=true/\ forallb(Qag.entry_ok key Ydx)(functions guestAst)=true.
Example journal_globals_fixed:Y7R(strlit "journal") /\Y7R(strlit "journal_cap").
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycxc {F}(start s:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yas s ->Yn s hp ->exists buf log,w2n buf+64<=w2n log/\w2n log+YP<=w2n hp/\ forall p u,reached Yas s p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\FLOOKUP(globals u)sk_key=Some(ValWord buf).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Reach)as C.
destruct(YzB start st M Base Reach)as(buf&log&stop& (Sk&J&Cap&Ptr) &Gap&Low&Limit).
assert(Floor:YaK(w2n log+YP)(globals st))by(exists stop;auto).
destruct(YpQ Yim YeH st s Yas(w2n log+YP)output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old&P&Bound&Hi).
unfold Yn in H;rewrite H in P;injection P as<-.
exists buf,log;split;[exact Gap|split;[exact Bound|]];intros p u R.
pose proof(reached_trans _ _ _ _ _ _ Sub R)as Here.
assert(Keep:forall key,Y7R key ->FLOOKUP(globals u)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yai _ _ All _ _ _ _ C Stable Here)). }
destruct journal_globals_fixed as[J0 Cap0];rewrite(Keep _ J0),(Keep _ Cap0).
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_);rewrite(Keep sk_key(conj Stable Table));auto.
Qed.
End Qez.
Module QaZO.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal Qby Qav.
Open Scope N_scope.
Import Parameters.
Import Qa7 QQ Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qdh Qbp Qac Qhf QaJ Qgr Qar Qag QbY QeV QaY4 QaY5 Qcb Qci Qai QBy Qtb.
Import alignment.
Import QDZ Qix Qu6.
Example output_tail_keeps_record:forallb(Qag.entry_ok(strlit "bo")Ycw1)(functions guestAst)=true/\ keeps_key(strlit "bo")Ycw1 YsO=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycxd input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists key bo bs,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n bo/\FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(YctW input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yac _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtK(Seq Yqw YsO))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtK _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yqw _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtK,_)=(None,_),B:evaluate(Yqw,_)=(None,_) |- _=>destruct(YctX _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
destruct(YcxY start s bo M(Yac _ _ _ D)At(proj1 P))as(key&Order&Stable).
destruct Tab as(bs&tab&Bs&Slot&Lo&Fit&Top&Rest).
exists key,bo,bs;split;[exact(Stable _ _ R2)|].
assert(Ct:code t=Yi)by(exact(YfB _ _ _ _(YfB _ _ _ _(proj1 Ms)E3)E4)).
split;[|split;[exact Order|split;[|lia]]].
- rewrite(proj2(Yai _ _(proj1 output_tail_keeps_record)_ _ _ _ Ct(proj2 output_tail_keeps_record)R4));exact Bo.
- rewrite(proj2(Yai _ _(proj1 Qu6.block_pointer_after_init)_ _ _ _ Ct(eq_refl:keeps_key(strlit "bs")Ydx YsO=true)R4));exact Bs.
Qed.
End QaZO.
Module QaZP.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal Qby Qav.
Open Scope N_scope.
Import Parameters.
Import QQ Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qbp Qac Qhf QaJ Qar Qag QbY QeV QaY4 QaY5 Qcb Qci Qai QBy Qtb.
Import alignment.
Import Qez QaE QaZO.
Theorem Ycxe input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists key log bo,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals sys)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n log/\w2n log+YP<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(YctW input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[exact(Yac _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq YtK(Seq Yqw YsO))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya5 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YtK _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya5 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)Yqw _ _ sys(YfB _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(YtK,_)=(None,_),B:evaluate(Yqw,_)=(None,_) |- _=>destruct(YctX _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
destruct(Ycxc start s bo M(Yac _ _ _ D)At(proj1 P))as(key&log&Order&Bound&Stable).
destruct(Stable _ _ R2)as(J&Cap&Sk).
assert(Ct:code t=Yi)by(exact(YfB _ _ _ _(YfB _ _ _ _(proj1 Ms)E3)E4)).
exists key,log,bo;split;[exact Sk|split;[exact J|split;[exact Cap|split;[|exact(conj Order Bound)]]]].
rewrite(proj2(Yai _ _(proj1 output_tail_keeps_record)_ _ _ _ Ct(proj2 output_tail_keeps_record)R4));exact Bo.
Qed.
End QaZP.
Module QcJ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qby.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QcH Qac Qhf QaJ QbY QdW Qb8 QhF QdG Qab Qmu Qcg Qay Qhi QeB QaYh Qpd QaZP QaE.
Definition journal_output_regions key log bo arr b n:=YL8 key bo arr b n \/ (b=log/\n=YP).
Definition YFx {F}(s:state 64 F)bo arr idx:=exists hp key log bs tab,Yn s hp/\FLOOKUP(globals s)sk_key=Some(ValWord key) /\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ 88<=w2n key/\w2n key+64<=w2n log/\w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr/\ Ypi s bo(w2n arr+128)[(56,arr);(64,idx)] /\Yzf s hp bs tab(journal_output_regions key log bo arr).
Lemma Ycxf {F}(s:state 64 F)bo arr idx:YFx s bo arr idx ->YKf s bo arr idx.
Proof.
intros(hp&key&log&bs&tab&H&Sk&J&Cap&Low&Before&End&Gap&Out&Rows).
exists hp,key,bs,tab;split;[exact H|split;[exact Sk|split;[exact Low|split;[exact Gap|split;[exact Out|]]]]].
exact(Ycvj _ _ _ _ _ _(fun b n P=>or_introl P)Rows).
Qed.
Theorem Ycxg input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall b hdr bo arr,reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys ->YJL b hdr bo ->w2n bo+88<=w2n arr ->Ypi b bo(w2n arr+128)[(56,arr);(64,n2w 0)] ->exists first,reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\ Yj first=Yj b/\(first=sys \/Y3b Yk7 b Yon first sys) /\YFx first bo arr(n2w 0).
Proof.
intros D start Cut U P b hdr bo arr Visit Next Layout Gap Out.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yctu Yk7 Yon b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Root.
assert(L:YJL first hdr bo)by(change(YJL(Yj first)hdr bo);rewrite Frame;exact Layout).
assert(O:Ypi first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Ypi(Yj first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(Ym4 input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YD bs)in*.
assert(Initial:YcB first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(Ycxe input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(Yay _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
assert(Own:exists bs' tab',Yzf first hp bs' tab'(journal_output_regions key log bo arr)).
{ destruct(N.le_ge_cases(w2n key)(w2n hdr))as[Le|Le].
- apply(YcTo first key hp _ Initial ltac:(lia));intros u n[[[->_]|[[->_]|[->_]]]|[->_]];lia.
- apply(YcTo first hdr hp _ Table ltac:(lia));intros u n[[[->_]|[[->_]|[->_]]]|[->_]];lia. }
destruct Own as(q&t&Rows);pose proof(proj1 Rows)as Bq;rewrite B in Bq;injection Bq as<-.
exists first;split;[exact At|split;[exact Frame|split;[exact Which|]]].
assert(KeyLow:88<=w2n key)by lia.
exists hp,key,log,bs,t;exact(conj H(conj K(conj J(conj Cap(conj KeyLow(conj Before(conj Past(conj Gap(conj O Rows))))))))).
Qed.
End QcJ.
Module Qi3.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal Qav.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QbH QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qbp QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qbp Qac Qhf QaJ QbY QeV QhF Qb8 QeB Qid Qjg Qix Qjj Qjn Qi9 Qfz Qgd Qgt Qay.
Theorem Ycxh input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b hdr bo arr pl rows n bs,reached QG.entry_call start YaO b/\reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys/\YJL b hdr bo/\w2n bo+88<=w2n arr/\Ypi b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs/\w2n(YD bs)+64<=w2n hdr/\YsG b bs/\YUj b(w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved;destruct(YcxD input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&pl&rows&n&bs&At&From&Bo&Low&Room&P&O&Tab&Below&W&Zero&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YJL s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:Ypi s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(Ycvx s sys bo Ms F0 From)as(u&First&Ru&Fu).
destruct(Ycvz u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v&arr&Second&Rv&Gap&Fv).
pose proof(reached_trans _ _ _ _ _ _ First Second)as Both.
destruct(Ycw0 v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb&Third&Rb&Fb).
pose proof(reached_trans _ _ _ _ _ _ Both Third)as ReachB.
destruct(YcxA _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(Ycx3 s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:YsG b bs).
{ apply(Yclg s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(Ycw2 s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(reached_trans _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Yctf start b lower M(Yac _ _ _ D)Prior Saved Full ltac:(pose proof(Yay _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya5 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)YPn _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YPn,_)=(None,_) |- _=>pose proof(Yctg _ _ hdr bo Mb A Kept H)as Layout;pose proof(Ycw3 _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(YcxE _ _ _ Mb A(proj1(proj2(proj2 Fb)))H)as(Builder&lo&Limit&Pt&Bt&Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with YUj ?st _=>set(post:=st)in*end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(Ycx3 b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:YsG post bs)by(apply(Yclg b post bs Gb Dom);intros;apply Kt;lia).
destruct(Ya5 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaU _ _(proj1 header_excludes_system)panLang.Skip _ _ _(YfB _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End Qi3.
Module QfU.
Import Qai.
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
Import Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qb8 Qfz Qgd QcJ Qi3 QdW QdG Qab Qay Qgt.
Theorem Ycxi input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists b first(hdr:word 64)bo arr pl rows n bs,reached QG.entry_call start YaO b/\ reached YaO b(Yh guestFn_process_unchecked_system_transaction)first/\ Yj first=Yj b/\(first=sys \/Y3b Yk7 b Yon first sys) /\ YFx first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\w2n(YD bs)+64<=w2n hdr/\w2n hdr<=w2n bo/\YsG first bs/\YUj first(w2n arr+128).
Proof.
intros D start Sys Cut U P.
destruct(Ycxh input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&pl&rows&n&bs&Visit&Next&Layout&Gap&Out&W&KeyEnd&Group&Builder).
destruct(Ycxg input ctxt s0 k sys lower D Cut U P b hdr bo arr Visit Next Layout Gap Out)as(first&At&Frame&Which&J).
exists b,first,hdr,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact KeyEnd|split;[exact(proj1(proj2 Layout))|]]]]]]]].
change(YsG(Yj first)bs/\YUj(Yj first)(w2n arr+128));rewrite Frame;exact(conj Group Builder).
Qed.
End QfU.
Module Qe6.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qat Qd6 Qcw Qpc QjC QZG QZg Q5q.
Import Qc8.
Import QaY6 QaT QeK Qa0 Qce QmQ.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Import Qbl QaY8 Qfw.
Lemma Ycxj {F}(s:state 64 F)rows buf:forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rs IH];intros lo H;[exact H|destruct H as(hi&_&R&_&H);specialize(IH hi H);lia]. Qed.
Lemma builder_table_at {F}(s:state 64 F)lo buf rows row:initialized_builder_tables s lo buf rows ->List.In row rows ->exists tab last,FLOOKUP(globals s)(builder_name row)=Some(ValWord tab) /\w2n lo<=w2n tab/\w2n tab+88<=w2n last<=w2n buf/\ YAM s last tab(builder_size row)(builder_stride row)YBh.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Init In;[contradiction|].
destruct Init as(hi&Root&Room&New&More).
destruct In as[<-|In].
- exists lo,hi;split;[exact Root|split;[lia|split;[pose proof(Ycxj s rs buf hi More);lia|exact New]]].
- destruct(IH hi More In)as(tab&last&R&L&Bound&E).
exists tab,last;split;[exact R|split;[lia|auto]].
Qed.
Definition Yvf(regions:word 64->N->Prop)(buf b:word 64)n:=regions b n \/(b=buf/\n=64).
Lemma Ycxk regions buf size:size<=60 ->aligned 3 buf ->w2n buf+64<=dimword 64 ->forall a,YcM buf size a ->exists b n,Yvf regions buf b n/\YC b n a.
Proof.
intros Limit A Fits a(j&J& ->);exists buf,64;split;[right;auto|].
unfold YC;rewrite(YoB buf size j ltac:(lia)J).
apply aligned_w2n in A;change(w2n buf mod 8=0)in A.
pose proof(N.div_mod(w2n buf)8 ltac:(discriminate));lia.
Qed.
End Qe6.
Module QdQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QeS QaNk QMA QaNl Qmu Q9U QaNn QaNo.
Import alignment.
Import Qa8 Qjt Qmu QaT Qau QbO.
Lemma Ycxl {F}(s:state 64 F)hp owns xs ys: (forall r,List.In r ys ->List.In r xs) ->Yd6 s hp owns xs ->Yd6 s hp owns ys.
Proof. intros In(A&B);split;[intros r I;exact(A _(In _ I))|intros r q I J;exact(B _ _(In _ I)(In _ J))]. Qed.
Lemma Yyc {F}(s t:state 64 F)hp stop owns rows:Yd6 s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall r b n a,List.In r rows ->YV r b n ->YC b n a ->memory t a=memory s a) ->Yd6 t stop owns rows.
Proof.
intros(Items&Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yf8 s t hp stop _ _ _(table_lanes r)_ Rep Grow Width eq_refl Dom Byte(fun b n a=>W r b n a In)).
Qed.
Lemma Ycxm {F}(s t:state 64 F)hp stop owns rows:Yd6 s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(forall b n,owns b n ->~(w2n b<=w2n a<w2n b+n)) ->memory t a=memory s a) ->Yd6 t stop owns rows.
Proof.
intros Gr Grow D B W;apply(Yyc s t hp stop owns rows Gr Grow D B);intros r seg bytes a In S[Lo Hi].
destruct(proj1 Gr r In)as(Ready&Away);destruct(Ydo s hp r seg bytes Ready S)as(_&End).
apply W;[lia|intros b n O;destruct(Away b n seg bytes O S);lia].
Qed.
End QdQ.
Module QIY.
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
Import QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qbh Qau Qfw QbO Qa8.
Lemma Ycxn {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->List.NoDup(map Yq items).
Proof.
induction items as[|r rs IH];intros lo H;[constructor|];destruct H as(stop&Low&End&Ready&More).
constructor;[|exact(IH stop More)];intro InR;apply in_map_iff in InR as(q&Same&Q).
destruct(Yclm _ _ _ _ q More Q)as(limit&Bound&_);rewrite Same in Bound;lia.
Qed.
Lemma Ycxo {F}(s t:state 64 F)hp stop owns old fresh:Yd6 s hp owns old ->List.NoDup(map Yq old) ->w2n hp<=w2n(Yab hp(n2w 72)) ->ordered_instances t(Yab hp(n2w 72))stop fresh ->List.NoDup(map Yq(old++fresh)).
Proof.
intros G ND Next R;rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(Ycxn _ _ _ _ R).
intros addr InO InN;apply in_map_iff in InO as(p& <- &P);apply in_map_iff in InN as(q&Eq&Q).
destruct(Yclm _ _ _ _ q R Q)as(limit&Bound&_);rewrite Eq in Bound.
pose proof(proj1(proj1 G p P))as Ready.
assert(Seg:YV p(Yq p)88)by(left;auto).
destruct(Ydo s hp p _ _ Ready Seg);lia.
Qed.
End QIY.
Module Qas.
Import Base.
Import words.
Import lemmas.
Import Qaa.
Open Scope N_scope.
Inductive builder_region:= |BuilderArena(base:word 64) |BuilderKeyBuffer(buf:word 64).
Coercion BuilderArena:word>->builder_region.
Definition builder_base region:=match region with BuilderArena base|BuilderKeyBuffer base=>base end.
Definition YqX region(tx:word 64):=match region with|BuilderArena _=>tx|BuilderKeyBuffer buf=>(buf+n2w 64)%w end.
Definition Ycxp region(buf:word 64):=match region with|BuilderArena base=>w2n base<=w2n buf|BuilderKeyBuffer key=>key=buf end.
Lemma Ycxq region tx buf:Ycxp region buf ->w2n buf+64<=w2n tx ->w2n(builder_base region)<=w2n buf/\w2n buf+64<=w2n(YqX region tx).
Proof.
destruct region as[base|key];cbn[Ycxp builder_base YqX];intros Bound End;[lia|subst key].
rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qas.
Module QbG.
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
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qfz Qgd QcJ Qab Qay Qgt Qbh Qau Qcg Qfw Qe6 QaE QIY Qas.
Definition YbC(bs pl rows n log bo arr:word 64)(region:builder_region)(hp b:word 64)(len:N):Prop:= (b=bs/\len=80) \/(b=pl/\len=64) \/(b=rows/\len=44*w2n n/\0<w2n n) \/journal_output_regions(YD bs)log bo arr b len \/(b=builder_base region/\len=w2n(YqX region hp)-w2n(builder_base region)) \/(b=n2w 88/\len=w2n bs+80-88).
Definition YGU {F}(s:state 64 F)bs pl rows n bo arr:=exists hp log builder buf items,Yn s hp/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\ initialized_builder_tables s builder buf builder_rows/\w2n arr+128<=w2n builder/\w2n buf+64<=w2n hp/\ List.Forall2(YaV s bs)(block_rows++[YaJ])items/\ Yd6 s hp(YbC bs pl rows n log bo arr builder hp)items/\ List.NoDup(map Yq items) /\forall b len,YbC bs pl rows n log bo arr builder hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Theorem Ycxr {F}(caller s:state 64 F)(hdr:word 64)bs pl rows n bo arr:Yj s=Yj caller ->withdrawal_inputs caller pl rows n bs ->YsG s bs ->w2n(YD bs)+64<=w2n hdr ->w2n hdr<=w2n bo ->Qcg.installed_key_address s ->YFx s bo arr(n2w 0) ->YUj s(w2n arr+128) ->YGU s bs pl rows n bo arr.
Proof.
intros Frame(_&Bs&Pl0&PlHi&Rows0&RowsHi&_) (Start&RecEnd&Records)Room Hdr(owner&G&K) (hp&key&log&owner' &tab&H&Sk&J&Cap&KeyLow&KeyLog&LogBo&BoArr&Fields&Table) (builder&buf&stop&ArrBuilder&Stop&Al&Space&Buf&Builders).
change(FLOOKUP(globals(Yj s))(strlit "bs")=Some(ValWord owner))in G;rewrite Frame in G;change(FLOOKUP(globals caller)(strlit "bs")=Some(ValWord owner))in G;rewrite Bs in G;injection G as<-.
rewrite K in Sk;injection Sk as<-. unfold Yn in Stop;rewrite H in Stop;injection Stop as<-.
assert(Base:sourceBase<=w2n bs)by lia.
destruct(Yclk s bs(YD bs) (block_rows++[YaJ]) (Yab bs(n2w 80))ltac:(lia)Ycli Records)as(items&Rep&Layout).
pose proof(Ycxj s builder_rows buf builder Builders)as BuilderEnd.
exists hp,log,builder,buf,items;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Builders|split;[exact ArrBuilder|split;[lia|split;[exact Rep|]]]]]]].
split.
- apply(Yclo s(Yab bs(n2w 80)) (YD bs)hp items _ Layout ltac:(lia)).
intros b len[(-> & ->)|[(-> & ->)|[(-> & -> &_)|[Region|[(-> & ->)|(-> & ->)]]]]];change(w2n(n2w 88:word 64))with 88 in*;cbn[builder_base YqX]in*;try(left;lia);try(right;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold YP,YbO in*;intuition lia.
- split;[exact(Ycxn _ _ _ _ Layout)|]. intros b len[(-> & ->)|[(-> & ->)|[(-> & -> &Pos)|[Region|[(-> & ->)|(-> & ->)]]]]];change(w2n(n2w 88:word 64))with 88 in*;cbn[builder_base YqX]in*;try(unfold sourceBase in*;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold YP,YbO in*;intuition lia.
Qed.
End QbG.
Module QcP.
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
Import QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import QeS.
Import lemmas.
Import Qhf QbY Qab Qbh Qau Qfw QbO Qa0 QdQ Qd4 Qa8.
Lemma tx_row_compatible r:List.In r tx_rows ->YP5 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP5,Ylj;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Definition YdF(owns:word 64->N->Prop) (tx b:word 64)(n:N):Prop:=owns b n \/(b=tx/\n=72).
Theorem Ycxs {F}(s t:state 64 F)hp stop owns old fresh:Yd6 s hp owns old ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->w2n hp+72<=w2n(Yab hp(n2w 72)) ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->ordered_instances t(Yab hp(n2w 72))stop fresh ->Yd6 t stop(YdF owns hp)(old++fresh).
Proof.
intros G Limit Step Grow Dom Byte Mem Rows.
assert(Old:Yd6 t stop owns old).
{ apply(Yyc s t hp stop owns old G Grow Dom Byte);intros r b n a InR Seg[A E].
destruct(proj1 G r InR)as(Ready&Sep);destruct Ready as(Base&W&Wide&Contents).
destruct(YhM _ _ _ _ _ _ Contents Base Wide b n Seg)as(Low&_&High);apply Mem;lia. }
assert(Span:forall r b n,List.In r old ->YV r b n ->w2n b+n<=w2n hp).
{ intros r b n InR Seg;exact(proj2(Ydo s hp r b n(proj1(proj1 G r InR))Seg)). }
assert(New:Yd6 t stop(YdF owns hp)fresh).
{ apply(Yclo t(Yab hp(n2w 72))stop stop fresh _ Rows(N.le_refl _)).
intros b n[O|(-> & ->)];left;[specialize(Limit b n O);lia|exact Step]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->Yav(YV r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(Yclm _ _ _ _ q Rows J)as(top&Low&End&Ready);pose proof(proj1(Ydo t top q c k Ready Y));left;lia. }
split.
- intros r InR;apply in_app_or in InR as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready&Sep);split;[exact Ready|].
intros b n c k[O|(-> & ->)]Seg;[exact(Sep _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
- intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
+exact(proj2 Old r q I J Ne).
+exact(YCO r q(Cross r q I J)).
+exact(Cross q r J I).
+exact(proj2 New r q I J Ne).
Qed.
End QcP.
Module Qhk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf QbY Qab Qau Qfw QdQ Qa8 Qcw Qat.
Import alignment.
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Theorem Ycxt {F}(s t:state 64 F)hp owns prefix r suffix key value ret:Yd6 s hp owns(prefix++r::suffix) ->List.NoDup(map Yq(prefix++r::suffix)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcM key(Yau r)cell ->exists b n,YnU owns(prefix++suffix)b n/\YC b n cell) ->w2n key+Yau r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yd6 t stop owns(prefix++YdP r new::suffix) /\ forall b n a,YnU owns(prefix++suffix)b n ->YC b n a ->memory t a=memory s a.
Proof.
intros G Unique Bounds Query Fit H Al High M T K V Run.
assert(Front:Yd6 s hp owns(r::prefix++suffix)).
{ apply(Ycxl s hp owns(prefix++r::suffix));[intros q X;apply middle_members;exact X|exact G]. }
assert(Ne:forall q,List.In q(prefix++suffix) ->Yq r<>Yq q).
{ intros q Q Eq;rewrite map_app in Unique;cbn[map]in Unique.
pose proof(List.NoDup_remove_2(map Yq prefix)(map Yq suffix)(Yq r)Unique)as N.
apply N;rewrite<-map_app,Eq;apply in_map;exact Q. }
destruct(YcUA s t hp owns r(prefix++suffix)key value ret Front Ne Bounds Query Fit H Al High M T K V Run)as(stop&new&P&A&Span&Group&Frame).
exists stop,new;split;[exact P|split;[exact A|split;[exact Span|split;[|exact Frame]]]].
apply(Ycxl t stop owns(YdP r new::prefix++suffix));[intros q Q;apply middle_members;exact Q|exact Group].
Qed.
End Qhk.
Module QbC.
Import Qas Qaa.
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
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qhf QbY Qab Qbh Qau Qfw Qa8 Qcw Qat.
Import alignment.
Import QcP QbG.
Definition YoL {F}(s t:state 64 F)base width:=memaddrs t=memaddrs s/\forall a,YC base width a ->memory t a=memory s a.
Lemma transfer_table_bindings {F}(s t:state 64 F)base rows items width:w2n base+width<=dimword 64 ->(forall row,List.In row rows ->record_offset row+8<=width) ->YoL s t base width ->List.Forall2(YaV s base)rows items ->List.Forall2(YaV t base)rows items.
Proof.
intros Fit Sizes(Dom&Keep)B;induction B as[|row item more tail Entry Rest IH];[constructor|constructor].
- destruct Entry as((D&W) &Len&Str);split;[split;[rewrite Dom;exact D|]|exact(conj Len Str)].
unfold Yl;rewrite Keep;[exact W|unfold YC;specialize(Sizes row(or_introl eq_refl));rewrite Yo;lia].
- apply IH;intros r I;apply Sizes;now right.
Qed.
Lemma Yyw bs pl rows n log bo arr builder tx key width:96<=w2n key ->w2n key+width<=w2n bs ->w2n bs+80<=dimword 64 ->forall a,YcM key width a ->exists b len,YdF(YbC bs pl rows n log bo arr builder tx)tx b len/\YC b len a.
Proof.
intros Low End Fit cell(j&J& ->);exists(n2w 88),(w2n bs+80-88);split.
- left;unfold YbC;right;right;right;right;right;auto.
- unfold YC;rewrite(YoB key width j)by lia;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma Ybq {F}(s:state 64 F)base specs items row:List.Forall2(YaV s base)specs items ->List.In row specs ->exists pre r post,items=pre++r::post/\YaV s base row r.
Proof.
intros H;induction H as[|q item rs tail B H IH];intros InR;[contradiction|].
destruct InR as[<-|InR];[exists[],item,tail;auto|].
destruct(IH InR)as(pre&r&post& -> &K);exists(item::pre),r,post;auto.
Qed.
Lemma YWq {F}(s:state 64 F)base specs pre r post a:List.Forall2(YaV s base)specs(pre++r::post) ->List.Forall2(YaV s base)specs(pre++YdP r a::post).
Proof.
revert specs;induction pre as[|item ps IH];intros specs B;inversion B;subst;constructor;auto.
Qed.
End QbC.
Module QEI.
Import Qbe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QdV QaX QZ Qa3 Qa6 Qaa Qbb QbL.
Import Parameters.
Import lemmas.
Import QaN Qdy.
Import extra.
Import Qce Qab.
Import alignment.
Import QaRe QuS QaT QaL Qae Qhl Qc8.
Definition warm_final_fields:=match Ycbz with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YN6 warm_final_fields.
Lemma storage_constructor_shape:Ycbz=DecCall(strlit "ak")One(strlit "htab_new")(YHS 52 4)warm_final_fields/\Ycc0=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.
Import Qai.
Import SourceSemantics.
Import QTv Qc8.
Lemma Ycxu {F}(s last:state 64 F)msg tab ak:Ycc3 s msg tab ak ->sourceBase<=w2n tab ->follows_route Ycc0 Ycbz s YhS last ->exists u stop,YyG u ak stop 52 56/\YAM u ak tab 20 24 YBh/\ Ya u(strlit "ak")ak/\Ya u(strlit "m")msg/\follows_route warm_final_steps warm_final_fields u YhS last.
Proof.
intros Own Low Route;pose proof Own as(M&Msg&Field&Before&Heap&Al&Room&Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q&u& [= <-] &Edge&Rest).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>destruct E as(vs&Args&Look&_);cbn[YHS extra.OPT_MMAP eval]in Args;injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y4J ent fin ak 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> &stop&H&Align&Range&New);lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[exact(conj H(conj Align(conj Range New)))|split;[|split;[apply YaT|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact Rest]]]];apply(YPH s u ak ak tab 20 24 YBh Empty(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ B)));intros off Fit;unfold Yl;exact(Ybjo ent fin ak _(tab+n2w off)%w M Heap(proj2 Room)ltac:(pose proof(proj1 Room);rewrite Yo by(pose proof(w2n_lt ak);lia);lia)B)end end end.
Qed.
Lemma Ycxv {F}(s last:state 64 F)msg tab ak stop:YyG s ak stop 52 56 ->YAM s ak tab 20 24 YBh ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->Ya s(strlit "ak")ak ->Ya s(strlit "m")msg ->follows_route warm_final_steps warm_final_fields s YhS last ->YyG last ak stop 52 56/\YAM last ak tab 20 24 YBh.
Proof.
intros(H&Al&Room&New)Old Low Gap Ak Msg Route.
rewrite(proj1 Ycc7),(proj2 Ycc7)in Route.
destruct Route as(q&u& [= <-] &E&q2&z& [= <-] &Sk&_& <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybm _ _ _ _ W)as(L&G).
destruct(YbmL s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybg s _ msg(n2w 160)Msg)Ak W)as(Access&Written&Same).
assert(Keep:forall base,w2n msg+176<=w2n base ->w2n base+88<=w2n stop ->forall off,off<=80 ->Yl u base off=Yl s base off).
{ intros base BTop End off Size;unfold Yl;apply Same;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt stop);lia);lia. }
split;[split;[unfold Yn;rewrite G;exact H|split;[exact Al|split;[exact Room|]]]|].
- apply(YPH s u stop stop ak 52 56 YBh New(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
- apply(YPH s u ak ak tab 20 24 YBh Old(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
Qed.
Theorem Ycxw input ctxt s0 k last msg lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YhS last ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->exists tab ak stop,Yao last msg 152 tab/\Yao last msg 160 ak/\sourceBase<=w2n tab/\ w2n msg+176<=w2n tab/\w2n tab+88<=w2n ak/\YAM last ak tab 20 24 YBh/\YyG last ak stop 52 56.
Proof.
intros D start Site U P Time Msg.
destruct(Ycc2 last msg(Ycby input ctxt s0 k last msg lower D Site U P Time Msg)Msg)as(s&tab&ak&M&W&Slot&Base&Low&New&Route).
assert(Init:Ycc3 s msg tab ak)by(exact(conj M(conj W(conj Slot(conj Low New))))).
destruct(Ycxu s last msg tab ak Init Base Route)as(z&stop&Storage&Old&Ak&Zmsg&Rest).
assert(Gap:w2n tab+88<=w2n ak)by exact(proj1(proj1(proj2(proj2 New)))).
destruct(Ycxv z last msg tab ak stop Storage Old Low Gap Ak Zmsg Rest)as(Final&Other).
destruct(Ycc5 s last msg tab ak Init Base Route)as(u&bound&Own&Key&Ext&End).
destruct(Ycc8 u last msg tab bound ak Own Key End)as((_&_&Field&_) &Pub).
exists tab,ak,stop;exact(conj Field(conj Pub(conj Base(conj Low(conj Gap(conj Other Final)))))).
Qed.
End QEI.
Module QbU.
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
Import Qhf QbY Qab Qbh Qau Qfw QbO Qa0 QdQ Qd4 Qa8.
Lemma tx_row_compatible r:List.In r tx_rows ->YP5 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP5,Ylj;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QIY QcP.
Definition Yaj(owns:word 64->N->Prop)(lo hi b:word 64)n:=owns b n \/(b=lo/\n=w2n hi-w2n lo).
Lemma Ycxx {F}(s t:state 64 F)hp first stop owns old fresh:Yd6 s hp owns old ->List.NoDup(map Yq old) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->w2n hp<=w2n first ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->ordered_instances t first stop fresh ->Yd6 t stop(Yaj owns hp first)(old++fresh) /\List.NoDup(map Yq(old++fresh)).
Proof.
intros G ND Bound Lo Dom Byte Mem Rows;pose proof(Ycll _ _ _ _ Rows)as End.
assert(Span:forall r b n,List.In r old ->YV r b n ->w2n b+n<=w2n hp)by(intros r b n I Sg;exact(proj2(Ydo s hp r b n(proj1(proj1 G r I))Sg))).
assert(Old:Yd6 t stop owns old).
{ apply(Yyc s t hp stop owns old G ltac:(lia)Dom Byte);intros r b n a I Seg[L E];specialize(Span r b n I Seg);apply Mem;lia. }
assert(New:Yd6 t stop(Yaj owns hp first)fresh).
{ apply(Yclo t first stop stop fresh _ Rows(N.le_refl _)).
intros b n[O|(-> & ->)];left;[specialize(Bound b n O);lia|lia]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->Yav(YV r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(Yclm _ _ _ _ q Rows J)as(top&Low&E&Ready).
pose proof(proj1(Ydo t top q c k Ready Y));left;lia. }
split.
- split.
+intros r R;apply in_app_or in R as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready&Apart);split;[exact Ready|].
intros b n c k[O|(-> & ->)]Seg;[exact(Apart _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
+intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
*exact(proj2 Old r q I J Ne).
*exact(YCO r q(Cross r q I J)).
*exact(Cross q r J I).
*exact(proj2 New r q I J Ne).
- rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(Ycxn _ _ _ _ Rows).
intros addr InO InN;apply in_map_iff in InO as(p& <- &P);apply in_map_iff in InN as(q&Eq&Q).
destruct(Yclm _ _ _ _ q Rows Q)as(limit&Lower&_);rewrite Eq in Lower.
specialize(Span p(Yq p)88 P ltac:(left;split;reflexivity));lia.
Qed.
End QbU.
Module QI4.
Import Qas Qai Qaa.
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
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import Qbl QaT Qaa QG Qee.
Local Opaque guestAst Yi.
Import QeS.
Import lemmas.
Import QZ Qaa Qhf QbY Qab Qbh Qau Qfw Qa0 QbG QcP QjO Qee Qa8 Qdi.
Import alignment.
Import QIY.
Lemma Ycxy {F}(s t:state 64 F)bs hp items:88<=w2n bs ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->older_words s t hp ->List.Forall2(YaV s bs)(block_rows++[YaJ])items ->List.Forall2(YaV t bs)(block_rows++[YaJ])items.
Proof.
intros Low End Dom Cells H;set(rs:=block_rows++[YaJ])in*.
assert(B:forall row,List.In row rs ->record_offset row+8<=80).
{ unfold rs;intros row InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity]. }
clearbody rs;induction H as[|r item rs items Pair Tail IH];[constructor|constructor].
- destruct Pair as((D&Slot) &Size&Str);split;[split;[rewrite Dom;exact D|]|exact(conj Size Str)].
specialize(B r(or_introl eq_refl));unfold Yl;rewrite Cells;[exact Slot| |];rewrite Yo;pose proof(w2n_lt hp);lia.
- apply IH;intros r' InR;apply B;now right.
Qed.
Theorem Ycxz {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->YGU s bs pl rows n bo arr ->exists hp stop log builder old fresh,Yn s hp/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy/\ List.Forall2(YaV t bs)(block_rows++[YaJ])old/\List.Forall2(YaV t hp)tx_rows fresh/\ List.NoDup(map Yq(old++fresh)) /\Yd6 t stop(YdF(YbC bs pl rows n log bo arr builder hp)hp)(old++fresh) /\ w2n bs+80<=w2n hp/\w2n hp+72<=w2n stop/\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\ forall b len,YdF(YbC bs pl rows n log bo arr builder hp)hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0(hp&log&builder&buf&old&H&J&Buf&Builders&ArrBuilder&Space&Bind&Group&Unique&Bounds).
destruct(Ytx start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T& (Bg&Dom&Byte&Cells)).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPK start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(Yclk t hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh&Slots&Layout).
exists hp,stop,log,builder,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(Ycxy s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind).
- split;[exact(Ycxo s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
+apply(Ycxs s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
End QI4.
Module Qcq.
Import Qas Qai.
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
Import QQ QaX QG Qae Qad.
Import SourceSemantics.
Import Qbl QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qbh Qau Qfw Qa0 QbG QcP Qa8.
Import alignment.
Import QI4.
Definition Ya3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in exists hp old fresh,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\w2n bs+80<=w2n tx/\w2n tx+72<=w2n hp/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ List.NoDup(map Yq(old++fresh)) /\Yd6 s hp owns(old++fresh) /\ (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
Theorem Ycy0 {F}(start s t:state 64 F)lower bs pl rows n bo arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YGU s bs pl rows n bo arr ->exists tx log builder,Ya3 t bs pl rows n bo arr tx log builder.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(Ycxz start s t lower bs pl rows n bo arr M Base At U P Cut Run Low Init)as(tx&hp&log&builder&old&fresh&_&Ts&Hp&Al&Hi&Block&Tx&Unique&Group&Bfit&Tfit&G&Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,log,builder,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.
End Qcq.
Module QaC.
Import Qas Qdi Qbl.
Import alignment.
Import Qce QbG.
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
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl Qce QaT QaL Qc8.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qbh Qau Qfw Qa0 Qd4 Qa8.
Lemma tx_row_compatible r:List.In r tx_rows ->YP5 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP5,Ylj;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QcP QbC QbU Qbh Qcq.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Definition YS bs pl rows n bo arr tx log builder fence first:=Yaj(YdF(YbC bs pl rows n log bo arr builder tx)tx)fence first.
Definition Yc8 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=let owns:=YS bs pl rows n bo arr tx log builder fence first in exists hp old fresh warm,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ List.Forall2(YaV s msg)message_access_rows warm/\ Yd6 s hp owns((old++fresh)++warm) /\List.NoDup(map Yq((old++fresh)++warm)) /\ forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma Ycy1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak stop:Ya3 s bs pl rows n bo arr tx log builder ->Yn s fence ->w2n fence<=w2n msg ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->Yao t msg 152 first ->Yao t msg 160 ak ->sourceBase<=w2n first ->w2n msg+176<=w2n first ->w2n first+88<=w2n ak ->YAM t ak first 20 24 YBh ->YyG t ak stop 52 56 ->Yc8 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&H&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&ND&Gr&Bounds)Ptr Fence Dom Byte Keep BG TG One Two Low Msg Gap E1(Stop&An&Room&E2).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
set(a:=Build_record_table 152 20 24 4);set(k:=Build_record_table 160 52 56 4).
assert(Ca:YP5 a)by(unfold a,YP5,Ylj;cbn;intuition(vm_compute;congruence)).
assert(Ck:YP5 k)by(unfold k,YP5,Ylj;cbn;intuition(vm_compute;congruence)).
destruct(Yclj t first ak a Low Ca E1)as(r&Ar&Sr&Wr&Ready).
destruct(Yclj t ak stop k ltac:(lia)Ck E2)as(q&Aq&Sq&Wq&Ready2).
assert(Ord:ordered_instances t first stop[r;q]).
{ exists ak;rewrite Ar;split;[lia|split;[exact Gap|split;[exact Ready|]]].
exists stop;rewrite Aq;split;[lia|split;[exact(proj1 Room)|split;[exact Ready2|apply N.le_refl]]]. }
destruct(Ycxx s t fence first stop _(old++fresh)[r;q]Gr ND(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)Dom Byte Keep Ord)as(Group&Unique).
exists stop,old,fresh,[r;q];split;[exact Stop|split;[exact An|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Fence|split;[exact Msg|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*change(List.Forall2(YaV t msg)[a;k][r;q]);constructor;[unfold YaV;rewrite Ar;auto|constructor;[unfold YaV;rewrite Aq;auto|constructor]].
*split;[exact Group|split;[exact Unique|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O);lia|].
assert(Base:88<=w2n bs)by(exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))));lia.
Qed.
End QaC.
Module QaK.
Import Qbl.
Import alignment.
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
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa0 Qd4 Qa8 Qbh QaC Qgm.
Definition Ybi {F}(s:state 64 F)hp r:=sourceBase<=w2n(Yq r) /\Ylj(Yau r) /\8<=table_stride r/\ YYY s hp(Yq r)(Yau r)(table_stride r)(table_arrays_at r).
Definition Ydd {F}(s:state 64 F)hp(owns:word 64->N->Prop)rows:= (forall r,List.In r rows ->Ybi s hp r/\Yav owns r) /\ forall r q,List.In r rows ->List.In q rows ->Yq r<>Yq q ->Yav(YV q)r.
Definition Yam {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=let owns:=YS bs pl rows n bo arr tx log builder fence first in exists hp old fresh warm,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ List.Forall2(YaV s msg)message_access_rows warm/\ Ydd s hp owns((old++fresh)++warm) /\List.NoDup(map Yq((old++fresh)++warm)) /\ forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Theorem Y6K {F}(s:state 64 F)hp owns rows:Yd6 s hp owns rows ->Ydd s hp owns rows.
Proof.
intros(Items&Pairs);split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base&Width&Stride&Contents) &Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Stride|now apply YKU]]]|exact Apart].
Qed.
Theorem Ycy2 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yam s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&B&T&W&Group&ND&Owned).
exists hp,old,fresh,warm;repeat first[assumption|apply Y6K;exact Group|split].
Qed.
End QaK.
Module QaZQ.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrl Qbb Qad.
Record deposit_buffer_bounds(floor base used cap hp:word 64):Prop:={
deposit_base_above_floor:w2n floor<=w2n base;deposit_used_within_capacity:w2n used<=w2n cap;deposit_capacity_allocated:w2n base+w2n cap<=w2n hp;deposit_heap_bounded:w2n hp<=w2n Yy }.
Definition Ycy3(used:word 64):=(used+n2w 192)%w.
Definition Ycy4(cap:word 64):=(cap*n2w 2+n2w 1024)%w.
Lemma Ycy5 floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->w2n(Ycy3 used)=w2n used+192/\w2n(Ycy4 cap)=2*w2n cap+1024.
Proof.
intros[F U C Top];change(w2n hp<=2952790016)in Top.
unfold Ycy3,Ycy4,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 192:word 64))with 192;change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1024:word 64))with 1024.
change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma Ycy6 floor base used cap hp next:deposit_buffer_bounds floor base used cap hp ->w2n hp+w2n(Ycy4 cap)<=w2n next ->w2n next<=w2n Yy ->deposit_buffer_bounds floor hp used(Ycy4 cap)next/\ w2n(Ycy3 used)<=w2n(Ycy4 cap).
Proof.
intros Inv Room Bound;destruct(Ycy5 _ _ _ _ _ Inv)as(Sz&Capacity);destruct Inv;split;[constructor|];lia.
Qed.
Lemma Ycy7 floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->w2n(Ycy3 used)<=w2n cap ->let dst:=(base+used)%w in w2n dst=w2n base+w2n used/\w2n floor<=w2n dst/\w2n dst+192<=w2n hp/\ deposit_buffer_bounds floor base(Ycy3 used)cap hp.
Proof.
intros Inv Room dst;destruct(Ycy5 _ _ _ _ _ Inv)as(Sz&Capacity);destruct Inv.
assert(Addr:w2n dst=w2n base+w2n used)by(unfold dst,word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
split;[exact Addr|split;[lia|split;[lia|constructor;lia]]].
Qed.
End QaZQ.
Module QPo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Q6u QjO Qc4 Qai Qa7 Qby Qaf QG Qs8 Qpd QaZO Qix QZ Qaa.
Lemma Ycy8 {F}(start s t:state 64 F)lower bo arr idx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->88<=w2n bo ->YKf s bo arr idx ->YKf t bo arr idx.
Proof.
intros M B At U P Time Run BoLow(hp&buf&bs&tab&H&Sk&Low&Gap&Fields&Rows).
destruct(Ytx start s t lower M B At U P Time Run)as(base&Ptr&Ts&Frame).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YcQ6 start s t M B At Run)as(owner&stop&Tx&Q&Al&Span&New).
rewrite Ts in Tx;injection Tx as<-.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
exists stop,buf,bs,tab;split;[exact Q|split;[rewrite(Yap _ _ Stable(_,s)(YJ _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydx Qc4.fresh_tx_call=true)_ _ Run);exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo&Ends& (base&Pr&Fits&Hi) &Cells);rewrite H in Pr;injection Pr as<-.
split;[rewrite(Yap _ _(proj1 output_tail_keeps_record) (_,s)(YJ _ _(proj1 M)_ _ At)(eq_refl:keeps_key(strlit "bo")Ycw1 Qc4.fresh_tx_call=true)_ _ Run);exact Bo|split;[exact Ends|split]].
+exists stop;split;[exact Q|lia].
+intros j v Member;destruct(Cells _ _ Member)as(Size&Dom&W);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
destruct Frame as(_&_&_&Keep);unfold Yl;rewrite Keep;[exact W| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply(YcuM t hp stop bs tab _);[exact(Ycua s t hp hp bs tab _ Frame(N.le_refl _)Rows)|lia].
Qed.
End QPo.
Module QaZR.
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
Import QN QT QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QG QJ Qac Qpd QaZQ Qaa QPo Qc4 Qai.
Import SourceSemantics Parameters.
Import lemmas.
Lemma Ycy9 {F}(s:state 64 F)bo arr idx:mapped s ->YKf s bo arr idx ->88<=w2n bo.
Proof.
intros M(hp&buf&bs&tab&Pt&K&Low&Gap& (Bo&End& (h&P&Fits&Hi) &Cells) &Rows).
destruct(Cells 56 arr(or_introl eq_refl))as(_&D&W);rewrite(proj2 M)in D.
assert(Addr:w2n(bo+n2w 56)%w=w2n bo+56)by(apply Yo;pose proof(w2n_lt h);lia).
unfold ordinaryDomain in D;apply pan_globalsProof.in_addresses in D as(i&E&Range).
change(i<3888119741)in Range;change((bo+n2w 56)%w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
apply(f_equal w2n)in E;rewrite Addr,word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in E;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma YcyA {F}(start s t:state 64 F)lower bo arr idx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YKf s bo arr idx ->YKf t bo arr idx.
Proof. intros M B At U P Cut Run O;exact(Ycy8 start s t lower bo arr idx M B At U P Cut Run(Ycy9 _ _ _ _(path_mapped _ _ _ _ M At)O)O). Qed.
End QaZR.
Module Q1F.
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
Import QQ QaL Qdj Q0c Qa1 Qax Qaj Qbc QT QN QGI Qbe QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Local Abbreviation find_body:=(Yh guestFn_htab_find_leaf).
Lemma YcyB {F}(s t:state 64 F)tab key ret:code s=Yi ->FLOOKUP(locals s)(strlit "key")=Some key ->Ya s(strlit "t")tab ->Yep s tab ->evaluate(Yp9,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YaZJ en z tab v eq_refl Empty Call)as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x)in*end.
assert(L:Ya cont(strlit "leaf")(n2w 0))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval]in Tail;rewrite L in Tail.
change(evaluate(panLang.Return YbmY,cont)=(Some(panSem.Return ret),u))in Tail||idtac.
rewrite(evaluate_eqn(panLang.Return _))in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u))in Tail.
now injection Tail.
Qed.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Definition Y3x {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\Yao s ts 32 tab/\Yep s tab.
Lemma YRA {F}(s t:state 64 F)ret:mapped s ->Y3x s ->evaluate(destroy,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros M(ts&tab&Ts& (Slot&Stored) &Empty)Run.
change destroy with(Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 32)])) (match destroy with Dec _ _ _ q=>q|_=>Skip end))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&LoadedValue&Tail& ->).
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold Yl in Stored;rewrite Stored in LoadedValue;injection LoadedValue as<-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in*.
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&old&z&fin&A&L&Get&Rest& ->).
change(extra.OPT_MMAP(eval entry)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply YaT);rewrite T in A.
destruct(eval entry(Var Local(strlit "addr")))as[a|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof L as LL;change(lookup_code(code s)(strlit "htab_get")[ValWord tab;a]=Some(pc,(ls,rt)))in LL;rewrite(proj1 M)in LL;pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity) [ValWord tab;a]pc ls rt LL(set_locals ls(dec_clock entry))z _(proj1 M)Get)as Data.
unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool eqn:Shape in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Get with evaluate(_,?en)=_=>assert(Eq:old=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])by(apply(YcyB en z tab a old(proj1 M));[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Empty|exact Get])end;subst old.
lazymatch type of Rest with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body eval]in Rest;rewrite Miss in Rest.
rewrite(evaluate_eqn(panLang.Return _))in Rest.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals cont)=(Some(panSem.Return ret),fin))in Rest.
injection Rest as _<-;exact Data.
Qed.
End Q1F.
Module QaZS.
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
Import QQ QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QaP Qee Qa0 Qc4 QJ QG QaT.
Definition YcyC(ts tab:word 64):=YbCH(Yja(ts+n2w 32)%w(Word tab)) (Yja(tab+n2w 56)%w(Word(n2w 0))).
Lemma YcyD {F}(start s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->exists ts tab,FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\ memaddrs t(ts+n2w 32)%w/\ holds(YcyC ts tab)(memory t).
Proof.
intros M B At Run;destruct(YPK start s t M B At Run)as(ts&hp&Low&Step&Ts&H&A&Bound&Rows).
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YcRP _ _ _ _ _ row Member Rows)as(tab&stop&Gap& ((Dom&Val) &Size&ks&ns&ord&half&Layout&Head&Root&Rest) &Limit).
change(memory t(ts+n2w 32)%w=Word tab)in Val;change(memory t(tab+n2w 56)%w=Word(n2w 0))in Root.
exists ts,tab;split;[exact Ts|split;[exact Dom|]];split;[|exact(conj Val Root)].
intros a E1 E2;change(a=(ts+n2w 32)%w)in E1;change(a=(tab+n2w 56)%w)in E2;rewrite<-E1 in Val;rewrite<-E2 in Root;rewrite Val in Root;injection Root as Eq;rewrite Eq,Step in Gap;change(w2n ts+72<=0)in Gap;lia.
Qed.
End QaZS.
Module QaZT.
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
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Q6u QjO Qc4 Qai Qa7 Qby Qaf QG Qs8 QcJ Qez QaE QaZR QaZS Qee QaT Qa0 QaP.
Definition YcyE {F}(s:state 64 F) (log hp ts tab:word 64):=FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\memaddrs s(ts+n2w 32)%w/\holds(YcyC ts tab)(memory s) /\ w2n log+YP<=w2n ts/\w2n ts+72<=w2n tab/\w2n tab+88<=w2n hp.
Theorem YcyF {F}(start s t:state 64 F)lower bo arr idx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YFx s bo arr idx ->YFx t bo arr idx/\exists log hp ts storage,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ Yn t hp/\YcyE t log hp ts storage.
Proof.
intros M B At U P Cut Run S;pose proof(YcyA start s t lower bo arr idx M B At U P Cut Run(Ycxf _ _ _ _ S))as Weak.
destruct S as(hp&buf&log&bs&tab&H&Sk&J&Cap&Low&Before&Past&Gap&Fields&Rows).
destruct(Ytx start s t lower M B At U P Cut Run)as(base&Ptr&Ts&Frame).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPK start s t M B At Run)as(owner&stop&Lo&Step&Tx&Q&Al&Span&New).
rewrite Ts in Tx;injection Tx as<-.
destruct Weak as(old&key&b&bt&Oh&Ok&_&_&Out&_).
pose proof(proj1 Rows)as Bs.
assert(Stable:forall k,Y7R k ->keeps_key k Ydx Qc4.fresh_tx_call=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Check;exact(Yap _ _ Closed(_,s)(YJ _ _(proj1 M)_ _ At)Check _ _ Run). }
destruct journal_globals_fixed as[J0 Cap0];assert(Jt:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(Stable _ J0 eq_refl);exact J).
split.
- exists stop,buf,log,bs,tab;split;[exact Q|split;[|split;[exact Jt|split;[rewrite(Stable _ Cap0 eq_refl);exact Cap|split;[exact Low|split;[exact Before|split;[exact Past|split;[exact Gap|split;[exact Out|]]]]]]]]].
+destruct initialized_tail_checked as(_&_&_&_&_&Closed&_);rewrite(Yap _ _ Closed(_,s)(YJ _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydx Qc4.fresh_tx_call=true)_ _ Run);exact Sk.
+apply(YcuM t hp stop bs tab _);[exact(Ycua s t hp hp bs tab _ Frame(N.le_refl _)Rows)|lia].
- set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YcRP _ _ _ _ _ row Member New)as(storage&sz&L& ((Dom&Read) &Size&ks&ns&ord&half&_&_&Root&_) &Limit).
destruct(YcyD start s t M B At Run)as(ts' &tab' &Ts' &_&Cells).
rewrite Ts in Ts';injection Ts' as<-;pose proof(proj1(proj2 Cells))as Val;change(memory t(hp+n2w 32)%w=Word tab')in Val;change(memory t(hp+n2w 32)%w=Word storage)in Read;rewrite Read in Val;injection Val as<-.
destruct Fields as(_&_& (h&P0&Fit&Hi) &_);rewrite H in P0;injection P0 as<-.
exists log,stop,hp,storage;split;[exact Jt|split;[exact Q|]];split;[exact Ts|split;[exact Dom|split;[exact Cells|lia]]].
Qed.
End QaZT.
Module QaZU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qad Qab QaL Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QaNo.
Import alignment.
Import QaL Qa8 Qjt Qau Qmu QaT QbO QcJ QaE Qee QeK Qa0.
Definition YcyG buf log bs bo arr ts storage b n:=journal_output_regions buf log bo arr b n \/ (b=bs/\n=80) \/(b=ts/\n=72) \/(b=storage/\n=88) \/ (b=n2w sourceBase/\n=w2n bs-sourceBase).
Lemma YcyH {F}(s:state 64 F)buf log bs bt bo arr ts hp:Yzf s ts bs bt(journal_output_regions buf log bo arr) ->w2n buf+64<=w2n log ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->w2n(Yab ts(n2w 72))=w2n ts+72 ->records_in_order s ts(Yab ts(n2w 72))hp tx_rows ->exists rd wr storage a d e,Yao s ts 8 rd/\Yao s ts 16 wr/\Yao s ts 32 storage/\ w2n ts+72<=w2n rd/\w2n rd+88<=w2n wr/\w2n wr+88<=w2n storage/\w2n storage+88<=w2n hp/\ Yd6 s hp(YcyG buf log bs bo arr ts storage)[Ynm bt a;Ynm rd d;Ynm wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct Rows as(rd&endr&Rlo&Read&Rtop&wr&endw&Wlo&Write&Wtop&More).
set(r:=Build_record_table 32 20 24 8).
assert(I:List.In r(List.tl(List.tl tx_rows)))by(unfold r;cbn[tx_rows List.In List.tl];tauto).
destruct(YcRP _ _ _ _ _ r I More)as(storage&ends&Slo& (Slot&Sl&_) &Stop).
destruct Read as(Rslot&Rsize&Rt);destruct Write as(Wslot&Wsize&Wt).
destruct(Yclc _ _ _ _ _ Block)as(a&A&AS).
pose proof Block as(_&_&BLow&BGap&BTop&_).
change(w2n YG)with 2701132496 in BLow.
assert(Lr:sourceBase<=w2n rd)by(unfold sourceBase;lia);assert(Lw:sourceBase<=w2n wr)by(unfold sourceBase;lia).
destruct(Yclb _ _ _ _ Rt Lr)as(d&R&_);destruct(Yclb _ _ _ _ Wt Lw)as(e&W&_).
set(block:=Ynm bt a)in*;set(read:=Ynm rd d)in*;set(write:=Ynm wr e)in*.
assert(Span:forall b n,YV block b n ->w2n bt<=w2n b/\w2n b+n<=w2n ts)by(intros;apply(Ydo _ _ _ _ _ A);assumption).
assert(Sr:forall b n,YV read b n ->w2n rd<=w2n b/\w2n b+n<=w2n endr)by(intros;apply(Ydo _ _ _ _ _ R);assumption).
assert(Sw:forall b n,YV write b n ->w2n wr<=w2n b/\w2n b+n<=w2n endw)by(intros;apply(Ydo _ _ _ _ _ W);assumption).
assert(Bbase:sourceBase<=w2n bs)by(unfold sourceBase;lia).
assert(Sbase:w2n(n2w sourceBase:word 64)=sourceBase)by reflexivity.
assert(Ab:Yav(YcyG buf log bs bo arr ts storage)block).
{ intros b n c k[J|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;[exact(AS _ _ _ _ J C)| | | |];destruct(Span c k C);unfold YU;lia. }
assert(Ar:Yav(YcyG buf log bs bo arr ts storage)read).
{ intros b n c k[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;destruct(Sr c k C);unfold YU;lia. }
assert(Aw:Yav(YcyG buf log bs bo arr ts storage)write).
{ intros b n c k[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;destruct(Sw c k C);unfold YU;lia. }
assert(BR:Yav(YV block)read)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sr _ _ Y);left;lia).
assert(BW:Yav(YV block)write)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sw _ _ Y);left;lia).
assert(RW:Yav(YV read)write)by(intros b n c k X Y;destruct(Sr _ _ X);destruct(Sw _ _ Y);left;lia).
exists rd,wr,storage,a,d,e;split;[exact Rslot|split;[exact Wslot|split;[exact Slot|split;[lia|split;[lia|split;[lia|split;[lia|]]]]]]].
split;[intros q[<-|[<-|[<-|[]]]];split;first[apply(Ycla s _ hp block A);lia|apply(Ycla s _ hp read R);lia|apply(Ycla s _ hp write W);lia|assumption]|].
intros p q[<-|[<-|[<-|[]]]][<-|[<-|[<-|[]]]]Ne;first[contradiction|assumption|apply YCO;assumption].
Qed.
End QaZU.
Module QEL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QaT Qae Qad Qab QaL Qat QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qdj Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QeS Qan QaNk QMA QaNl Qmu Q9U QaNn QO3 Q6u QjO Qc4 Qai Qa7 Qby Qaf QG Qs8 QeB QZ QcJ Qez QaE QaZS Qee QaT Qa0 QaP QaZT QbO QaZU Qa8 Qau.
Record withdrawal_addresses:= {w_buf:word 64;w_log:word 64;w_bs:word 64;w_bt:word 64;w_ts:word 64;w_rd:word 64;w_wr:word 64;w_storage:word 64}.
Definition YZc w bo arr:=YcyG(w_buf w)(w_log w)(w_bs w)bo arr(w_ts w)(w_storage w).
Definition withdrawal_tables {F}(s:state 64 F)bo arr idx w:=exists hp a d e,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals s)sk_key=Some(ValWord(w_buf w)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord(w_log w)) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) /\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord(w_bs w)) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord(w_ts w)) /\ 88<=w2n(w_buf w) /\w2n(w_buf w)+64<=w2n(w_log w) /\w2n(w_log w)+YP<=w2n bo/\ w2n bo+88<=w2n arr/\w2n arr+128<=w2n(w_ts w) /\w2n YG<=w2n(w_bs w) /\ w2n(w_bs w)+80<=w2n(w_bt w) /\w2n(w_bt w)+88<=w2n(w_ts w) /\ w2n(w_ts w)+72<=w2n(w_rd w) /\w2n(w_rd w)+88<=w2n(w_wr w) /\ w2n(w_wr w)+88<=w2n(w_storage w) /\w2n(w_storage w)+88<=w2n hp/\ Ypi s bo(w2n arr+128)[(56,arr);(64,idx)] /\Yao s(w_bs w)72(w_bt w) /\ Yao s(w_ts w)8(w_rd w) /\Yao s(w_ts w)16(w_wr w) /\ Yao s(w_ts w)32(w_storage w) /\(Yep s(w_storage w) /\Yl s(w_storage w)24=Word(n2w 0)) /\ (forall b n,journal_output_regions(w_buf w)(w_log w)bo arr b n ->YU b n(w_bs w)80) /\ Yd6 s hp(YZc w bo arr)[Ynm(w_bt w)a;Ynm(w_rd w)d;Ynm(w_wr w)e].
Theorem YcyI {F}(start s t:state 64 F)lower bo arr idx:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YFx s bo arr idx ->exists w,withdrawal_tables t bo arr idx w.
Proof.
intros M B At U P Cut Run S;pose proof(YcyF start s t lower bo arr idx M B At U P Cut Run S)as(Post&_).
destruct S as(hp&buf&log&bs&bt&H&Sk&J&Cap&Low&Key&Past&Gap&Fields&Rows).
destruct(Ytx start s t lower M B At U P Cut Run)as(base&Ptr&Ts&Frame).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YPK start s t M B At Run)as(owner&stop&Lo&Step&Tx&Q&Al&Span&New).
rewrite Ts in Tx;injection Tx as<-.
pose proof(Ycua s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_&_& (h&Ph&Fit&Hi) &_);rewrite H in Ph;injection Ph as<-.
destruct(YcyH t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New)as(rd&wr&storage&a&d&e&Sr&Sw&Ss&LR&LW&LS&Upper&Group).
destruct(YcyD start s t M B At Run)as(ts' &tab&T0&_&_&V0&Root).
rewrite Ts in T0;injection T0 as<-;change(Yl t hp 32=Word tab)in V0;rewrite(proj2 Ss)in V0;injection V0 as<-.
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YcRP _ _ _ _ _ row Member New)as(tab0&frontier&Gap0& ((Dom&Slot) &Size&ks&ns&ord&half&Layout&Head&Empty&Rest) &Limit0).
change(Yl t hp 32=Word tab0)in Slot;rewrite(proj2 Ss)in Slot;injection Slot as<-.
destruct Layout as(_&_&_&_&_&_&_&_&_& (_&Count) &_).
assert(EmptyCount:Yep t storage/\Yl t storage 24=Word(n2w 0))by(exact(conj Root Count)).
destruct Post as(h' &k&j&b&tab&H' &Sk' &J' &Cap' &_&_&_&_&Out&_).
destruct initialized_tail_checked as(_&_&_&_&_&Closed&_).
assert(Sk1:FLOOKUP(globals t)sk_key=Some(ValWord buf))by(rewrite(Yap _ _ Closed(_,s)(YJ _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydx Qc4.fresh_tx_call=true)_ _ Run);exact Sk).
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(Yap _ _ Fixed(_,s)(YJ _ _(proj1 M)_ _ At)(eq_refl:keeps_key(strlit "journal")Ydx Qc4.fresh_tx_call=true)_ _ Run);exact J).
destruct Old as(Bs&Bslot&Floor&Bgap&BTend&Apart&_).
exists(Build_withdrawal_addresses buf log bs bt hp rd wr storage);exists stop,a,d,e.
cbn[w_buf w_log w_bs w_bt w_ts w_rd w_wr w_storage YZc].
pose proof(proj2 Span)as Limit.
repeat first[exact Group|exact EmptyCount|exact Root|exact Apart|split;[assumption|]].
Qed.
End QEL.
Module QhE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qad Qab QaL Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qdj Qhx.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QeS QaNk QMA QaNl Qmu Q9U QaNn QO3 Qby Qs8 QeB QZ Qaa QcJ QaT QaP QaZT QbO QaZU Qa8 Qau QEL QdQ Qhi Qvo Qag.
Definition YxH:=List.map strlit["sk_buf";"journal";"journal_cap";"bs";"ts";"bo"].
Definition Y41 {F}(s t:state 64 F):=forall k,List.In k YxH ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Example setter_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k setter_family)(functions guestAst) &&keeps_key k setter_family(Yh guestFn_htab_set))YxH=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YcyJ {F}(s t:state 64 F)rv:code s=Yi ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->Y41 s t.
Proof. intros C Run k In;pose proof setter_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All k In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,s)C Check _ _ Run). Qed.
Definition header_segment w bo b n:=(b=w_bs w/\n=80) \/(b=w_ts w/\n=72) \/(b=bo/\n=72) \/(b=w_storage w/\n=88).
Definition YcyK {F}(s t:state 64 F)w bo:=forall b n a,header_segment w bo b n ->YC b n a ->memory t a=memory s a.
Lemma YcyL w bo arr b n:header_segment w bo b n ->YZc w bo arr b n.
Proof. intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YZc,YcyG,journal_output_regions,YL8;auto 8. Qed.
Definition YcyM w a d e:=[Ynm(w_bt w)a;Ynm(w_rd w)d;Ynm(w_wr w)e].
Lemma YcyN {F}(s t:state 64 F)bo arr idx w hp next:withdrawal_tables s bo arr idx w ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->Y41 s t ->memaddrs t=memaddrs s ->YcyK s t w bo -> (exists a d e,Yd6 t next(YZc w bo arr)(YcyM w a d e)) ->withdrawal_tables t bo arr idx w.
Proof.
intros(old&aa&dd&ee&Hold&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&Out&Bslot&Rd&Wr&St& (Root&Count) &Sep&Gr)Hp Ht At Span Gl D W(a&d&e&New).
unfold Yn in Hold,Hp;rewrite Hp in Hold;injection Hold as<-.
assert(Word:forall b n i,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->Yl t b i=Yl s b i).
{ intros b n i H Off Bound;unfold Yl;apply(W b n _ H);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Slot:forall b n i v,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->Yao s b i v ->Yao t b i v).
{ intros b n i v H Off Bound(Dom&V);split;[now rewrite D|rewrite(Word b n i H Off Bound);exact V]. }
assert(O:Ypi t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ destruct Out as(Bo&Limit&_&Fields);split;[rewrite(Gl(strlit "bo")ltac:(cbv[YxH List.map List.In];tauto));exact Bo|split;[exact Limit|split;[exists next;split;[exact Ht|lia]|]]].
intros i v In;destruct(Fields _ _ In)as(Sz&X);split;[exact Sz|apply(Slot bo 72 i v);[unfold header_segment;auto|destruct In as[[= <- <-]|[[= <- <-]|[]]];lia|lia|exact X]]. }
assert(B':Yao t(w_bs w)72(w_bt w))by(apply(Slot _ 80);[unfold header_segment;auto|lia|lia|exact Bslot]).
assert(R':Yao t(w_ts w)8(w_rd w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Rd]).
assert(W':Yao t(w_ts w)16(w_wr w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Wr]).
assert(S':Yao t(w_ts w)32(w_storage w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact St]).
assert(E':Yep t(w_storage w))by(unfold Yep;rewrite(Word _ 88 56);[exact Root|unfold header_segment;auto|lia|lia]).
assert(C':Yl t(w_storage w)24=panSem.Word(n2w 0))by(rewrite(Word _ 88 24);[exact Count|unfold header_segment;auto|lia|lia]).
assert(EmptyCount:Yep t(w_storage w) /\Yl t(w_storage w)24=panSem.Word(n2w 0))by(exact(conj E' C')).
exists next,a,d,e;pose proof(proj2 Span)as Top;assert(Limit:w2n(w_storage w)+88<=w2n next)by lia.
repeat first[exact New|exact Sep|exact EmptyCount|exact E'|split;[assumption|]|split;[rewrite Gl by(cbv[YxH sk_key List.map List.In];tauto);assumption|]].
Qed.
End QhE.
Module Qy6.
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
Import Qhf QbY Qab Qbh Qau Qfw Qa8.
Import alignment.
Definition YcyO(r q:table_instance):=Yq r=Yq q/\Yau r=Yau q/\table_stride r=table_stride q.
Lemma YcyP pre r post a:List.Forall2 YcyO(pre++r::post)(pre++YdP r a::post).
Proof.
induction pre as[|h ps IH];cbn[app];constructor;try(red;repeat split;reflexivity);try assumption.
induction post as[|h ps IH];constructor;[red;repeat split;reflexivity|exact IH].
Qed.
Lemma YcyQ(xs ys:list table_instance):forall zs,List.Forall2 YcyO(xs++ys)zs ->exists a b,zs=a++b/\List.Forall2 YcyO xs a/\List.Forall2 YcyO ys b.
Proof.
induction xs as[|h xs IH];intros zs H.
- exists[],zs;split;[reflexivity|split;[constructor|exact H]].
- inversion H as[|p q rest tail B More];subst;destruct(IH tail More)as(a&b& -> &X&Y).
exists(q::a),b;split;[reflexivity|split;[constructor;assumption|exact Y]].
Qed.
Lemma YcyR {F}(s:state 64 F)base specs items:List.Forall2(YaV s base)specs items ->forall ys,List.Forall2 YcyO items ys ->List.Forall2(YaV s base)specs ys.
Proof.
intros H;induction H as[|r p rs ps B More IH];intros ys Eq;inversion Eq;subst;constructor.
- match goal with S:YcyO _ _|- _=>destruct S as(A&L&W);unfold YaV in*;rewrite<-A,<-L,<-W;exact B end.
- apply IH;assumption.
Qed.
Lemma YcyS xs ys:List.Forall2 YcyO xs ys ->map Yq xs=map Yq ys.
Proof. induction 1 as[|p q ps qs(A&_)More IH];[reflexivity|cbn;now rewrite A,IH]. Qed.
End Qy6.
Module Qdl.
Import Qdi Qbl.
Import alignment.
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
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qbh Qau Qfw Qa0 Qd4 Qa8.
Lemma tx_row_compatible r:List.In r tx_rows ->YP5 r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YP5,Ylj;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QcP QbC QbU Qbh QaC.
Definition YaW {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=exists hp old fresh warm,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\ FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\ List.Forall2(YaV s bs)(block_rows++[YaJ])old/\List.Forall2(YaV s tx)tx_rows fresh/\ List.Forall2(YaV s msg)message_access_rows warm/\ Yd6 s hp owns((old++fresh)++warm) /\List.NoDup(map Yq((old++fresh)++warm)) /\ forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma YcyT {F}(s t:state 64 F)bs tx msg fence first hp stop owns:YaW s bs tx msg fence first owns ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp+24<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YaW t bs tx msg fence first(Yaj owns hp stop).
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*destruct(Ycxx s t hp stop stop owns((old++fresh)++warm) []Gr Unique(fun b n O=>proj2(proj2(Bounds b n O)))ltac:(lia)Dom Byte Keep ltac:(cbn;lia))as(G&_).
rewrite app_nil_r in G;split;[exact G|split;[exact Unique|]].
intros b l[O|(-> & ->)];[specialize(Bounds b l O);lia|lia].
Qed.
End Qdl.
Module QoL.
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
Import QN QT QaP Qaa Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM.
Import Qhl Qgv Qd4 Qdj QdN QjA Qj7 Qab.
Import alignment.
Import Qh7.
Import Ql0 Qnx.
Import Qoi Qoj.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QnE Qat Qd6 QaL Qpc Qe2 Qmw Qh3 QnP Qo2 Qna Qli Qm0 QkS QZ QPQ QjC Qgm Qa8 Qwo.
Theorem Yma {F}(s t:state 64 F)hp stop tab size stride lanes a:YYY s hp tab size stride a ->w2n hp<=w2n stop ->Ylj size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s -> (forall b n cell,YIm tab stride a b n ->YC b n cell ->memory t cell=memory s cell) ->YYY t stop tab size stride a.
Proof.
intros(Min&Al&An&Ao&End&pos&next&live&slots&Layout&Head&Pool&Balance&Nx&Bound&Shape)Grow Width Step Dom Endian Same.
set(ks:=array_keys a)in*;set(ns:=array_nodes a)in*;set(ord:=array_order a)in*;set(cap:=Yc5 a)in*.
change(forall b n cell,Ytg tab ks ns ord cap stride b n ->YC b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yao s tab off v ->Yao t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yl;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YC;rewrite Yo by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(Yb1 ns i(n2w off))=memory s(Yb1 ns i(n2w off))).
{ intros i off Valid O;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YC;rewrite(Ysb ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(Yb1 ns i(n2w off))=memory s(Yb1 ns i(n2w off)))by(intros;eapply AnyNode;auto).
split;[exact Min|split;[exact Al|split;[exact An|split;[exact Ao|split;[change(w2n ord+(cap+1)*8<=w2n stop);lia|]]]]].
exists pos,next,live,slots;split.
- pose proof(proj1 Layout)as Range;unfold YdQ;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+split.
*destruct Pool as(H&U&All&Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(YcTw s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
*split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Zero&Empty&None)|(Pos&root&tag&Idx&Part&Prefix)].
{ left;split;[exact Zero|split;[|exact None]];unfold Yep,Yl in*.
rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|unfold YC;rewrite Yo by(pose proof(w2n_lt ns);lia);lia]. }
right;split;[exact Pos|exists root,tag].
{ change(YvE t tab ns ord root size pos cap live tag(fun i=>Qm0.slot_address ks i stride)).
pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(Y2A s t ns ns root _ cap live tag Tree);intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YC;rewrite(YOL ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:YqH s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(YbbS s t ns ns bits live tag Tree0(fun i=>Qm0.slot_address ks i stride)(fun i=>Qm0.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Yk5;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(YbmH ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:Qm0.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qm0.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold Yc6,Yh4,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
Qed.
End QoL.
Module QaZV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QQT QaJc QaJd Qbu.
Definition YVV(m:YEE)tab leaf:=let nodes:=Y8 m tab 40 in let pos:=theWord(m(Yb1 nodes leaf(n2w 16)))in let last:=(Y8 m tab 24-n2w 1)%w in YR3(YcBa m tab nodes pos last)(tab+n2w 24)%w last.
Lemma YcyU m tab leaf:Y8(YVV m tab leaf)tab 24=(Y8 m tab 24-n2w 1)%w.
Proof. unfold YVV,Y8;rewrite put_at;reflexivity. Qed.
Lemma YcyV m tab nodes leaf: (tab+n2w 24)%w<>Yb1 nodes leaf(n2w 0) ->Y8(YYk m tab nodes leaf)tab 24=Y8 m tab 24.
Proof. intro Away;unfold Y8,YYk;rewrite YyQ by frame_offsets;rewrite YyQ by exact Away;reflexivity. Qed.
Lemma YcyW(w:word 64):0<w2n w ->w2n(w-n2w 1)%w<w2n w.
Proof. intro H;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n w);lia);change(w2n w-1<w2n w);lia. Qed.
End QaZV.
Module QaZW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJb QQT QaJc QaJd QaJj Qbu QaJl QaZV QaJo QCu.
Lemma YcyX m tab nodes parent grand sibling cap:Ywe tab nodes cap ->w2n parent<=cap ->w2n grand<=cap ->w2n sibling<=cap ->Y8(YcBP m tab nodes parent grand sibling)tab 24=Y8 m tab 24.
Proof.
intros Sep P G S.
assert(Apart:forall i off,w2n i<=cap ->w2n off<32 ->(tab+n2w 24)%w<>Yb1 nodes i off).
{ intros i off B O;exact(YAi tab nodes cap i off 24 Sep B O ltac:(reflexivity)). }
unfold Y8,YcBP;rewrite YyQ by frame_offsets;rewrite YyQ by(apply Apart;[exact P|reflexivity]).
rewrite YyQ;[rewrite YyQ by(apply Apart;[exact S|reflexivity]);reflexivity|].
unfold YcBM;destruct(bool_decide(grand=n2w 0));[frame_offsets|destruct(bool_decide _);apply Apart;[exact G|reflexivity|exact G|reflexivity]].
Qed.
Definition YcyY m nodes leaf cap:=let p:=Ygl m nodes leaf 0 in let g:=Ygl m nodes p 0 in let l:=Ygl m nodes p 8 in let sib:=if bool_decide(l=leaf)then Ygl m nodes p 16 else l in w2n p<=cap/\w2n g<=cap/\w2n sib<=cap.
Theorem YcyZ m tab leaf cap:let nodes:=Y8 m tab 40 in let ready:=YVV m tab leaf in Ywe tab nodes cap ->w2n leaf<=cap -> (leaf<>Y8 ready tab 56 ->YcyY ready nodes leaf cap) ->Y8(YIP m tab leaf)tab 24=(Y8 m tab 24-n2w 1)%w.
Proof.
intros nodes ready Sep B Path.
assert(A:(tab+n2w 24)%w<>Yb1 nodes leaf(n2w 0))by(apply(YAi tab nodes cap leaf(n2w 0)24 Sep B);reflexivity).
change(Y8(YcBd ready tab nodes leaf)tab 24=(Y8 m tab 24-n2w 1)%w).
unfold YcBd;destruct(bool_decide(leaf=Y8 ready tab 56))eqn:R.
- rewrite YcyV by exact A;unfold Y8 at 1;rewrite YyQ by frame_offsets;apply YcyU.
- assert(D:leaf<>Y8 ready tab 56)by(intro Eq;assert(bool_decide(leaf=Y8 ready tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P&G&S);unfold YcBT;rewrite YcyV by exact A.
rewrite(YcyX _ _ _ _ _ _ cap Sep P G S);apply YcyU.
Qed.
End QaZW.
Module QUR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJd QeM Qbu QaZV QaJo QaJi QCu Qmw Qae QaZW.
Lemma Ycya tab nodes order cap:YmX tab nodes order cap ->Ywe tab nodes cap.
Proof. intros(A&B&C);unfold Ywe;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]. Qed.
Lemma Ycyb m tab leaf cap i off:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in let moved:=theWord(m(YfR order last))in YmX tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->Ygl(YVV m tab leaf)nodes i off=Ygl m nodes i off \/ (off=16/\Ygl(YVV m tab leaf)nodes i off=pos).
Proof.
intros nodes order pos last moved R P M I O.
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
pose proof(YAi tab nodes cap i(n2w off)24(Ycya _ _ _ _ R)I ltac:(lia)ltac:(lia))as Away.
destruct(YbXk _ _ _ _ _ _ _ _ R I M P O)as(Order&Lane).
unfold YVV;fold nodes last;change(theWord(m(Yb1 nodes leaf(n2w 16))))with pos.
unfold Ygl;rewrite YyQ by congruence.
unfold YcBa;fold order moved;unfold YcBY;destruct(bool_decide(pos=last));[auto|].
destruct(classical_dec(Yb1 nodes i(n2w off)=Yb1 nodes moved(n2w 16)))as[Eq|Ne].
- right;assert(H:off=16)by(destruct(N.eq_dec off 16);[auto|exfalso;exact(Lane n Eq)]);split;[exact H|rewrite Eq,put_at;reflexivity].
- rewrite YyQ by exact Ne;rewrite YyQ by exact Order;auto.
Qed.
Theorem Ycyc m tab leaf cap:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in YmX tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(YfR order last)))<=cap ->w2n leaf<=cap ->YcyY m nodes leaf cap ->YcyY(YVV m tab leaf)nodes leaf cap.
Proof.
intros nodes order pos last R P M L Bound.
assert(V:forall i off,w2n i<=cap ->off<32 ->off<>16 ->Ygl(YVV m tab leaf)nodes i off=Ygl m nodes i off).
{ intros i off I O Ne;destruct(Ycyb m tab leaf cap i off R P M I O)as[E|[E _]];[exact E|contradiction]. }
unfold YcyY in*;cbv zeta in*;rewrite(V leaf 0 L ltac:(lia)ltac:(lia)).
set(p:=Ygl m nodes leaf 0)in*;destruct Bound as(Parent&Grand&Sibling).
rewrite(V p 0 Parent ltac:(lia)ltac:(lia)),(V p 8 Parent ltac:(lia)ltac:(lia)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(Ygl m nodes p 8=leaf));[|exact Sibling].
destruct(Ycyb m tab leaf cap p 16 R P M Parent ltac:(lia))as[E|[_ E]];fold nodes in E;rewrite E;assumption.
Qed.
End QUR.
Module QaZX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJd QeM Qbu QaJl QaZV QaJo QaJi QCu Qmw Qae QaZW QUR Qlj Qaa.
Lemma Ycyd m tab leaf cap:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in YmX tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(YfR order last)))<=cap ->Y8(YVV m tab leaf)tab 56=Y8 m tab 56.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(YfR order last)))in*.
pose proof(YAi tab nodes cap moved(n2w 16)56(Ycya _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as A.
destruct R as(T&N&O).
assert(B:(tab+n2w 56)%w<>YfR order pos).
{ intro E;apply(f_equal w2n)in E;rewrite(YOL _ _ _ O P),Yo in E;pose proof(w2n_lt order);lia. }
unfold YVV;fold nodes last;change(theWord(m(Yb1 nodes leaf(n2w 16))))with pos.
unfold Y8 at 1;rewrite YyQ by frame_offsets;unfold YcBa;fold order moved;unfold YcBY;destruct(bool_decide(pos=last));[reflexivity|rewrite YyQ by exact A;rewrite YyQ by exact B;reflexivity].
Qed.
Theorem Ycye {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:YDZ s tab nodes order root bytes current cap live tag ->live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->Y8(YIP(memory s)tab leaf)tab 24=(current-n2w 1)%w.
Proof.
intros(R&C&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots)L Tag Pos.
assert(N:Y8(memory s)tab 40=nodes)by(unfold Y8,Yl in*;rewrite Nodes;reflexivity).
assert(O:Y8(memory s)tab 48=order)by(unfold Y8,Yl in*;rewrite Ord;reflexivity).
assert(K:Y8(memory s)tab 24=current)by(unfold Y8,Yl in*;rewrite Count;reflexivity).
assert(H:Y8(memory s)tab 56=root)by(unfold Y8,Yl in*;rewrite Root;reflexivity).
pose proof Tree as(_&_&Idx&Leaves);destruct(Leaves leaf L Tag)as(P&_).
pose proof(YcyW current Pos)as Last.
destruct(Slots _ Last)as(moved&Cell&LiveMoved).
assert(M:w2n(theWord(memory s(YfR order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx moved LiveMoved)).
assert(PP:w2n(Ygl(memory s)nodes leaf 16)<=cap)by exact P.
rewrite<-K;eapply YcyZ with(cap:=cap);rewrite ?N.
- exact(Ycya _ _ _ _ R).
- exact(Idx leaf L).
- intro Nonroot.
assert(A:Y8(YVV(memory s)tab leaf)tab 56=root).
{ rewrite<-H;apply(Ycyd _ _ _ cap);rewrite ?N,?O,?K;assumption. }
rewrite A in Nonroot;rewrite<-N;apply(Ycyc _ _ _ cap);rewrite ?N,?O,?K;try assumption.
+exact(Idx leaf L).
+exact(YbXv s nodes root _ cap live tag leaf Tree L Tag Nonroot).
Qed.
End QaZX.
Module QaZY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJb QQT QaJc QaJd QaJi QaJe QaZV Qbu QaJj QaJl QeM.
Definition Ycyf(m:YEE)tab nodes leaf:list(word 64):=let p:=YcBV m nodes leaf in let g:=YcBV m nodes p in let sib:=YcBW m nodes leaf p in let addr:=Yb1 nodes sib(n2w 0)in let branch:=if bool_decide(leaf=Y8 m tab 56)then[(tab+n2w 56)%w]else[addr;YcBM(YR3 m addr g)tab nodes p g;Yb1 nodes p(n2w 0);(tab+n2w 72)%w]in Yb1 nodes leaf(n2w 0)::(tab+n2w 72)%w::branch.
Lemma Ycyg m tab nodes leaf cell:~List.In cell(Ycyf m tab nodes leaf) ->YcBd m tab nodes leaf cell=m cell.
Proof.
unfold Ycyf,YcBd;cbv zeta;destruct(bool_decide(leaf=Y8 m tab 56));cbn[List.In];intro Apart.
- unfold YYk;repeat(rewrite YyQ by(intuition congruence));reflexivity.
- unfold YcBT,YYk,YcBP,YcBV,YcBW in*;repeat(rewrite YyQ by(intuition congruence));reflexivity.
Qed.
Definition Ycyh(m:YEE)tab leaf:list(word 64):=let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let last:=(Y8 m tab 24-n2w 1)%w in let pos:=theWord(m(Yb1 nodes leaf(n2w 16)))in let moved:=theWord(m(YfR order last))in let shuffle:=if bool_decide(pos=last)then[]else[YfR order pos;Yb1 nodes moved(n2w 16)]in(tab+n2w 24)%w::(shuffle++Ycyf(YVV m tab leaf)tab nodes leaf).
Lemma Ycyi m tab leaf cell:~List.In cell(Ycyh m tab leaf) ->YIP m tab leaf cell=m cell.
Proof.
set(nodes:=Y8 m tab 40);set(order:=Y8 m tab 48);set(last:=(Y8 m tab 24-n2w 1)%w);set(pos:=theWord(m(Yb1 nodes leaf(n2w 16))));set(moved:=theWord(m(YfR order last))).
set(ready:=YVV m tab leaf).
unfold Ycyh;fold nodes order last pos moved ready;cbn[List.In];rewrite List.in_app_iff;intro Apart.
change(YcBd ready tab nodes leaf cell=m cell);rewrite Ycyg by tauto.
change(YR3(YcBY m nodes order pos last moved)(tab+n2w 24)%w last cell=m cell).
rewrite YyQ by(intuition congruence).
unfold YcBY;destruct(bool_decide(pos=last));[reflexivity|].
cbn[List.In]in Apart;repeat(rewrite YyQ by(intuition congruence));reflexivity.
Qed.
End QaZY.
Module Q0M.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QQT QeM Qbu QaJl QaZV QaJo Qae QaZW QUR Qlj QaZX QaZY QaP.
Definition Ycyj tab nodes order cap(a:word 64):Prop:= (exists off, (off=24 \/off=56 \/off=72) /\a=(tab+n2w off)%w) \/ (exists(i:word 64)off,w2n i<=cap/\(off=0 \/off=8 \/off=16) /\a=Yb1 nodes i(n2w off)) \/ (exists i,w2n i<=cap/\a=YfR order i).
Lemma journal_header tab nodes order cap off:off=24 \/off=56 \/off=72 ->Ycyj tab nodes order cap(tab+n2w off)%w.
Proof. intro H;left;exists off;auto. Qed.
Lemma Ycyk tab nodes order cap i off:w2n i<=cap ->off=0 \/off=8 \/off=16 ->Ycyj tab nodes order cap(Yb1 nodes i(n2w off)).
Proof. intros I O;right;left;exists i,off;auto. Qed.
Lemma Ycyl m tab nodes order leaf cap:w2n leaf<=cap ->(leaf<>Y8 m tab 56 ->YcyY m nodes leaf cap) ->List.Forall(Ycyj tab nodes order cap)(Ycyf m tab nodes leaf).
Proof.
intros L Path;unfold Ycyf;cbv zeta.
constructor;[apply Ycyk;auto|constructor;[apply journal_header;auto|]].
destruct(bool_decide(leaf=Y8 m tab 56))eqn:E.
- constructor;[apply journal_header;auto|constructor].
- assert(D:leaf<>Y8 m tab 56)by(intro Eq;assert(bool_decide(leaf=Y8 m tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P&G&S).
constructor;[apply Ycyk;[exact S|auto]|].
constructor.
+unfold YcBM;lazymatch goal with|- Ycyj _ _ _ _(if ?g then _ else _)=>destruct g end;[apply journal_header;auto|].
lazymatch goal with|- Ycyj _ _ _ _(if ?b then _ else _)=>destruct b end;apply Ycyk;first[exact G|auto].
+constructor;[apply Ycyk;[exact P|auto]|constructor;[apply journal_header;auto|constructor]].
Qed.
Theorem Ycym m tab leaf cap:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in YmX tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(YfR order last)))<=cap ->w2n leaf<=cap ->(leaf<>Y8 m tab 56 ->YcyY m nodes leaf cap) ->YvZ(Ycyj tab nodes order cap)m(YIP m tab leaf).
Proof.
intros nodes order pos last R P M L Path.
assert(H:Y8(YVV m tab leaf)tab 56=Y8 m tab 56)by(exact(Ycyd _ _ _ cap R P M)).
assert(B:forall cell,List.In cell(Ycyh m tab leaf) ->Ycyj tab nodes order cap cell).
{ apply List.Forall_forall;unfold Ycyh;fold nodes order last;change(theWord(m(Yb1 nodes leaf(n2w 16))))with pos.
constructor;[apply journal_header;auto|];apply List.Forall_app;split.
- destruct(bool_decide(pos=last));[constructor|constructor].
+right;right;exists pos;auto.
+constructor;[apply Ycyk;[exact M|auto]|constructor].
- apply Ycyl;[exact L|rewrite H;intro D;exact(Ycyc _ _ _ cap R P M L(Path D))]. }
intros a Away;apply Ycyi;intro In;exact(Away(B a In)).
Qed.
Theorem Ycyn {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf(frame:heap_assertion):YDZ s tab nodes order root bytes current cap live tag ->live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->YiA(cells frame)(Ycyj tab nodes order cap) ->holds frame(memory s) ->holds frame(YIP(memory s)tab leaf).
Proof.
intros T L Tag Pos Sep Held;eapply(Y5J frame(Ycyj tab nodes order cap) (memory s));[|exact Sep|exact Held].
pose proof T as(R&_&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots).
assert(N:Y8(memory s)tab 40=nodes)by(unfold Y8,Yl in*;rewrite Nodes;reflexivity).
assert(O:Y8(memory s)tab 48=order)by(unfold Y8,Yl in*;rewrite Ord;reflexivity).
assert(K:Y8(memory s)tab 24=current)by(unfold Y8,Yl in*;rewrite Count;reflexivity).
assert(H:Y8(memory s)tab 56=root)by(unfold Y8,Yl in*;rewrite Root;reflexivity).
pose proof Tree as(_&_&Idx&Leaves);destruct(Leaves leaf L Tag)as(P&_).
destruct(Slots _(YcyW current Pos))as(moved&Cell&LiveMoved).
rewrite<-N,<-O;apply Ycym;rewrite ?N,?O,?H,?K;try assumption.
- rewrite Cell;exact(Idx moved LiveMoved).
- exact(Idx leaf L).
- exact(YbXv s nodes root _ cap live tag leaf Tree L Tag).
Qed.
End Q0M.
Module QaZZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QQT Qbu QaJl QaJr QaJo.
Fixpoint covered_lookup_leaves(depth:nat)(m:YEE)nodes bits(accept:word 64->Prop)i:Prop:=if bool_decide(i=n2w 0)then True else if bool_decide(Ygl m nodes i 24=bits)then accept i else match depth with O=>False|S d=>covered_lookup_leaves d m nodes bits accept(Ygl m nodes i 8) /\ covered_lookup_leaves d m nodes bits accept(Ygl m nodes i 16)end.
Lemma Ycyo depth m nodes bits(accept:word 64->Prop)(visit:word 64->option nat)budget:forall i,covered_lookup_leaves depth m nodes bits accept i -> (forall leaf,accept leaf ->exists n,visit leaf=Some n/\(n<=budget)%nat) ->exists n,lookup_max depth m nodes bits visit i=Some n/\(n<=budget)%nat.
Proof.
induction depth as[|d IH];intros i Cover Pay;cbn[covered_lookup_leaves]in Cover;cbn[lookup_max];destruct(bool_decide(i=n2w 0));try(exists O;split;[reflexivity|lia]);destruct(bool_decide(Ygl m nodes i 24=bits));try exact(Pay i Cover);try contradiction.
destruct Cover as(L&R);destruct(IH _ L Pay)as(a&A&LA);destruct(IH _ R Pay)as(b&B&LB).
rewrite A,B;exists(Nat.max a b);split;[reflexivity|lia].
Qed.
Theorem Ycyp depth tab saved(Inv:YEE->Prop): (forall m,Inv m ->w2n saved<w2n(Y8 m tab 24) ->covered_lookup_leaves depth m(Y8 m tab 40)((Y8 m tab 0)*n2w 8)%w(fun leaf=>Inv(YIP m tab leaf) /\ w2n(Y8(YIP m tab leaf)tab 24)<w2n(Y8 m tab 24)) (Y8 m tab 56)) ->forall fuel m,Inv m ->(N.to_nat(w2n(Y8 m tab 24)-w2n saved)<=fuel)%nat ->exists n,rollback_pass_bound fuel depth m tab saved=Some n/\N.of_nat n<=w2n(Y8 m tab 24)-w2n saved.
Proof.
intros Preserve;induction fuel as[|fuel IH];intros m Good Fit;cbn[rollback_pass_bound].
all:destruct(w2n(Y8 m tab 24)<=?w2n saved)eqn:Stop;[exists O;split;[reflexivity|lia]|apply N.leb_gt in Stop].
- lia.
- destruct(Ycyo depth m(Y8 m tab 40)((Y8 m tab 0)*n2w 8)%w _(fun leaf=>rollback_pass_bound fuel depth(YIP m tab leaf)tab saved) (N.to_nat(w2n(Y8 m tab 24)-w2n saved)-1)%nat _(Preserve m Good Stop))as(n&Run&Bound).
+intros leaf(New&Drop);destruct(IH(YIP m tab leaf)New ltac:(lia))as(k&R&K).
exists k;split;[exact R|lia].
+rewrite Run;exists(S n);split;[reflexivity|lia].
Qed.
End QaZZ.
Module QaZa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qbe QaR QfR Qqm QJ QaJo QaZZ Qh3.
Lemma Y4y {F} (s:state 64 F)nodes i off w:Ylz s nodes i off w ->Ygl(memory s)nodes i off=w.
Proof. intros[H _];unfold Ygl,YfQ in*;rewrite H;reflexivity. Qed.
Theorem Ycyq {F} (s:state 64 F)nodes bits live tag(accept:word 64->Prop):YqH s nodes bits live tag -> (forall i,live i ->tag i=bits ->accept i) ->forall depth i,live i ->w2n bits-w2n(tag i)<=N.of_nat depth ->covered_lookup_leaves depth(memory s)nodes bits accept i.
Proof.
intros Ordered Pay;induction depth as[|d IH];intros i L Room;destruct(Ordered i L)as(T&Le&Branch);cbn[covered_lookup_leaves];destruct(bool_decide(i=n2w 0));try exact I;rewrite(Y4y _ _ _ _ _ T);destruct(bool_decide(tag i=bits))eqn:E;try solve[exact(Pay i L(proj1(bool_decide_spec _)E))].
all:assert(D:tag i<>bits)by(intro Eq;assert(bool_decide(tag i=bits)=true)by(apply bool_decide_spec;exact Eq);congruence).
all:destruct(Branch D)as(l&h&A&B&LL&HH&U&V).
- destruct(Ordered l LL)as(_&Bound&_);lia.
- rewrite(Y4y _ _ _ _ _ A),(Y4y _ _ _ _ _ B);split;apply IH;auto;lia.
Qed.
End QaZa.
Module QaZb.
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
Import Qmk QaR QfR Qqm QJ Qbu QaJl QaJo Qlj QaP Q0M QaJm QaJp QaZa QaZZ.
Lemma Ycyr depth m nodes bits test i:covered_lookup_leaves depth m nodes bits(fun leaf=>test leaf=true)i ->check_lookup_tree depth m nodes bits test i=true.
Proof.
revert i;induction depth as[|d IH];intro i;cbn[covered_lookup_leaves check_lookup_tree];destruct(bool_decide(i=n2w 0));try reflexivity;destruct(bool_decide(Ygl m nodes i 24=bits));try tauto.
intros[A B];apply Bool.andb_true_iff;auto.
Qed.
Theorem Ycys {F}(s t:state 64 F)tab nodes order root bytes current cap live tag:YDZ s tab nodes order root bytes current cap live tag ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists leaf,live leaf/\tag leaf=(bytes*n2w 8)%w/\leaf<>n2w 0/\memory t=YIP(memory s)tab leaf.
Proof.
intros T C Table Run;destruct(YcBl s t tab C Table Run)as(u&v&leaf&Tab&Frame&NZ&Find&Effect).
assert(M:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
pose proof T as(_&_& [_ Bytes] &_& [_ Nodes] &_& [_ Root] & (Ord&Live&_) &_).
set(bits:=(bytes*n2w 8)%w).
set(test:=fun i:word 64=>if classical_dec(live i/\tag i=bits)then true else false).
assert(Chk:YcBs(N.to_nat(w2n bits))(memory u)tab test=true).
{ rewrite M;unfold YcBs,Y8;unfold Yl in Bytes,Nodes,Root;rewrite Bytes,Nodes,Root.
apply Ycyr;eapply(Ycyq s nodes bits live tag(fun leaf=>test leaf=true)Ord);[|exact Live|lia].
intros i L H;unfold test;destruct(classical_dec _);tauto. }
destruct(YcBt u v tab _ _ test Tab Chk Find)as(i&V& [Z|Test]);injection V as<-;[contradiction|].
unfold test in Test;destruct(classical_dec(live leaf/\tag leaf=bits))as[[L T']|Bad];[exists leaf;auto|discriminate].
Qed.
Theorem Ycyt {F}(s t:state 64 F)tab nodes order root bytes current cap live tag(p:heap_assertion):YDZ s tab nodes order root bytes current cap live tag ->0<w2n current ->code s=Yi ->Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->YiA(cells p)(Ycyj tab nodes order cap) ->holds p(memory s) ->holds p(memory t).
Proof.
intros T Positive Code Tab Run Sep H;destruct(Ycys _ _ _ _ _ _ _ _ _ _ _ T Code Tab Run)as(i&L&Leaf&_& ->).
exact(Ycyn s tab nodes order root bytes current cap live tag i p T L Leaf Positive Sep H).
Qed.
End QaZb.
Module Qkv.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qad.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qhf QbY Qab Qbh Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QcP QbG Qhk QbC Qcq QhE Qdi Qy6.
Theorem Ycyu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya3 t bs pl rows n bo arr tx log builder/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros owns(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)Member Slot M T K V Fit Query Run.
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaV s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Ycxt s t hp owns pre item post key value ret Group Unique Bounds ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyJ s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yy)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(YcyP pre item post a)as Same;rewrite<-ListEq in Same.
destruct(YcyQ old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(YcyR t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(YcyR t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+rewrite<-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Theorem Ycyv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:let owns:=YdF(YbC bs pl rows n log bo arr builder tx)tx in Ya3 s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ya3 t bs pl rows n bo arr tx log builder/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof. exact(Ycyu s t bs pl rows n bo arr tx log builder false row tab key value ret). Qed.
End Qkv.
Module QaZc.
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
Import QaD QU Qbe Qec Qh4 QQ Qax QJ Qab Qfn QN Qlp Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycyw:=copy_call(Var Local(strlit "kc"))(Var Local(strlit "key"))(Var Local(strlit "klen")).
Definition Ycyx Ycyy:=DecCall(strlit "kc")One(strlit "alloc")[Var Local(strlit "klen")](Seq Ycyw Ycyy).
Lemma Ycyz {F} Ycyy root(start s t:state 64 F)hp bytes ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "klen")bytes ->reached root start(Ycyx Ycyy)s ->evaluate(Ycyx Ycyy,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start Ycyy z/\evaluate(Ycyy,z)=(Some(panSem.Return ret),fin) /\ Yj t=Yj fin/\clock t=clock fin/\locals z=locals s|+(strlit "kc",ValWord hp) /\ (globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes)) /\forall a,w2n a+8<=w2n hp \/w2n hp+w2n bytes<=w2n a ->memory z a=memory s a) /\memaddrs z=memaddrs s/\be z=be s/\ w2n hp+w2n bytes<=w2n(Yab hp bytes)<=w2n Yy.
Proof.
intros M Hp Fit Size At Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&fin&Args&L&Enter&Alloc&Next&Body&Frame&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "klen")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),YeA in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdX st mid bytes v(proj1 M)eq_refl Alloc)as(base&Ptr&Room&Limit& -> &Mem&G)end.
change(Yn s base)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
change(evaluate(Seq Ycyw Ycyy,en)=(Some(panSem.Return ret),fin))in Body.
destruct(YaE Ycyw Ycyy en fin ret eq_refl Body)as(z&Copy&Tail).
assert(Dst:Ya en(strlit "kc")hp)by(apply YaT).
assert(N:Ya en(strlit "klen")bytes)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Size).
assert(C:code en=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
destruct(Qh4.copy_call_range en z(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)C Dst ltac:(rewrite n2w_w2n;exact N)ltac:(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yab hp bytes));lia)Copy)as(Lz&W).
assert(Gz:globals z=globals en)by(exact(globals_check_sound _ YB0 Ycyw eq_refl en z _ C Copy)).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dm&_&Bm&_);destruct(evaluate_invariants _ _ _ _ Copy)as(Dz&_&Bz&_).
exists z,fin;split;[eapply reached_child;[exact Next|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Frame|split;[exact Cl|split;[exact Lz|]]]]].
split;[split;[rewrite Gz;exact G|intros a Outside;rewrite(W a Outside);change(memory mid a=memory s a);now rewrite Mem]|split;[rewrite Dz;exact Dm|split;[rewrite Bz;exact Bm|auto]]].
Qed.
End QaZc.
Module QaZd.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qab.
Section ReturningInvariant.
Context {F}(start:state 64 F) (lower:N)(output:state 64 F->Prop).
Local Abbreviation root:=QG.entry_call.
Hypothesis same_data:forall(s t:state 64 F),memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->output s ->output t.
Lemma inv_frame(s t:state 64 F):Yj t=Yj s ->output s ->output t.
Proof. intros E H;apply(same_data s t);try exact H;[exact(f_equal memory E)|exact(f_equal globals E)|exact(f_equal memaddrs E)|exact(f_equal be E)]. Qed.
End ReturningInvariant.
End QaZd.
Module QUu.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbP Qoz QbF QTO QbV QfV Qbv Qak.
Import Parameters.
Import QN QU QJ Qaf QfV Qbv Qoz QbF QG QbV QaNc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QdV QbL.
Import extra.
Example actual_system_out_bind:Ybfp=YhS/\Ybfp=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Ybfo.
Proof. split;reflexivity. Qed.
Theorem Ycz0 {F}(start before:state 64 F)out:code start=Yi ->reached QG.entry_call start YeJ before ->Ya before(strlit "out")out ->exists caller entry returned msg,reached QG.entry_call start YhS caller/\Ya caller(strlit "m")msg/\ reached QG.entry_call start Ybe entry/\Ya entry(strlit "msg")msg/\ evaluate(Ybe,entry)=(Some(panSem.Return(ValWord out)),returned) /\ Yj entry=Yj caller/\memory before=memory returned/\clock before=clock returned/\clock entry<clock caller.
Proof.
intros C P0 Out;destruct system_output_ancestry as(_&SeqC&Bind).
destruct(YkT _ _ _ _ _ SeqC C P0 eq_refl)as(cont&P1&X1).
destruct(YkT _ _ _ _ _ Bind C P1 eq_refl)as(call&P2&X2).
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1)as[[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
rewrite(proj2 actual_system_out_bind)in X2.
pose proof(YJ _ _ C _ _ P2)as Cc.
destruct(YcTA _ _ _ _ _ _ _ _ X2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
{ destruct Entry as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl L)as Eq;exact(False_rect _(system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl Look)as ->.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "m"))as[v|]eqn:M in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite Cc,output_wrapper_decl in Look;destruct(_&&_)%bool eqn:Ok in Look;[injection Look as Loc Shape|discriminate Look].
apply andb_true_iff in Ok as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' b b' Eq Rem];subst.
destruct(YfD v(eq_sym Eq))as[msg ->].
unfold Ya in Out;cbn[set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as<-.
lazymatch type of Exec with evaluate(_,?st)=_=>exists call,st,returned,msg end.
split;[rewrite<-(proj1 actual_system_out_bind);exact P2|split;[exact M|split]].
- rewrite(proj2 actual_system_out_bind)in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
- repeat split;try reflexivity;try exact Exec;cbn[set_locals clock dec_clock set_clock];lia.
Qed.
End QUu.
Module QqK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhS QaM QdV QaX QZ Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QjV Qdy.
Definition system_fields:=match YbSq with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YN6 system_fields.
Import QaJ QsD QCU QsR QsJ QjY QbH Qyf Qai Qac Qbx.
Theorem YJC {F}(start last:state 64 F)msg lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YhS last ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->exists ptr,sourceBase<=w2n ptr/\YpK last msg/\Yl last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(YcRR start last C Site)as(sys&mid&ex&ef&ptr&ev&mark&after&Root&Route&_&_&_&Target&_).
destruct(YcRs start sys ptr C Root Target)as(key&Member&Actual).
destruct(YcRv start sys key Map0 B Root Member)as(other&G&Low&Floor);rewrite Actual in G;injection G as<-.
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YJ _ _ C _ _ Root)Route);exact Target. }
destruct(YeW _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdH _ _ _ _ _ Steps)as Reach.
pose proof(Yay _ _ _ _ Reach)as Order.
pose proof(YLY start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Ym5 _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbT2),(proj2 YbT2)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YbSg st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcRX ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exists ptr;auto.
Qed.
End QqK.
Module QxA.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX QZ Qa3 Qax Qa6 Qgq Qar Qad QhT QpZ Qaa Qbb Qbv QbL.
Import Parameters.
Import lemmas.
Import Qpl QjV Qdy.
Lemma Y7p {F} mark goal(u:state 64 F)p s:caller_path mark goal u p s ->follows_route(spine_route mark p)p s goal u.
Proof.
intro Path;induction Path.
- destruct goal;cbn[spine_route];rewrite H;split;reflexivity.
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply dec_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply seq_right_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply continuation_run;eassumption|exact IHPath]].
Qed.
Local Opaque YdR evaluate guestAst Yi.
Lemma YR1 {F}(s t:state 64 F)q msg ptr:code s=Yi ->Ya s(strlit "msg")msg ->YpK s msg ->Yl s msg 24=panSem.Word ptr ->follows_route Ypo YhK s q t ->q=YdR/\Ya t(strlit "msg")msg/\Yl t msg 24=panSem.Word ptr/\ exists out,Ya t(strlit "out")out/\w2n out+96<=w2n Yy.
Proof.
intros C Msg(hp&fp&sp&P&O&End)Gas H;rewrite YbSc in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbSb in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,YeA in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YAC _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbSa in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbSY,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YQv st u(loc "out")(Const(n2w 96))hp 96 Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbSZ in Decl;inversion Decl;subst;split;[reflexivity|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+split.
*unfold Yl in Gas|-*;cbn[set_var set_locals memory];rewrite Clean.
-- cbn[set_var set_locals memory]in*;rewrite Mem;exact Gas.
-- left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(w2n hp+96<=scratchStart);unfold YbA in Order;lia.
Qed.
End QxA.
Module QCZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnS Qbv QfB QY QaM QaH QJ Qgb.
Local Opaque Ybe YdR Yk1 evaluate Yi guestAst.
Import QCk QGe.
Local Opaque create_branch YCU Ytv evaluate Yi.
Import QaEt QaEs Qad QaP Qht Qhl Qgv.
Import SourceSemantics Parameters.
Import alignment.
Import Qab Qaf QaP.
Import ffi.
Import Qgq QaX Qj2 QxA QjV Qpl QlA.
Definition Y11:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w 24)]).
Lemma Ycz1 {F}(s t:state 64 F)msg ptr ret:Ya s(strlit "msg")msg ->Yl s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->evaluate(YdR,s)=(Some(panSem.Return ret),t) ->eval s YM4=Some(ValWord(n2w 0)).
Proof.
intros Msg Cell Low Run;rewrite(proj2 YrZ),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
set(sel:=If YM4 create_branch YLb)in Run.
assert(G:exists w,eval s YM4=Some(ValWord w))by(unfold sel in Run;rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YM4)as[[[w]| |]|]eqn:R;try discriminate Run;exists w;reflexivity).
destruct G as(w&G);rewrite G;enough(w=n2w 0)by congruence.
change(eval s(Cmp Equal Y11(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y11)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJV s _ 24 v V)as(m&Ptr&Read);unfold Ya in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as<-;rewrite Cell in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Theorem Ycz2 {F}(s t:state 64 F)msg ptr out:code s=Yi ->Ya s(strlit "msg")msg ->YpK s msg ->Yl s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->evaluate(Ybe,s)=(Some(panSem.Return(ValWord out)),t) -> (forall en mid frame,reached Ybe s Yco en ->evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) ->clock t<=clock mid ->returned_frame_marks mid frame) ->YcSn t out.
Proof.
intros C Msg Region Cell Bound Run Child.
destruct(Yhd _ _ _ _(proj1 YrZ)_ _ _ _ _(reached_root Ybe s)Run)as(route&last&Path&Visit&_&R).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route Ypo YhK s YdR route)in Steps.
destruct(YR1 s route YdR msg ptr C Msg Region Cell Steps)as(_&Arg&Read&base&Out&Fit).
destruct(YbqM route last _(YJ _ _ C _ _ Visit) (Ycz1 route last msg ptr _ Arg Read Bound R)R)as(en&mid&base' &frame&Out' &Sub&Call&Fields);unfold Ya in Out,Out';rewrite Out in Out';injection Out' as<-.
pose proof(reached_trans _ _ _ _ _ _ Visit Sub)as RR;pose proof(YCv _ _ _ _ RR)as Time;rewrite Run,Call in Time.
destruct(Child en mid frame RR Call Time)as(Low&End&sp&fp&X&Y&Top&Al&Safe).
destruct(Fields sp fp X Y(YbqN _ _ Fit Low End)Al Safe)as(E&S&published&Fm&Ordered);injection E as<-.
destruct(Ysl _ _ _ _ _ Path _ _ R)as(fin&Entire&Memory);rewrite Run in Entire;injection Entire as<-.
exists sp,published;split;[|auto];lazymatch goal with|- holds(Y0C ?b _ _)_=>apply(proj2(YbjP t b sp published ltac:(pose proof(w2n_lt Yy);lia)))end.
unfold Yl in*;pose proof(f_equal fst Memory)as Same;change(memory t=memory last)in Same;rewrite Same;auto.
Qed.
End QCZ.
Module QkW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QfG Qaa Qao QZ QaP QN QT QaH QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycz3 child sp fp:heap_assertion:=YbCH(Yja(child+n2w 208)%w(Word sp)) (Yja(child+n2w 224)%w(Word fp)).
Lemma Ycz4 {F}(s:state 64 F)child sp fp:YH child ->holds(Ycz3 child sp fp)(memory s) <->Yl s child 208=Word sp/\ Yl s child 224=Word fp.
Proof.
intros(_&Fit&_);change(w2n child+280<=2965299200)in Fit.
cbn[Ycz3 YbCH Yja holds cells];split;[tauto|].
intros H;split;[|exact H];intros a ->Eq;apply(f_equal w2n)in Eq.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QkW.
Module QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU Qaa Qao QZ QkW Qeo QdZ Qc2 Qbm Qam QaP Qa2 QhN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YF {F}(s:state 64 F)child:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord child).
Lemma Ycz5 child sp fp a i:YH child ->cells(Ycz3 child sp fp)a ->i<=200 ->a<>(child+n2w i)%w.
Proof.
intros(_&Fit&_) [->| ->]Small Eq;change(w2n child+280<=2965299200)in Fit;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YDO {F}(s:state 64 F)child i:mapped s ->YH child ->YF s child ->i<280 ->i mod 8=0 ->exists w,eval s(Ybb(strlit "ev")i)=Some(ValWord w).
Proof.
intros M Fr Ev Bound Al;destruct(Yl s child i)as[w]eqn:V;exists w.
exact(Ye4 s child i w Ev(Ycn s child i M Fr Bound Al)V).
Qed.
Theorem Ycz6 {F}(s t:state 64 F)child ret:mapped s ->YH child ->YF s child ->YmY s child ->evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->YF t child/\YmY t child.
Proof.
intros M Fr Ev(sp&fp&X&Y&Bound&Al&Safe)Run.
destruct(YDO s child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YDO s child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
assert(Check:call_global_check(strlit "ev")(enabled(YGC(strlit "ev")))(Yh guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[unfold YF;rewrite(YbN _ _(@YnJ F _)_ Check s t _(proj1 M)Run);exact Ev|].
assert(H:holds(Ycz3 child sp fp)(memory t)).
{ apply(holds_local _(memory s) (memory t));[|apply(proj2(Ycz4 s child sp fp Fr));auto].
intros a In;apply(Yaye s t child left spill ret Ev L S Run).
intros i I;apply(Ycz5 child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(Ycz4 t child sp fp Fr))in H as(P&Q);exists sp,fp;auto.
Qed.
Theorem Ycz7 {F}(s t:state 64 F)child err ret:mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->YmY s child ->evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->YmY t child.
Proof.
intros M Fr Ev Err(sp&fp&X&Y&Bound&Al&Safe)Run.
destruct(YDO s child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YDO s child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
assert(H:holds(Ycz3 child sp fp)(memory t)).
{ apply(holds_local _(memory s) (memory t));[|apply(proj2(Ycz4 s child sp fp Fr));auto].
intros a In;apply(Yayf s t child spent left err ret Ev Err S L Run).
intros i I;apply(Ycz5 child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(Ycz4 t child sp fp Fr))in H as(P&Q);exists sp,fp;auto.
Qed.
End QaG.
Module QjX.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import Qtb QPa Qag QkZ QdC.
Example closed_active_frame:forallb(entry_ok(strlit "ev")Yb6f)(functions guestAst)=true/\forallb(entry_ok(strlit "cur_cont")Yb6f)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example prologue_keeps_active:keeps_key(strlit "ev")Yb6f prologue=true/\keeps_key(strlit "cur_cont")Yb6f prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycz8 {F}(s t:state 64 F)r:code s=Yi ->evaluate(prologue,s)=(r,t) ->FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(Yap _ _(proj1 closed_active_frame)(prologue,s)C(proj1 prologue_keeps_active)r t E)|exact(Yap _ _(proj2 closed_active_frame)(prologue,s)C(proj2 prologue_keeps_active)r t E)].
Qed.
End QjX.
Module QqX.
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
Import Qzk.
Open Scope N_scope.
Import QZ QT QU.
Import FrameIterationWork Qex.
Import QvO Qc2 Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qhy QdZ QQ QbK Qaj Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import Qca Qdu.
Definition Ycz9 {F}(s:state 64 F)ev rec a(w:word_lab 64):=FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\memory s a=w.
Lemma YczA {F}(s t:state 64 F)ev rec a w:Yx t=Yx s ->Ycz9 s ev rec a w ->Ycz9 t ev rec a w.
Proof. intro Eq;unfold Ycz9;rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);auto. Qed.
Lemma YczB {F}(s t:state 64 F)ev rec err ret a w:mapped s ->empty_word s ->Ycz9 s ev rec a w ->w2n rec+104<=w2n ev ->Yd9 ev ->Ye9 ev rec a ->Ya s(strlit "err")err ->evaluate(Yns,s)=(Some(panSem.Return ret),t) ->Ycz9 t ev rec a w.
Proof.
intros M[empty Empty] (Ev&Rec&Tag)Sep(Room&Access)Outside Err Run.
pose proof(proj1 M)as C.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(Yl s ev 64)as[reg]eqn:R;destruct(Yl s ev 192)as[spill]eqn:S;destruct(Yl s ev 184)as[spent]eqn:P.
pose proof(Ye4 s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(Ye4 s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(Yayh s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YMF s t ev rec ret C Ev Rec Run)as(Et&Ct&Off).
split;[exact Et|split;[exact Ct|rewrite Safe;assumption]].
Qed.
End QqX.
Module QlI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YczC(a child:word 64):=a=(child+n2w 208)%w \/a=(child+n2w 224)%w.
End QlI.
Module Qd7.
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
Import QT QN Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import Qab Qa3 Qao Q8Q QfG.
Import QZ.
Definition Ykt {F}(s:state 64 F)child:=exists msg addr,Yl s child 112=panSem.Word msg/\Yl s msg 136=panSem.Word(n2w 0) /\ Yl s msg 104=panSem.Word addr/\ (addr=n2w 0 \/YSX s addr \/Yl s msg 168=panSem.Word(n2w 1)).
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QZ QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
End Qd7.
Module QaZe.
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
Import QT QN QU QQ QdL.
Import asm.
Import panLang.
Open Scope N_scope.
Import Qqo Qa1 Qax Qa6 Qmk.
Local Opaque evaluate.
Import QZ Qaa Qkb Qj4 QfR.
Import alignment.
Local Opaque Yi.
Import Qao.
Import Qc5 QQ QG5 Qca QgM QcQ Q1a Qax.
Theorem YczD {F} (s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\Yeq(w2n child) (globals t) /\ Yd9 child/\Yl t child 112=panSem.Word msg.
Proof.
intros Map Msg Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&m&u&last&_&_&Mark&Next& ->).
assert(Mu:mapped u)by exact(YI _ _ _ _ Mark Map).
destruct(Ybc _ _ _ _ _ _ _ _ Next)as(vs' &pc' &ls' &rt' &m' &v&last' &_&_&Mark' &Next' & ->).
assert(Mv:mapped v)by exact(YI _ _ _ _ Mark' Mu).
destruct(Ybc _ _ _ _ _ _ _ _ Next')as(args&b&locals' &sh&child&z&last'' &Args&Look&Alloc&Rest& ->).
injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),Yz5 in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(YI _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(Yzm(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p&low&_&Fl&Above&_& -> &_&G).
set(child:=YqL(n2w 280)p)in*.
assert(Order:Yeq(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:Yd9 child).
{ apply Ylw.
+exact(YbQ3 _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+exact(YbQ3 _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(Y0B _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(YbQ9(w2n child)en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(YcNR en last'' child msg ret Mz Order Base K(proj1 Cells)Rest).
Qed.
Theorem YczE {F} (s t:state 64 F)parent kind msg ret:mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yq6 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ Yd9 child/\Yl t child 112=panSem.Word msg.
Proof.
intros Map Ev Cont K Msg E.
destruct(YaXc s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YczD entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y0B _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(YaxD v z child parent kind msg ret Cv Arena(YaXa _ _ _ _(Cont:Yq6 entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
destruct Position as(ptr&Cur&Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[exact Gap|split;[exact Cells|]]]]].
change(memory z(child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Field|rewrite Yo by(pose proof(proj1 Cells);lia);lia].
Qed.
End QaZe.
Module Q3W.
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
Import QT QN QU Qax QQ Qam Qao QaN QkB QG5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QVV QaI QbL QbK Q4x Q1a.
Definition YczF {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,mapped s ->scratch_below s fp e ->empty_word s ->Ya s(strlit "e")e ->word_locals keys s ->(w2n e<=w2n a/\ a=(e+n2w 136)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YczG {F} keys off rhs p:off<>n2w 136 ->scalar_field keys rhs ->@YczF F keys p -> @YczF F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(Yuq _ _ _ _ Store)as(v&V).
destruct(Yax1 _ _ _ _ K Empty Field V)as(w& ->).
destruct(YbQ _ _ _ _ _ _(Ybg s _ _ off Ptr)V Store)as(_&_&Other).
destruct(Ybm _ _ _ _ Store)as(L&G).
rewrite(Next u t fp e a ret(YI _ _ _ _ Store M)ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold empty_word;rewrite G;exact Empty)ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;rewrite(proj2 Sep);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.
Lemma YczH {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v:k<>strlit "e" ->@Yaww F f args ->@YczF F(k::keys)p ->mapped s ->scratch_below s fp e ->empty_word s ->Ya s(strlit "e")e ->word_locals keys s ->(w2n e<=w2n a/\ a=(e+n2w 136)%w) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia)V L B)as(Au&Eu&Mem&w& ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in*.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YI _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma YczI {F} keys k f args p:k<>strlit "e" ->@Yaww F f args -> @YczF F(k::keys)p ->@YczF F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
exact(YczH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma YczJ {F} keys k f args p:k<>strlit "e" ->@Yaww F f args -> @YczF F(k::keys)p ->@YczF F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(Ynh c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
exact(YczH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition YczK:=Q1a.pointer_suffix 2 YcNa.
Definition YczL:=match YczK with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem YczM {F}:@YczF F[strlit "msg"]YczL.
Proof.
do 2(apply YczG;[vm_compute;discriminate|cbn;auto 10|]).
apply(YczI _(strlit "acc_n")_ _ _ ltac:(discriminate) (@Yax0 F _)).
apply YczG;[vm_compute;discriminate|cbn;auto 10|].
apply(YczJ _(strlit "acc_n")_ _ _ ltac:(discriminate) (@Yax0 F _)).
do 4(apply YczG;[vm_compute;discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YM2 in Run;subst;reflexivity.
Qed.
Theorem YczN {F}:@YcNV F 96 YczL.
Proof.
do 2(apply YcNW;[split;vm_compute;congruence|]).
apply(YcNY(strlit "acc_n")_ _ _ ltac:(discriminate) (@Yawg F _)).
apply YcNW;[split;vm_compute;congruence|].
apply YcNZ;[discriminate|].
do 4(apply YcNW;[split;vm_compute;congruence|]).
apply YcNX.
Qed.
End Q3W.
Module Qcl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QG5 Q3W QQ QZ QaI Qam Qax Qil Qao QdC QaN Qbu.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition account_snapshot:=match YczL with Seq _(Seq _ p)=>p|_=>Skip end.
Definition YczO:=match account_snapshot with DecCall _ _ _ _(Seq _ p)=>p|_=>Skip end.
Lemma YczP {F}(s:state 64 F)key msg off v:Ya s key msg ->eval s(panLang.Load One(QU.increment key(n2w off)))=Some v ->v=ValWord(Y8(memory s)msg off).
Proof.
intros M;cbn[eval];rewrite(Ybg _ _ _ _ M).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s(msg+n2w off)%w)as[w]eqn:Read;intros[= <-];unfold Y8;rewrite Read;reflexivity.
Qed.
Lemma YczQ {F}(s:state 64 F)msg off v:Ya s(strlit "msg")msg ->eval s(panLang.Load One(source_slot off))=Some v ->v=ValWord(Y8(memory s)msg off).
Proof. apply YczP. Qed.
Lemma YczR {F}(s z:state 64 F)tab p ls sh ret:code s=Yi ->lookup_code(code s)(strlit "htab_count")[ValWord tab]=Some(p,(ls,sh)) ->evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->ret=ValWord(Y8(memory s)tab 24) /\ memory z=memory s/\globals z=globals s/\memaddrs s(tab+n2w 24)%w.
Proof.
intros Code Lookup Run.
assert(Fn:FLOOKUP Yi(strlit "htab_count")=Some([(strlit "t",One)],(Yh guestFn_htab_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- <- <-.
change(Yh guestFn_htab_count)with(panLang.Return(Ye3 24))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[set_locals ?ls(dec_clock s)]=>set(entry:=set_locals ls(dec_clock s))in Run end.
assert(T:Ya entry(strlit "t")tab)by reflexivity.
lazymatch type of Run with context[eval ?en ?x]=>destruct(eval en x)as[v|]eqn:V in Run end;[|discriminate Run].
assert(Accessible:memaddrs s(tab+n2w 24)%w).
{ destruct(classical_dec(memaddrs s(tab+n2w 24)%w))as[Yes|No];[exact Yes|].
pose proof(YazM entry _ _(Ybg entry _ _(n2w 24)T)No)as Absent.
change(eval entry(Ye3 24)=None)in Absent;change(eval entry(Ye3 24)=Some v)in V;congruence. }
pose proof(YczP entry _ tab 24 v T V)as Value;subst v.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as<- <-;repeat split;assumption||reflexivity.
Qed.
Theorem YczS {F}(s t:state 64 F)e msg ret:mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->memaddrs s(Y8(memory s)msg 152+n2w 24)%w/\exists u last:state 64 F,Yl u e 264=panSem.Word(Y8(memory s)(Y8(memory s)msg 152)24) /\ (forall a,a<>(e+n2w 264)%w ->memory u a=memory s a) /\ mapped u/\globals u=globals s/\Ya u(strlit "msg")msg/\Ya u(strlit "e")e/\ evaluate(YczO,u)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros Map E M Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&mid&last&Args&Look&Count&Next& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(source_slot 152)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 152)))as[val|]eqn:Read;[|discriminate].
injection Args as<-;rewrite(YczQ s msg _ _ M Read)in Look.
destruct(YczR s mid _ _ _ _ v(proj1 Map)Look Count)as(-> &Mem&G&Dom).
destruct(YcV _ _ _ _ _ _ Next)as(u&Write&Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _ _ Ptr) (eq_refl:eval entry(Var Local(strlit "acc_n"))=Some(ValWord _))Write)as(_&Field&Keep).
destruct(Ybm _ _ _ _ Write)as(L&Gu).
split;[exact Dom|exists u,last];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[apply(YI _ _ _ _ Write);exact(YI _ _ _ _ Count Map)|].
split;[exact(eq_trans Gu G)|].
split;[unfold Ya;rewrite L;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M|].
split;[unfold Ya;rewrite L;exact Ptr|auto].
Qed.
Import Qgb QaA.
Definition YczT:=match YczO with Seq _(Seq _ q)=>q|_=>Skip end.
Theorem YczU {F}(s t:state 64 F)e msg ret:mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->evaluate(YczO,s)=(Some(panSem.Return ret),t) ->memaddrs s(Y8(memory s)msg 160+n2w 24)%w/\exists u,Yl u e 272=panSem.Word(Y8(memory s)(Y8(memory s)msg 160)24) /\ (forall a,a<>(e+n2w 272)%w ->memory u a=memory s a) /\ Ya u(strlit "e")e/\globals u=globals s/\ evaluate(YczT,u)=(Some(panSem.Return ret),t).
Proof.
intros Map E M Run.
lazymatch type of Run with _=>change(YczO)with(Seq(Call(Some(Some(Local,strlit "acc_n"),None))(strlit "htab_count")[panLang.Load One(source_slot 160)]) (Seq(Store(Yavf 272)(Var Local(strlit "acc_n")))YczT))in Run end.
lazymatch type of Run with evaluate(Seq ?p ?q,s)=_=>destruct(YdA p q s t ret(Ynh p eq_refl)Run)as(v&Call&Next)end.
destruct(Yqm _ _ _ _ _ Call)as(vs&b&ls&sh&w&mid&Args&Look&Count& ->).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 160)))as[val|]eqn:Read;[|discriminate].
injection Args as<-;rewrite(YczQ s msg _ _ M Read)in Look.
destruct(YczR s mid _ _ _ _ w(proj1 Map)Look Count)as(-> &Mem&G&Dom).
destruct(YcV _ _ _ _ _ _ Next)as(u&Write&Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _ _ Ptr) (eq_refl:eval entry(Var Local(strlit "acc_n"))=Some(ValWord _))Write)as(_&Field&Keep).
destruct(Ybm _ _ _ _ Write)as(L&G').
split;[exact Dom|exists u];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[unfold Ya;rewrite L;exact Ptr|split;[exact(eq_trans G' G)|exact Tail]].
Qed.
Import QbK QkB.
Lemma YczV {F}(s t:state 64 F)e off rhs:Ya s(strlit "e")e ->empty_word s ->scalar_field[]rhs ->evaluate(Store(Yavf off)rhs,s)=(None,t) ->Ya t(strlit "e")e/\ empty_word t/\ (forall x,x<>(e+n2w off)%w ->memory t x=memory s x).
Proof.
intros E Empty Scalar Put.
destruct(Yuq _ _ _ _ Put)as(v&V).
destruct(Yax1[]s rhs v ltac:(intros k Bad;inversion Bad)Empty Scalar V)as(w& ->).
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _ _ E)V Put)as(_&_&Keep).
destruct(Ybm _ _ _ _ Put)as(L&G).
split;[unfold Ya;rewrite L;exact E|split;[unfold empty_word;rewrite G;exact Empty|exact Keep]].
Qed.
Lemma YczW {F}(s t:state 64 F)e a ret:Ya s(strlit "e")e ->empty_word s ->a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->evaluate(YczT,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros E Empty A B C Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&P&R).
destruct(YczV _ _ e 120(Var Global(strlit "evm_empty"))E Empty eq_refl P)as(Eu&Hu&Ku).
destruct(YcV _ _ _ _ _ _ R)as(v&Q&T).
destruct(YczV _ _ e 144(Var Global(strlit "evm_empty"))Eu Hu eq_refl Q)as(Ev&Hv&Kv).
destruct(YcV _ _ _ _ _ _ T)as(z&W&End).
destruct(YczV _ _ e 216(panLang.Const(n2w 0))Ev Hv Logic.I W)as(_&_&Kz).
apply YM2 in End;subst t;change(memory z a=memory s a);rewrite Kz,Kv,Ku by assumption;reflexivity.
Qed.
Import Qmk.
Theorem YczX {F}(s t:state 64 F)e msg ret:mapped s ->empty_word s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg -> (msg+n2w 160)%w<>(e+n2w 264)%w -> (Y8(memory s)msg 160+n2w 24)%w<>(e+n2w 264)%w ->evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) -> (forall i,i=152 \/i=160 ->memaddrs t(Y8(memory s)msg i+n2w 24)%w) /\ Yl t e 264=panSem.Word(Y8(memory s)(Y8(memory s)msg 152)24) /\ Yl t e 272=panSem.Word(Y8(memory s)(Y8(memory s)msg 160)24) /\ (forall a,a<>(e+n2w 264)%w ->a<>(e+n2w 272)%w ->a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory s a).
Proof.
intros Map Empty E Msg Sm St Run.
destruct(YczS s t e msg ret Map E Msg Run)as(D1&u&last&Acc&K1&Mu&Gu&Ms&Eu&R1&Mem).
destruct(YczU u last e msg ret Mu Eu Ms R1)as(D2&v&Stor&K2&Ev&Gv&R2).
assert(EmptyV:empty_word v)by(unfold empty_word in*;rewrite Gv,Gu;exact Empty).
assert(Final:forall a,a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory v a).
{ intros a X Y Z;rewrite Mem;exact(YczW v last e a ret Ev EmptyV X Y Z R2). }
assert(Handle:Y8(memory u)msg 160=Y8(memory s)msg 160)by(unfold Y8;rewrite K1 by exact Sm;reflexivity).
split.
{ intros i[->| ->];[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D1|].
rewrite<-Handle;change(memaddrs t((Y8(memory u)msg 160)+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj2 Map);rewrite(proj2 Mu)in D2;exact D2. }
unfold Yl in*;split.
- rewrite Final,K2 by frame_offsets;exact Acc.
- split;[rewrite Final by frame_offsets|intros a A B C D H;rewrite Final,K2,K1 by assumption;reflexivity].
rewrite Handle in Stor;rewrite Stor;unfold Y8 at 1;rewrite K1 by exact St;reflexivity.
Qed.
Import QaP.
Definition YczY(e a:word 64):=forall off,List.In off[168;176;264;272;120;144;216] ->a<>(e+n2w off)%w.
Lemma YczZ {F}(s t:state 64 F)e msg dst src:Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->evaluate(Store(Yavf dst)(panLang.Load One(source_slot src)),s)=(None,t) ->Yl t e dst=panSem.Word(Y8(memory s)msg src) /\ (forall a,a<>(e+n2w dst)%w ->memory t a=memory s a).
Proof.
intros E Msg Run;destruct(Yuq _ _ _ _ Run)as(v&V).
rewrite(YczQ s msg src v Msg V)in V.
destruct(YbQ _ _ _ _ _ _(Ybg _ _ _ _ E)V Run)as(_&Eq&Keep);auto.
Qed.
Lemma Ybt {F}(s:state 64 F)tab off:Yl s tab off=panSem.Word(Y8(memory s)tab off).
Proof. unfold Y8,Yl;destruct(memory s _);reflexivity. Qed.
Definition Ycza {F}(s:state 64 F)msg(t:state 64 F)e:=Y8(memory t)e 168=Y8(memory s)msg 152/\ Y8(memory t)e 176=Y8(memory s)msg 160.
Theorem Yczb {F}(s t:state 64 F)e msg ret:mapped s ->empty_word s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg -> (forall i,i=152 \/i=160 ->YczY e(msg+n2w i)%w/\ YczY e(Y8(memory s)msg i+n2w 24)%w) ->evaluate(YczL,s)=(Some(panSem.Return ret),t) -> (forall frame:heap_assertion,(forall a,cells frame a ->YczY e a) ->holds frame(memory s) ->holds frame(memory t)) /\ Ycza s msg t e/\ YSb t e 168 264/\ YSb t e 176 272.
Proof.
intros Map Empty E Msg Sep Run;pose proof Run as Whole.
change YczL with(Seq(Store(Yavf 168)(panLang.Load One(source_slot 152))) (Seq(Store(Yavf 176)(panLang.Load One(source_slot 160)))account_snapshot))in Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&U&R).
destruct(YcV _ _ _ _ _ _ R)as(v&V&Tail).
destruct(Ybm _ _ _ _ U)as(Lu&Gu).
destruct(Ybm _ _ _ _ V)as(Lv&Gv).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact E).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact Msg).
destruct(YczZ s u e msg 168 152 E Msg U)as(A&K1).
destruct(YczZ u v e msg 176 160 Eu Mu V)as(B&K2).
assert(Pre:forall a,YczY e a ->memory v a=memory s a).
{ intros a Out;rewrite K2,K1;[reflexivity|apply Out;cbn;tauto|apply Out;cbn;tauto]. }
assert(Msv:forall i,i=152 \/i=160 ->Y8(memory v)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;rewrite Pre by exact(proj1(Sep i I));reflexivity. }
assert(S160:=Sep 160(or_intror eq_refl)).
assert(Ev:Ya v(strlit "e")e)by(unfold Ya;rewrite Lv;exact Eu).
assert(Mv:Ya v(strlit "msg")msg)by(unfold Ya;rewrite Lv;exact Mu).
assert(SM:Y8(memory u)msg 160=Y8(memory s)msg 160).
{ unfold Y8;rewrite K1 by(apply(proj1 S160);cbn;tauto);reflexivity. }
rewrite SM in B.
destruct(YczX v t e msg ret(YI _ _ _ _ V(YI _ _ _ _ U Map))ltac:(unfold empty_word;rewrite Gv,Gu;exact Empty)Ev Mv ltac:(apply(proj1 S160);cbn;tauto)ltac:(rewrite Msv by auto;apply(proj2 S160);cbn;tauto)Tail)as(Accessible&C&D&Keep).
rewrite !Msv in C,D by auto.
assert(Final:forall i,i=152 \/i=160 ->Y8(memory t)(Y8(memory s)msg i)24=Y8(memory v)(Y8(memory s)msg i)24).
{ intros i I;pose proof(proj2(Sep i I))as Off;unfold Y8 at 1 3;rewrite Keep by(apply Off;cbn;tauto);reflexivity. }
assert(Dom:forall i,i=152 \/i=160 ->memaddrs t(Y8(memory s)msg i+n2w 24)%w).
{ intros i I;rewrite<-(Msv i I);exact(Accessible i I). }
split.
{ intros frame SepF;apply(holds_local frame(memory s)(memory t));intros a Cell;pose proof(SepF a Cell)as Out.
rewrite Keep by(apply Out;cbn;tauto);apply Pre;exact Out. }
split.
{ unfold Ycza;split;unfold Y8 at 1.
- rewrite Keep,K2 by frame_offsets;unfold Yl in A;rewrite A;reflexivity.
- rewrite Keep by frame_offsets;unfold Yl in B;rewrite B;reflexivity. }
split.
- exists(Y8(memory s)msg 152),(Y8(memory v)(Y8(memory s)msg 152)24),(Y8(memory t)(Y8(memory s)msg 152)24).
split;[unfold Yl;rewrite Keep,K2 by frame_offsets;exact A|split;[exact C|]].
split;[apply Ybt|split;[apply Dom;auto|rewrite Final by auto;lia]].
- exists(Y8(memory s)msg 160),(Y8(memory v)(Y8(memory s)msg 160)24),(Y8(memory t)(Y8(memory s)msg 160)24).
split;[unfold Yl;rewrite Keep by frame_offsets;exact B|split;[exact D|]].
split;[apply Ybt|split;[apply Dom;auto|rewrite Final by auto;lia]].
Qed.
Lemma Yczc {F}(s t:state 64 F)e msg ret:mapped s ->empty_word s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->evaluate(YczL,s)=(Some(panSem.Return ret),t) ->forall a,YczY e a ->memory t a=memory s a.
Proof.
intros Map Empty E Msg Run a Out.
destruct(YcV _ _ _ _ _ _ Run)as(u&First&Rest).
destruct(YcV _ _ _ _ _ _ Rest)as(v&Second&Tail).
destruct(Ybm _ _ _ _ First)as(L&G).
destruct(Ybm _ _ _ _ Second)as(L' &G').
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite L;exact E).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite L;exact Msg).
destruct(YczZ s u e msg 168 152 E Msg First)as(_&K1).
destruct(YczZ u v e msg 176 160 Eu Mu Second)as(_&K2).
destruct(YczS v t e msg ret(YI _ _ _ _ Second(YI _ _ _ _ First Map))ltac:(unfold Ya;rewrite L';exact Eu)ltac:(unfold Ya;rewrite L';exact Mu)Tail)as(_&q&last&_&K3&Mq&Gq&Mmsg&Eq&Body&End).
destruct(YczU q last e msg ret Mq Eq Mmsg Body)as(_&z&_&K4&Ez&Gz&Done).
assert(EmptyZ:empty_word z)by(unfold empty_word;rewrite Gz,Gq,G',G;exact Empty).
rewrite End,(YczW z last e a ret Ez EmptyZ),K4,K3,K2,K1 by(exact Done|| (apply Out;cbn;tauto));reflexivity.
Qed.
End Qcl.
Module QaZf.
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
Import QT QN QU Qam Qax Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QaN QaI Qmk Qao Qa6.
Import MessageFields Qaa.
Import alignment.
Import QG5 Qa5s.
Definition after_bitmap:=match after_header with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Theorem Yczd {F} (s t:state 64 F)e msg fp sp len gas bank ret:code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yl s e 64=panSem.Word gas ->Yl s e 72=panSem.Word bank ->evaluate(after_header,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F)bm,(forall a,w2n a<w2n fp ->memory u a=memory s a) /\Yl u e 64=panSem.Word gas/\ Yl u e 72=panSem.Word bank/\ Yl u e 80=panSem.Word bm/\ Ya u(strlit "e")e/\ Ya u(strlit "msg")msg/\ w2n fp<=w2n bm/\ w2n bm+YI2 len<=w2n sp/\ globals u=globals s|+ (strlit "scratch_ptr",ValWord bm) /\ (mapped s ->mapped u) /\ memory t=memory last/\ globals t=globals last/\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybg s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yl in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Y3l entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcV _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbQ next u _(local_arg "jd")_ bm(Ybg next _ _(n2w 80)En)Jd Put)as(_&New&Other).
destruct(Ybm _ _ _ _ Put)as(Lu&Gu).
assert(Transfer:forall i,i<80 ->Yl u e i=Yl s e i).
{ intros i Small;unfold Yl;rewrite Other;[change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yo by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
assert(MapU:mapped s ->mapped u)by(intro Map;apply(YI _ _ _ _ Put);exact(YI _ _ _ _ Call Map)).
assert(Far:forall a,w2n a<w2n fp ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;left;lia|intro Eq;subst a;rewrite Yo in Above by lia;lia]. }
exists u,last,bm;repeat first[assumption|reflexivity|split];try solve[unfold Ya;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
End QaZf.
Module QaZg.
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
Import QT QN QU Qax QqM Q21 QRS QQ Qam Qao QaN QkB QG5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QVV QaI QkN QbL Qet QbK.
Definition Ycze {F} f args:=forall(s t:state 64 F)vs pc ls sh fp e a v,mapped s ->scratch_below s fp e ->empty_word s ->w2n a<w2n fp ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->scratch_below t fp e/\empty_word t/\memory t a=memory s a/\exists w,v=ValWord w.
Lemma Yczf {F} (s t:state 64 F)fp sp e bytes a v:w2n sp<=w2n e ->w2n a<w2n fp ->YawR s t fp sp bytes v ->FLOOKUP(globals s)YBG=Some(ValWord fp) ->empty_word s ->scratch_below t fp e/\empty_word t/\memory t a=memory s a/\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp(w&Empty);destruct Post as(base&low&R&Order&Alloc&End&Gl&Same).
split;[exists low;rewrite Gl,!FLOOKUP_UPDATE;repeat split;auto;lia|].
split;[exists w;rewrite Gl,FLOOKUP_UPDATE;exact Empty|split;[apply Same;left;lia|exists base;exact R]].
Qed.
Lemma Yczg {F} : @Ycze F(strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp&Fp&Sp&Order&Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Yczf entry t fp sp e 24 a ret Below Hi(YawT entry t fp sp(n2w 4)ret(proj1 M)eq_refl Fp Sp Order B)Fp Empty).
Qed.
Lemma Yczh {F} : @Ycze F(strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp&Fp&Sp&Order&Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Yczf entry t fp sp e 88 a ret Below Hi(YawW entry t fp sp(n2w 20) (n2w 4)ret(proj1 M)eq_refl eq_refl Fp Sp Order B)Fp Empty).
Qed.
Lemma Yczi {F} args:@Ycze F(strlit "htab_count")args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP Yi(strlit "htab_count")=Some([(strlit "t",One)],(Yh guestFn_htab_count,One)))by(vm_compute;reflexivity).
pose proof(Lookup)as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(YuE _ _ _ _ Run)as R;destruct(YTn _ _ _ R)as([w] & ->).
rewrite evaluate_eqn in Run;cbn[Yh guestFn_htab_count body evaluate_body]in Run;cbv[Yh guestFn_htab_count body]in R;rewrite R in Run.
destruct(_<=?_)in Run;[injection Run as<-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition Yczj {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,mapped s ->scratch_below s fp e ->empty_word s ->Ya s(strlit "e")e ->word_locals keys s ->(w2n e+280<=dimword 64/\w2n a<w2n fp) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma Yczk {F} keys off rhs p:w2n off<280 ->scalar_field keys rhs ->@Yczj F keys p -> @Yczj F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(Yuq _ _ _ _ Store)as(v&V).
destruct(Yax1 _ _ _ _ K Empty Field V)as(w& ->).
destruct(YbQ _ _ _ _ _ _(Ybg s _ _ off Ptr)V Store)as(_&_&Other).
destruct(Ybm _ _ _ _ Store)as(L&G).
rewrite(Next u t fp e a ret(YI _ _ _ _ Store M)ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold empty_word;rewrite G;exact Empty)ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;intro Eq;subst a;destruct Ar as(sp&_&_&Ord&Below);destruct Sep as(Room&Sep);unfold word_add in Sep;rewrite w2n_n2w in Sep;rewrite N.mod_small in Sep by lia;lia.
Qed.
Lemma Yczl {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v:k<>strlit "e" ->@Ycze F f args ->@Yczj F(k::keys)p ->mapped s ->scratch_below s fp e ->empty_word s ->Ya s(strlit "e")e ->word_locals keys s ->(w2n e+280<=dimword 64/\w2n a<w2n fp) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(tauto)V L B)as(Au&Eu&Mem&w& ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in*.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YI _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma Yczm {F} keys k f args p:k<>strlit "e" ->@Ycze F f args -> @Yczj F(k::keys)p ->@Yczj F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
exact(Yczl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma Yczn {F} keys k f args p:k<>strlit "e" ->@Ycze F f args -> @Yczj F(k::keys)p ->@Yczj F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(Ynh c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
exact(Yczl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem Yczo {F}:@Yczj F[strlit "msg"]after_bitmap.
Proof.
apply(Yczm _(strlit "logs")_ _ _ ltac:(discriminate) (@Yczg F)).
do 3(apply Yczk;[vm_compute;reflexivity|cbn;auto 10|]).
apply(Yczm _(strlit "del")_ _ _ ltac:(discriminate) (@Yczh F)).
do 3(apply Yczk;[vm_compute;reflexivity|cbn;auto 10|]).
apply(Yczm _(strlit "acc_n")_ _ _ ltac:(discriminate) (@Yczi F _)).
apply Yczk;[vm_compute;reflexivity|cbn;auto|].
apply(Yczn _(strlit "acc_n")_ _ _ ltac:(discriminate) (@Yczi F _)).
do 4(apply Yczk;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YM2 in Run;subst;reflexivity.
Qed.
End QaZg.
Module QaZh.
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
Import asm.
Import panLang.
Import QT QN QU QZ QVV QqM QQ Qaa Qao Ql3 QG5.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbK Q07 QaZf QaZg Qar Qa9u.
Theorem Yczp {F} (s t:state 64 F)msg fp sp len gas bank ret:mapped s ->YZ s ->empty_word s ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)YBG=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->Yl s msg 40=panSem.Word gas ->Yl s msg 48=panSem.Word bank ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros Map Arena Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
pose proof(YbRK s t _ Map Arena E Logic.I)as Final.
destruct Arena as(h0&f0&s0& (_&F0&_) & (_&_&Floor0&_)).
change(FLOOKUP(globals s)YBG=Some(ValWord f0))in F0;rewrite Fp in F0;injection F0 as<-.
destruct Final as(h1&f1&s1& (_&F1&_) & (_&_&Floor1&_)).
destruct(Yawt s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)as(u&last&e&Key&R&LowFrame&Gap&Eu&Mu&Gas&Bank&Mt&Gt&MapU& (lo&hi&Low&High&Order&Below) &Far&Run).
assert(Lu:Yl u msg 120=panSem.Word len)by(unfold Yl;rewrite Far by(rewrite Yo by lia;lia);exact Len).
destruct(Yax8 u last e msg lo hi len gas bank ret(MapU Map)Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)as(_&_&_&_&spare&LastFloor&_).
change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord lo))in LastFloor.
rewrite Gt,LastFloor in F1;injection F1 as<-.
destruct(Yczd u last e msg lo hi len gas bank ret(proj1(MapU Map))Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)as(v&endstate&bm&Far' &_&_&_&Ev&Mv&Base&Size&Globals&MapV&Mt' &_&Tail).
assert(Ar:scratch_below v lo e)by(exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:empty_word v)by(unfold empty_word;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals[strlit "msg"]v)by(intros k[<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(Yczo v endstate lo e a ret(MapV(MapU Map))Ar EmptyV Ev K ltac:(pose proof(w2n_lt sp);lia)Tail),Far',Far by lia;reflexivity.
Qed.
End QaZh.
Module QjP.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaM QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Ykr {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->exists t,evaluate(p,s)=(r,t) /\Yj t=Yj last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite H0;destruct(bool_decide _)eqn:S; [unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
destruct H0 as(vs&Args&Look&Cl).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End QjP.
Module QGJ.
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
Import QT QN QU QG5 Q3W Qcl Qil QQ QaM QJ Qab QjP Qao Qam QbJ QG Qac QaP Qbu Qah QrL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with|Seq(Store a _)_=>match Yzz(strlit "e")a with Some n=>n=?168|None=>false end|_=>false end.
Example frame_new_publication_path:prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some YczL.
Proof. vm_compute;reflexivity. Qed.
Lemma Yczq {F}(s t:state 64 F)ret:evaluate(YczL,s)=(Some(panSem.Return ret),t) ->exists child,Ya s(strlit "e")child/\ret=ValWord child.
Proof.
intro Run;destruct(YcV _ _ _ _ _ _ Run)as(u&Put&_).
change(evaluate(Store(Yavf 168)(panLang.Load One(source_slot 152)),s)=(None,u))in Put.
rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
unfold Yavf,QU.increment in Put;cbn[eval extra.OPT_MMAP]in Put.
destruct(FLOOKUP(locals s)(strlit "e"))as[[[child]| | ]|]eqn:E;try discriminate Put.
exists child;split;[exact E|exact(Y0B(strlit "e")YczL eq_refl s t child ret E Run)].
Qed.
Local Transparent Yi.
Theorem Yczr input ctxt s0 k s t msg ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_new)s ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->exists u child,reached QG.entry_call start YczL u/\ret=ValWord child/\ Ya u(strlit "e")child/\Ya u(strlit "msg")msg/\ (forall a,YczY child a ->memory t a=memory u a) /\ ((forall i,i=152 \/i=160 ->YczY child(msg+n2w i)%w/\ YczY child(Y8(memory u)msg i+n2w 24)%w) -> (forall frame:heap_assertion,(forall a,cells frame a ->YczY child a) ->holds frame(memory u) ->holds frame(memory t)) /\ Ycza u msg t child/\YSb t child 168 264/\ YSb t child 176 272).
Proof.
intros D start Site Msg Whole.
destruct(Yhd _ _ _ _ frame_new_publication_path _ _ _ _ _ Site Whole)as(u&last&Path&At&Slots&Run).
destruct(Yczq u last ret Run)as(e&E&Ret).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
exists u,e;split;[exact At|split;[exact Ret|split;[exact E|split;[exact Mu|]]]].
assert(Code:code s0=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact Code|exact(YQ guestAst _ s0 D)]).
pose proof(YeV input ctxt s0 k _ _ u(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
destruct(Ykr _ _ _ _ _ Path _ _ Run)as(z&End&Same);rewrite Whole in End;injection End as<-.
assert(Mem:memory t=memory last)by exact(f_equal(@memory 64 _)Same).
assert(Dom:memaddrs t=memaddrs last)by exact(f_equal(@memaddrs 64 _)Same).
split;[rewrite Mem;exact(Yczc u last e msg ret(path_mapped _ _ _ _ Map At)Empty E Mu Run)|].
intro Sep.
destruct(Yczb u last e msg ret(path_mapped _ _ _ _ Map At)Empty E Mu Sep Run)as(Frame&Handles&A&B).
split;[rewrite Mem;exact Frame|split;[unfold Ycza in*;rewrite Mem;exact Handles|split;apply(YaXi last t);assumption]].
Qed.
Import Parameters.
Import Qaa Qar Qaf Q07.
Lemma Yczs e a:w2n e+280<=dimword 64 -> (w2n a<w2n e \/w2n e+280<=w2n a) ->YczY e a.
Proof.
intros Room Sep off I Eq;subst a.
assert(Small:off<280)by(cbn in I;intuition lia).
rewrite(Yo e off ltac:(lia))in Sep;lia.
Qed.
Theorem Yczt input ctxt s0 k s t msg ret hp fp sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_new)s ->Ya s(strlit "msg")msg ->YaI s hp fp sp ->YbA hp fp sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->w2n(Y8(memory s)msg 120)+63<dimword 64 -> (forall i,i=152 \/i=160 ->w2n(Y8(memory s)msg i)+32<=scratchStart) ->exists child,ret=ValWord child/\Ycza s msg t child/\YSb t child 168 264/\YSb t child 176 272.
Proof.
intros D start At Msg(_&Fp&Sp) (_&_&Floor&Order&Upper&_)Older Room Run FitCode Tables.
destruct(Yczr input ctxt s0 k s t msg ret D At Msg Run)as(u&e&Site&R&_&_&Suffix&Publish).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=Yi)by exact(YJ _ _ C _ _ At).
destruct(YaMe s t fp sp ret Cs Fp Sp Floor Order Upper Run)as(child&R' & (Low&Fit&_) &Gap);rewrite R in R';injection R' as<-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
pose proof(YaxB s t msg fp sp _ _ _ ret(path_mapped _ _ _ _ Map At)Empty Msg Fp Sp Order Older Room(Ybt s msg 120)FitCode(Ybt s msg 40)(Ybt s msg 48)Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate||reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n e+280<=w2n(msg+n2w i)%w)by(intros i I;rewrite Yo by lia;lia).
assert(Stable:forall i,i<=160 ->Y8(memory u)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;rewrite<-(Suffix _(Yczs e(msg+n2w i)%w ltac:(lia) (or_intror(MsgAbove i I)))).
rewrite Preserved by(rewrite Yo by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->YczY e(msg+n2w i)%w/\YczY e(Y8(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply Yczs;try lia.
- right;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite Yo by(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_&Handles&Pair);split;[unfold Ycza in*;destruct Handles as(A&B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
End QGJ.
Module QGm.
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
Import QT QN QU QG5 Qcl Qil QQ QaM QJ Qab Qao QbJ QG Qac QaP Qbu Qah.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QGJ QgM Ql3 Qc5 QZ QdF Qax Qa1 Qkb QTL Qaa Qao Qj4 Qar Qmk QbL Qa6.
Theorem Yczu {F} (s t:state 64 F)child parent kind msg ret:code s=Yi ->child_arena s child ->Yq6 s ->Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(YaMg,s)=(Some(panSem.Return ret),t) ->exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ (forall a,w2n a<w2n rec \/w2n rec+104<=w2n a ->memory t a=memory s a).
Proof.
intros C(fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,Yz5 in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(Yzm(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&_&Room& -> &Mem&Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as<-.
specialize(Room Order);set(rec:=YqL(n2w 104)sp)in*.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,YqL;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yrk _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&rv&w&Args&L&Zero&Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
destruct(Y7v v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw&Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev&Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(YaxC entry z rec parent prev child kind msg ret)as(_&_&Cur&_&Other);try exact Now;try exact Finish;try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity].
exists rec;split;[exact Cur|split;[lia|intros a Above]].
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(destruct Above;[left|right];lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yo in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.
Lemma Yczv {F}(s t:state 64 F)(e rec tab:word 64)field saved:w2n e+280<=dimword 64 ->w2n rec+104<=w2n e ->scratchStart<=w2n rec ->field<280 ->saved<280 ->w2n tab+32<=scratchStart ->Y8(memory s)e field=tab ->YSb s e field saved ->memaddrs t=memaddrs s -> (forall a,w2n a<w2n rec \/w2n rec+104<=w2n a ->memory t a=memory s a) ->Y8(memory t)e field=tab/\ YSb t e field saved.
Proof.
intros Room Gap Floor Fld Saved Low Handle(ptr&n&current&P&N&Count&Dom&Le)Domain Keep.
assert(Ptr:ptr=tab)by(unfold Y8 in Handle;unfold Yl in P;rewrite P in Handle;exact Handle);subst ptr.
assert(H:forall i,i<280 ->Yl t e i=Yl s e i).
{ intros i I;unfold Yl;apply Keep;right;rewrite Yo by lia;lia. }
assert(C:Yl t tab 24=Yl s tab 24).
{ unfold Yl;apply Keep;left;rewrite Yo by(unfold scratchStart in Low;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold Y8;change(theWord(Yl t e field)=tab);rewrite H,P by exact Fld;reflexivity|].
exists tab,n,current;rewrite !H,C,Domain by assumption;auto.
Qed.
Import Qa9u QcQ QdR QZ QbJ Qc5.
Local Transparent Yi.
Theorem Yczw input ctxt s0 k s t msg kind ret hp fp sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaI s hp fp sp ->YbA hp fp sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(Y8(memory s)msg 120)+63<dimword 64 -> (forall i,i=152 \/i=160 ->w2n(Y8(memory s)msg i)+32<=scratchStart) ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ Ycza s msg t child/\YSb t child 168 264/\YSb t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeV input ctxt s0 k _ _ _(strlit "ev")D Site ltac:(cbn;auto))as(parent&Ev).
assert(Prev:Yq6 s)by exact(YeV input ctxt s0 k _ _ _(strlit "cur_cont")D Site ltac:(cbn;auto)).
destruct(YaXc s t parent kind msg ret Ev Prev Kind Msg Run)as(active&record&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
assert(Tick:=Y0x _ _ _ _ _ _ _ _ Body).
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Look&New&Tail& ->).
assert(Arg:vs=[ValWord msg])by(cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists[ValWord msg];split;[exact Args|split;[exact Look|cbn[set_var set_locals clock]in*;lia]]. }
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(Yczt input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)as(e& -> &Handles&A&B).
destruct(YbQA entry u _ Ms New)as(e' & [= <-] &Arena&Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:Ya v(strlit "child")e)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=Y0B _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:YZ v)by exact(YbRK entry u _ Ms(ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered))))New Logic.I).
assert(Pv:Yq6 v)by exact(YaXa _ entry u _ Prev New).
assert(P:Ya v(strlit "parent")parent/\Ya v(strlit "kind")kind/\Ya v(strlit "msg")msg)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P&K&M).
destruct(Yczu v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec&Cur&Gap&Keep).
destruct(YbRL v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' &Cur' &Floor);rewrite Cur in Cur';injection Cur' as<-.
destruct Handles as(Addr&Stor).
change(Y8(memory v)e 168=Y8(memory s)msg 152)in Addr.
change(Y8(memory v)e 176=Y8(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(Yczv v z e rec _ 168 264(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_introl eq_refl))Addr A Dom Keep)as(Addr' &A').
destruct(Yczv v z e rec _ 176 272(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_intror eq_refl))Stor B Dom Keep)as(Stor' &B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.
End QGm.
Module QaZi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 Qbe QaR QfR Qqm QJ QQT Qbu QaJo Qh3 QaP QaZa.
Definition Yczx(p sibling child:word 64):=if bool_decide(child=p)then sibling else child.
Definition YWG(live:word 64->Prop)p leaf i:=live i/\i<>p/\i<>leaf.
Definition Yczy(m:YEE)nodes bits(live:word 64->Prop)(tag:word 64->word 64):=forall i off,live i ->tag i<>bits ->(off=8 \/off=16) ->Ygl m nodes(Ygl m nodes i off)0=i.
Theorem Yczz {F}(s:state 64 F) (after:YEE)nodes bits live tag parent sibling leaf:YqH s nodes bits live tag ->Yczy(memory s)nodes bits live tag ->Ygl(memory s)nodes leaf 0=parent ->YWG live parent leaf sibling ->w2n(tag parent)<w2n(tag sibling) -> (forall i,live i ->Ygl after nodes i 24=tag i) -> (forall i off,YWG live parent leaf i ->tag i<>bits ->(off=8 \/off=16) ->Ygl after nodes i off=Yczx parent sibling(Ygl(memory s)nodes i off)) ->YqH(set_memory after s)nodes bits(YWG live parent leaf)tag.
Proof.
intros Ordered Parents Back Sib Strict Tags Kids i Keep.
destruct Keep as(L&NP&NL);pose proof(Ordered i L)as(T&Bound&Branch).
assert(Valid:forall j off value,Ylz s nodes i off j ->Ygl after nodes i off=value ->Ylz(set_memory after s)nodes i off value).
{ intros j off v[_ Dom]Eq;split;[|exact Dom];unfold YfQ;change(after(Yb1 nodes i(n2w off))=Word v).
rewrite<-(Eq);apply loaded_word. }
split;[exact(Valid _ _ _ T(Tags i L))|split;[exact Bound|]].
intro Internal;destruct(Branch Internal)as(l&h&LL&HH&VL&VH&SL&SH).
assert(Next:forall j off,Ylz s nodes i off j ->(off=8 \/off=16) ->live j ->w2n(tag i)<w2n(tag j) ->Ylz(set_memory after s)nodes i off(Yczx parent sibling j) /\ YWG live parent leaf(Yczx parent sibling j) /\w2n(tag i)<w2n(tag(Yczx parent sibling j))).
{ intros j off Slot Lane LJ SJ;pose proof(Y4y _ _ _ _ _ Slot)as Read.
split;[apply(Valid _ _ _ Slot);rewrite(Kids i off(conj L(conj NP NL))Internal Lane),Read;reflexivity|].
assert(NotLeaf:j<>leaf)by(intro Eq;pose proof(Parents i off L Internal Lane)as P;rewrite Read,Eq,Back in P;congruence).
unfold Yczx;destruct(bool_decide(j=parent))eqn:E.
- apply bool_decide_spec in E;rewrite E in SJ;split;[exact Sib|exact(N.lt_trans _ _ _ SJ Strict)].
- assert(D:j<>parent)by(intro X;assert(bool_decide(j=parent)=true)by(apply bool_decide_spec;assumption);congruence).
split;[repeat split;assumption|exact SJ]. }
destruct(Next l 8 LL(or_introl eq_refl)VL SL)as(A&B&C).
destruct(Next h 16 HH(or_intror eq_refl)VH SH)as(D&E&G).
exists(Yczx parent sibling l),(Yczx parent sibling h);auto 7.
Qed.
End QaZi.
Module QaZj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJb QQT QaJc QaJd QeM QaJj Qbu QaJl QaZV QaJo QaJi Qmw Qae QaZW QUR Qaa QaZX QaP.
Lemma Yd00 tab nodes order cap(j:word 64)off:YmX tab nodes order cap ->w2n j<=cap ->off<88 ->YfR order j<>(tab+n2w off)%w.
Proof. intros(A&B&C)J O E;apply(f_equal w2n)in E;rewrite(YOL _ _ _ C J),Yo in E;pose proof(w2n_lt order);lia. Qed.
Lemma Yd01 tab nodes order cap(i j:word 64)off:YmX tab nodes order cap ->w2n i<=cap ->w2n j<=cap ->off<32 ->YfR order j<>Yb1 nodes i(n2w off).
Proof. intros R I J O Eq;exact(proj1(YbXk _ _ _ _ i i j off R I I J O)(eq_sym Eq)). Qed.
Lemma Yd02 m tab nodes order leaf cap j:YmX tab nodes order cap ->w2n j<=cap ->w2n leaf<=cap -> (leaf<>Y8 m tab 56 ->YcyY m nodes leaf cap) ->YcBd m tab nodes leaf(YfR order j)=m(YfR order j).
Proof.
intros R J L Path.
assert(H:forall off,off<88 ->YfR order j<>(tab+n2w off)%w)by(exact(fun off=>Yd00 _ _ _ _ _ _ R J)).
assert(N:forall i off,w2n i<=cap ->off<32 ->YfR order j<>Yb1 nodes i(n2w off))by(intros i off I O;exact(Yd01 _ _ _ _ _ _ _ R I J O)).
unfold YcBd;destruct(bool_decide(leaf=Y8 m tab 56))eqn:E.
- unfold YYk;rewrite YyQ by(apply H;lia);rewrite YyQ by(apply N;lia);rewrite YyQ by(apply H;lia);reflexivity.
- assert(D:leaf<>Y8 m tab 56)by(intro Eq;assert(bool_decide(leaf=Y8 m tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P&G&S);unfold YcBT,YYk,YcBP.
rewrite YyQ by(apply H;lia);rewrite YyQ by(apply N;[exact L|lia]).
rewrite YyQ by(apply H;lia);rewrite YyQ by(apply N;[exact P|lia]).
rewrite YyQ;[rewrite YyQ by(apply N;[exact S|lia]);reflexivity|].
unfold YcBM;lazymatch goal with|- _<>(if ?g then _ else _)=>destruct g end;[apply H;lia|].
lazymatch goal with|- _<>(if ?g then _ else _)=>destruct g end;apply N;[exact G|lia|exact G|lia].
Qed.
Theorem Yd03 m tab leaf cap j:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in let moved:=theWord(m(YfR order last))in YmX tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n j<=cap ->w2n leaf<=cap ->(leaf<>Y8 m tab 56 ->YcyY m nodes leaf cap) ->YIP m tab leaf(YfR order j)=if bool_decide(pos=last)then m(YfR order j)else if bool_decide(j=pos)then Word moved else m(YfR order j).
Proof.
intros nodes order pos last moved R P M J L Path;set(ready:=YVV m tab leaf).
assert(Head:Y8 ready tab 56=Y8 m tab 56)by(exact(Ycyd _ _ _ cap R P M)).
lazymatch goal with|- _= ?rhs=>change(YcBd ready tab nodes leaf(YfR order j)=rhs)end.
rewrite(Yd02 ready tab nodes order leaf cap j R J L ltac:(rewrite Head;intro Ne;exact(Ycyc _ _ _ cap R P M L(Path Ne)))).
unfold ready,YVV;fold nodes last;change(theWord(m(Yb1 nodes leaf(n2w 16))))with pos.
rewrite YyQ by(exact(Yd00 tab nodes order cap j 24 R J ltac:(lia))).
unfold YcBa;fold order moved;unfold YcBY;destruct(bool_decide(pos=last));[reflexivity|].
rewrite YyQ by(exact(Yd01 tab nodes order cap moved j 16 R M J ltac:(lia))).
destruct(bool_decide(j=pos))eqn:E.
- apply bool_decide_spec in E;subst j;apply put_at.
- apply YyQ;intro Same;apply(f_equal w2n)in Same;destruct R as(_&_&OR).
rewrite(YOL _ _ _ OR J),(YOL _ _ _ OR P)in Same.
assert(Eq:j=pos)by(apply w2n_11;lia);assert(bool_decide(j=pos)=true)by(apply bool_decide_spec;exact Eq);congruence.
Qed.
End QaZj.
Module QaZk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJb QQT QaJc QaJd QaJo QCu QaP.
Lemma Yd04 nodes cap(i j:word 64)x y:w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->Yb1 nodes i(n2w x)=Yb1 nodes j(n2w y) ->i=j/\x=y.
Proof.
intros Room I J X Y Eq;apply(f_equal w2n)in Eq.
assert(Small:forall n,n<32 ->w2n(n2w n:word 64)=n)by(intros n N;rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Ysb nodes i(n2w x)cap Room I ltac:(rewrite Small by exact X;exact X)), (Ysb nodes j(n2w y)cap Room J ltac:(rewrite Small by exact Y;exact Y)),!Small in Eq by assumption.
destruct(N.lt_trichotomy(w2n i)(w2n j))as[Less|[Same|More]];try lia;split;[apply w2n_11;exact Same|lia].
Qed.
Definition Yd05 off:=off=8 \/off=16.
Theorem Yd06 m tab nodes p g sib leaf cap i off:Ywe tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->Yd05 off ->let changed:=if bool_decide(g=n2w 0)then false else if bool_decide(theWord(m(Yb1 nodes g(n2w 8)))=p)then bool_decide(i=g) &&bool_decide(off=8)else bool_decide(i=g) &&bool_decide(off=16)in Ygl(YYk(YcBP m tab nodes p g sib)tab nodes leaf)nodes i off=if changed then sib else Ygl m nodes i off.
Proof.
intros Sep P G S L I Lane changed;destruct Sep as(T&Safe&R).
assert(O:off<32)by(destruct Lane;lia).
assert(Off:w2n(n2w off:word 64)<32)by(destruct Lane as[->| ->];reflexivity).
assert(H:forall field,field<88 ->Yb1 nodes i(n2w off)<>(tab+n2w field)%w)by(intros field B Eq;exact(YAi tab nodes cap i(n2w off)field(conj T(conj Safe R))I Off B(eq_sym Eq))).
assert(A:forall j,w2n j<=cap ->Yb1 nodes i(n2w off)<>Yb1 nodes j(n2w 0))by(intros j J Eq;destruct(Yd04 nodes cap i j off 0 Safe I J O ltac:(lia)Eq);unfold Yd05 in Lane;lia).
assert(Left:theWord(YR3 m(Yb1 nodes sib(n2w 0))g(Yb1 nodes g(n2w 8)))=theWord(m(Yb1 nodes g(n2w 8)))).
{ rewrite YyQ;[reflexivity|intro Eq;destruct(Yd04 nodes cap g sib 8 0 Safe G S ltac:(lia)ltac:(lia)Eq);lia]. }
unfold Ygl,YYk,YcBP;rewrite YyQ by(apply H;lia);rewrite YyQ by(apply A;exact L);rewrite YyQ by(apply H;lia);rewrite YyQ by(apply A;exact P).
unfold changed,YcBM;destruct(bool_decide(g=n2w 0)).
- rewrite YyQ by(apply H;lia);rewrite YyQ by(apply A;exact S);reflexivity.
- rewrite Left;destruct(bool_decide(theWord(m(Yb1 nodes g(n2w 8)))=p)).
all:lazymatch goal with|- context[bool_decide(?a= ?b) &&bool_decide(?o= ?x)]=>destruct(bool_decide(a=b))eqn:Ei;destruct(bool_decide(o=x))eqn:Eo end.
all:cbn[andb];try solve[apply bool_decide_spec in Ei,Eo;subst;rewrite put_at;reflexivity].
all:rewrite YyQ;[rewrite YyQ by(apply A;exact S);reflexivity|].
all:intro Eq;lazymatch type of Eq with _=Yb1 ?ns ?gr(n2w ?x) =>destruct(Yd04 nodes cap i g off x Safe I G O ltac:(lia)Eq)as[Di Do]end;assert(bool_decide(i=g)=true)by(apply bool_decide_spec;assumption);match type of Do with ?o= ?x=>assert(bool_decide(off=x)=true)by(apply bool_decide_spec;assumption)end;congruence.
Qed.
End QaZk.
Module QaZl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QQT QeM Qbu QaJl QaZV QaJo Qae QaZW QaP QaZj.
Definition Yd07(m:YEE)nodes order(current:word 64) (live:word 64->Prop) (tag:word 64->word 64)bits:=forall j,w2n j<w2n current ->exists i,m(YfR order j)=Word i/\live i/\tag i=bits/\Ygl m nodes i 16=j.
Theorem Yd08 m tab leaf cap current live tag bits(parent:word 64):let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in Y8 m tab 24=current ->0<w2n current ->w2n current<=cap ->YmX tab nodes order cap ->w2n leaf<=cap ->w2n pos<=cap -> (forall i,live i ->w2n i<=cap) ->tag parent<>bits ->Yd07 m nodes order current live tag bits -> (leaf<>Y8 m tab 56 ->YcyY m nodes leaf cap) ->forall j,w2n j<w2n(current-n2w 1)%w ->exists k,YIP m tab leaf(YfR order j)=Word k/\live k/\tag k=bits/\k<>parent/\k<>leaf.
Proof.
intros nodes order pos Count Positive Cap R L P Bounds Internal Entries Path j J.
set(last:=(current-n2w 1)%w)in*.
assert(Small:w2n last<w2n current)by exact(YcyW current Positive).
destruct(Entries last Small)as(moved&Last&ML&MT&MP).
destruct(Entries j ltac:(lia))as(old&Old&OL&OT&OP).
assert(M:w2n(theWord(m(YfR order(Y8 m tab 24-n2w 1)%w)))<=cap)by(rewrite Count;fold last;rewrite Last;exact(Bounds moved ML)).
pose proof(Yd03 m tab leaf cap j R P M ltac:(lia)L Path)as Result.
fold nodes order in Result;fold pos in Result;rewrite Count in Result;fold last in Result;rewrite Last in Result.
destruct(bool_decide(pos=last))eqn:Same.
- apply bool_decide_spec in Same;exists old;rewrite Result,Old;split;[reflexivity|split;[exact OL|split;[exact OT|split]]].
+intro Eq;subst old;contradiction.
+intro Eq;subst old;change(pos=j)in OP;assert(j=last)by congruence;rewrite H in J;lia.
- destruct(bool_decide(j=pos))eqn:At.
+apply bool_decide_spec in At;exists moved;rewrite Result;repeat split;try assumption;try reflexivity;intro Eq;subst moved;try congruence.
change(pos=last)in MP;assert(j=last)by congruence;rewrite H in J;lia.
+exists old;rewrite Result,Old;repeat split;try assumption;try reflexivity;intro Eq;subst old;try congruence.
assert(j=pos)by(symmetry;exact OP);assert(bool_decide(j=pos)=true)by(apply bool_decide_spec;assumption);congruence.
Qed.
End QaZl.
Module QaZm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJd QeM Qbu QaZV QaJo QaJi QCu Qmw Qae QUR QaP QaZk QaZl.
Lemma Yd09 m tab leaf cap i off:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in let moved:=theWord(m(YfR order last))in YmX tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 -> (i<>moved \/off<>16) ->Ygl(YVV m tab leaf)nodes i off=Ygl m nodes i off.
Proof.
intros nodes order pos last moved R P M I O Dist.
pose proof(Ycya _ _ _ _ R)as Sep.
assert(Width:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64)with 18446744073709551616;lia]).
pose proof(YAi tab nodes cap i(n2w off)24 Sep I Width ltac:(lia))as Head.
unfold YVV;fold nodes last;change(theWord(m(Yb1 nodes leaf(n2w 16))))with pos.
unfold Ygl;rewrite YyQ by congruence;unfold YcBa;fold order moved;unfold YcBY.
destruct(bool_decide(pos=last));[reflexivity|].
rewrite YyQ;[rewrite YyQ by(exact(proj1(YbXk _ _ _ _ _ _ _ _ R I M P O)));reflexivity|].
intro Eq;destruct(Yd04 nodes cap i moved off 16(proj1(proj2 Sep))I M O ltac:(lia)Eq);tauto.
Qed.
Theorem Yd0A m tab leaf cap current bits live tag i:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in Y8 m tab 24=current ->0<w2n current ->YmX tab nodes order cap ->w2n pos<=cap ->w2n i<=cap ->tag i<>bits -> (forall j,live j ->w2n j<=cap) ->Yd07 m nodes order current live tag bits ->forall off,Yd05 off ->Ygl(YVV m tab leaf)nodes i off=Ygl m nodes i off.
Proof.
intros nodes order pos Count Positive R P I Internal Bound Slots off Lane.
destruct(Slots _(YcyW current Positive))as(moved&Cell&L&Tag&_).
apply(Yd09 m tab leaf cap i off);fold nodes order pos;rewrite ?Count,?Cell;try assumption.
- exact(Bound moved L).
- destruct Lane;lia.
- left;change(i<>moved);intro E;subst i;contradiction.
Qed.
End QaZm.
Module QaZn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QQT QaJo QaP QaZk.
Definition Yd0B(m:YEE)nodes p g i off:=if bool_decide(g=n2w 0)then false else if bool_decide(Ygl m nodes g 8=p)then bool_decide(i=g) &&bool_decide(off=8)else bool_decide(i=g) &&bool_decide(off=16).
Lemma Yd0C m nodes p g i off:Yd05 off ->i<>n2w 0 -> (Ygl m nodes i off=p ->i=g) -> (g<>n2w 0 ->Ygl m nodes g 8<>Ygl m nodes g 16/\ (Ygl m nodes g 8=p \/Ygl m nodes g 16=p)) ->Yd0B m nodes p g i off=bool_decide(Ygl m nodes i off=p).
Proof.
intros Lane NZ Back Edges;unfold Yd0B;destruct(bool_decide(g=n2w 0))eqn:G.
- symmetry;destruct(bool_decide(Ygl m nodes i off=p))eqn:Found;[|reflexivity].
apply bool_decide_spec in Found,G;specialize(Back Found);congruence.
- assert(Live:g<>n2w 0)by(intro Eq;assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;assumption);congruence).
destruct(Edges Live)as(Dist&Edge).
destruct(bool_decide(i=g))eqn:I.
+apply bool_decide_spec in I;subst i;destruct Lane as[->| ->];destruct(bool_decide(Ygl m nodes g 8=p))eqn:A;destruct(bool_decide(Ygl m nodes g 16=p))eqn:B;try reflexivity;try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);try congruence.
all:destruct Edge as[H|H];match type of H with ?P=>assert(bool_decide P=true)by(apply bool_decide_spec;exact H)end;congruence.
+destruct(bool_decide(Ygl m nodes i off=p))eqn:Found.
*apply bool_decide_spec in Found;assert(bool_decide(i=g)=true)by(apply bool_decide_spec;auto);congruence.
*destruct(bool_decide(Ygl m nodes g 8=p));reflexivity.
Qed.
End QaZn.
Module QaZo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJl QCu Qmw Qae QUR Qlj QaP Q0M.
Lemma Yd0D tab nodes order cap i:YmX tab nodes order cap ->w2n i<=cap -> ~Ycyj tab nodes order cap(Yb1 nodes i(n2w 24)).
Proof.
intros R I[(off&F&E)|[(j&off&J&F&E)|(j&J&E)]].
- apply(YAi tab nodes cap i(n2w 24)off(Ycya _ _ _ _ R)I ltac:(reflexivity)ltac:(destruct F as[->|[->| ->]];lia));symmetry;exact E.
- destruct R as(T&N&O);assert(Safe:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
apply(f_equal w2n)in E;rewrite(Ysb nodes i(n2w 24)cap Safe I ltac:(reflexivity))in E.
assert(S:w2n(n2w off:word 64)<24)by(destruct F as[->|[->| ->]];reflexivity).
rewrite(Ysb nodes j(n2w off)cap Safe J ltac:(lia))in E;change(w2n(n2w 24:word 64))with 24 in E.
destruct(N.lt_trichotomy(w2n i)(w2n j))as[Less|[Same|More]];lia.
- exact(proj1(YbXk _ _ _ _ i i j 24 R I I J ltac:(lia))E).
Qed.
Theorem Yd0E {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf i:YDZ s tab nodes order root bytes current cap live tag ->live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->w2n i<=cap ->YIP(memory s)tab leaf(Yb1 nodes i(n2w 24))=memory s(Yb1 nodes i(n2w 24)).
Proof.
intros Table L T Positive I.
set(a:=Yb1 nodes i(n2w 24)).
apply(Ycyn s tab nodes order root bytes current cap live tag leaf(Yja a(memory s a))Table L T Positive).
- intros b Eq W;change(b=a)in Eq;subst b;exact(Yd0D _ _ _ _ _(proj1 Table)I W).
- reflexivity.
Qed.
End QaZo.
Module QaZp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QQT QaJe QaJo Qh3 QaP QaZa QaZi.
Record journal_parent_links(m:YEE)nodes root bits(live:word 64->Prop)(tag:word 64->word 64):Prop:={
journal_live_nonzero:forall i,live i ->i<>n2w 0;journal_root_parent:Ygl m nodes root 0=n2w 0;journal_children_back:Yczy m nodes bits live tag;journal_children_distinct:forall i,live i ->tag i<>bits ->Ygl m nodes i 8<>Ygl m nodes i 16;journal_parent_edge:forall i,live i ->i<>root ->let p:=Ygl m nodes i 0 in live p/\tag p<>bits/\(Ygl m nodes p 8=i \/Ygl m nodes p 16=i) }.
Lemma Yd0F {F}(s:state 64 F)nodes root bits live tag leaf:YqH s nodes bits live tag ->journal_parent_links(memory s)nodes root bits live tag ->live leaf ->leaf<>root ->let p:=Ygl(memory s)nodes leaf 0 in let sibling:=YcBW(memory s)nodes leaf p in live p/\tag p<>bits/\YWG live p leaf sibling/\w2n(tag p)<w2n(tag sibling).
Proof.
intros Ord Links L Nonroot p sib;destruct Links as[NZ RP Back Dist Parent].
destruct(Parent leaf L Nonroot)as(P&Internal&Edge);fold p in P,Internal,Edge.
split;[exact P|split;[exact Internal|]].
destruct(Ord p P)as(_&_&Kids);destruct(Kids Internal)as(l&h&A&B&LL&HH&SL&SH).
pose proof(Y4y _ _ _ _ _ A)as Left;pose proof(Y4y _ _ _ _ _ B)as Right.
specialize(Dist p P Internal);rewrite Left,Right in Dist,Edge.
unfold sib,YcBW;change(theWord(memory s(Yb1 nodes p(n2w 8))))with(Ygl(memory s)nodes p 8);change(theWord(memory s(Yb1 nodes p(n2w 16))))with(Ygl(memory s)nodes p 16);rewrite Left,Right.
destruct(bool_decide(l=leaf))eqn:Hit.
- apply bool_decide_spec in Hit;split;[split;[exact HH|split;[intro E;rewrite E in SH;lia|congruence]]|exact SH].
- assert(D:l<>leaf)by(intro X;assert(bool_decide(l=leaf)=true)by(apply bool_decide_spec;assumption);congruence).
split;[split;[exact LL|split;[intro E;rewrite E in SL;lia|exact D]]|exact SL].
Qed.
End QaZp.
Module QaZq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJb QQT QaJc QaJd QaJo QCu QaP QaZk.
Lemma Yd0G m tab nodes p g sib leaf cap i off:Ywe tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->off<32 ->(i<>p \/off<>0) ->(i<>leaf \/off<>0) -> (g=n2w 0 \/i<>g \/(off<>8/\off<>16)) ->Ygl(YYk(YcBP m tab nodes p g sib)tab nodes leaf)nodes i off=Ygl(YR3 m(Yb1 nodes sib(n2w 0))g)nodes i off.
Proof.
intros Sep P G S L I O NP NL NG;pose proof(proj1(proj2 Sep))as Safe.
assert(W:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64)with 18446744073709551616;lia]).
assert(H:forall field,field<88 ->Yb1 nodes i(n2w off)<>(tab+n2w field)%w)by(intros f F Eq;exact(YAi tab nodes cap i(n2w off)f Sep I W F(eq_sym Eq))).
assert(N:forall j y,w2n j<=cap ->y<32 ->(i<>j \/off<>y) ->Yb1 nodes i(n2w off)<>Yb1 nodes j(n2w y))by(intros j y J Y Ne Eq;destruct(Yd04 nodes cap i j off y Safe I J O Y Eq);tauto).
unfold Ygl,YYk,YcBP.
rewrite YyQ by(apply H;lia);rewrite YyQ by(apply N;[exact L|lia|exact NL]).
rewrite YyQ by(apply H;lia);rewrite YyQ by(apply N;[exact P|lia|exact NP]).
rewrite YyQ;[reflexivity|];unfold YcBM;destruct(bool_decide(g=n2w 0))eqn:E;[apply H;lia|].
assert(NZ:g<>n2w 0)by(intro X;assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;assumption);congruence).
lazymatch goal with|- _<>(if ?g then _ else _)=>destruct g end;apply N;first[exact G|lia|tauto].
Qed.
Theorem Yd0H m tab nodes p g sib leaf cap i:Ywe tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->i<>p ->i<>leaf ->Ygl(YYk(YcBP m tab nodes p g sib)tab nodes leaf)nodes i 0=if bool_decide(i=sib)then g else Ygl m nodes i 0.
Proof.
intros Sep P G S L I DP DL;rewrite(Yd0G _ _ _ _ _ _ _ cap i 0 Sep P G S L I ltac:(lia) (or_introl DP)(or_introl DL)ltac:(right;right;split;discriminate)).
unfold Ygl;destruct(bool_decide(i=sib))eqn:E;[apply bool_decide_spec in E;subst i;rewrite put_at;reflexivity|].
rewrite YyQ;[reflexivity|intro Eq;destruct(Yd04 nodes cap i sib 0 0(proj1(proj2 Sep))I S ltac:(lia)ltac:(lia)Eq)as[D _];assert(bool_decide(i=sib)=true)by(apply bool_decide_spec;assumption);congruence].
Qed.
Theorem Yd0I m tab nodes p g sib leaf cap i:Ywe tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap -> (g=n2w 0 \/i<>g) ->Ygl(YYk(YcBP m tab nodes p g sib)tab nodes leaf)nodes i 16=Ygl m nodes i 16.
Proof.
intros Sep P G S L I DG;rewrite(Yd0G _ _ _ _ _ _ _ cap i 16 Sep P G S L I ltac:(lia)ltac:(right;discriminate)ltac:(right;discriminate)ltac:(tauto)).
unfold Ygl;rewrite YyQ;[reflexivity|intro Eq;destruct(Yd04 nodes cap i sib 16 0(proj1(proj2 Sep))I S ltac:(lia)ltac:(lia)Eq);lia].
Qed.
End QaZq.
Module QaZr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJb QQT QaJc QaJd Qbu QCu QaP.
Theorem Yd0J m tab nodes p g sib leaf cap:Ywe tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->Y8(YYk(YcBP m tab nodes p g sib)tab nodes leaf)tab 56=if bool_decide(g=n2w 0)then sib else Y8 m tab 56.
Proof.
intros Sep P G S L;assert(A:forall i off,w2n i<=cap ->w2n off<32 -> (tab+n2w 56)%w<>Yb1 nodes i off)by(intros i off I O;exact(YAi tab nodes cap i off 56 Sep I O ltac:(lia))).
unfold Y8,YYk,YcBP.
rewrite YyQ by frame_offsets;rewrite YyQ by(apply A;[exact L|reflexivity]);rewrite YyQ by frame_offsets;rewrite YyQ by(apply A;[exact P|reflexivity]).
unfold YcBM;destruct(bool_decide(g=n2w 0));[rewrite put_at;reflexivity|].
lazymatch goal with|- context[YR3 _(if ?e then _ else _)_ _]=>destruct e end;rewrite YyQ by(apply A;[exact G|reflexivity]);rewrite YyQ by(apply A;[exact S|reflexivity]);reflexivity.
Qed.
Theorem Yd0K m tab nodes leaf cap:Ywe tab nodes cap ->w2n leaf<=cap ->Y8(YYk(YR3 m(tab+n2w 56)%w(n2w 0))tab nodes leaf)tab 56=n2w 0.
Proof. intros S B;unfold Y8,YYk;rewrite YyQ by frame_offsets;rewrite YyQ by(exact(YAi tab nodes cap leaf(n2w 0)56 S B ltac:(reflexivity)ltac:(lia)));rewrite put_at;reflexivity. Qed.
End QaZr.
Module QaZs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QaJo QaP QaZi QaZk QaZp.
Definition Yd0L(root p sibling:word 64):=if bool_decide(root=p)then sibling else root.
Definition Yd0M(sibling grand i old:word 64):=if bool_decide(i=sibling)then grand else old.
Lemma Yd0N p sibling:Yczx p sibling p=sibling.
Proof. unfold Yczx;destruct(bool_decide(p=p))eqn:E;[reflexivity|assert(bool_decide(p=p)=true)by(apply bool_decide_spec;reflexivity);congruence]. Qed.
Lemma Yd0O p sibling c:c<>p ->Yczx p sibling c=c.
Proof. intro D;unfold Yczx;destruct(bool_decide(c=p))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. Qed.
Theorem Yd0P m after nodes root bits live tag leaf p sib g:journal_parent_links m nodes root bits live tag ->live root ->live leaf ->leaf<>root ->tag leaf=bits ->Ygl m nodes leaf 0=p ->Ygl m nodes p 0=g ->YWG live p leaf sib ->Ygl m nodes sib 0=p -> ((Ygl m nodes p 8=leaf/\Ygl m nodes p 16=sib) \/ (Ygl m nodes p 8=sib/\Ygl m nodes p 16=leaf)) -> (forall i off,live i ->tag i<>bits ->Yd05 off ->live(Ygl m nodes i off)) -> (forall i,YWG live p leaf i ->Ygl after nodes i 0=Yd0M sib g i(Ygl m nodes i 0)) -> (forall i off,YWG live p leaf i ->tag i<>bits ->Yd05 off ->Ygl after nodes i off=Yczx p sib(Ygl m nodes i off)) ->journal_parent_links after nodes(Yd0L root p sib)bits(YWG live p leaf)tag.
Proof.
intros Links Root L NR Leaf Pl Pg Sib Ps Pair ChildLive Par Ch.
destruct Links as[NZ Rp Back Dist Parent].
destruct(Parent leaf L NR)as(P&PI&AtParent);rewrite Pl in P,PI,AtParent.
pose proof Sib as(SL&SP&SD).
assert(Grole:p<>root ->YWG live p leaf g/\tag g<>bits/\(Ygl m nodes g 8=p \/Ygl m nodes g 16=p)).
{ intro Ne;destruct(Parent p P Ne)as(GL&GI&E);rewrite Pg in GL,GI,E.
assert(GP:g<>p).
{ intro Eq;subst g;destruct E as[E|E];assert(B:=Dist p P PI);destruct Pair as[(A&B')|(A&B')];congruence. }
split;[split;[exact GL|split;[exact GP|congruence]]|auto]. }
assert(NonLeaf:forall i off,YWG live p leaf i ->tag i<>bits ->Yd05 off ->Ygl m nodes i off<>leaf/\Ygl m nodes i off<>sib).
{ intros i off(V&Ne&_)Internal Lane;pose proof(Back i off V Internal Lane)as B;split;intro Eq;rewrite Eq in B;congruence. }
assert(Changed:forall i off,YWG live p leaf i ->tag i<>bits ->Yd05 off ->let c:=Ygl m nodes i off in YWG live p leaf(Yczx p sib c) /\ Ygl after nodes(Yczx p sib c)0=i).
{ intros i off Keep Internal Lane c;destruct(NonLeaf i off Keep Internal Lane)as(NL&NS).
pose proof(Back i off(proj1 Keep)Internal Lane)as B;fold c in B,NL,NS.
destruct(classical_dec(c=p))as[Eq|D].
- rewrite Eq,Yd0N in*;split;[exact Sib|rewrite(Par sib Sib);unfold Yd0M;destruct(bool_decide(sib=sib))eqn:S].
+congruence.
+assert(bool_decide(sib=sib)=true)by(apply bool_decide_spec;reflexivity);congruence.
- rewrite Yd0O by exact D;assert(K:YWG live p leaf c)by(split;[exact(ChildLive i off(proj1 Keep)Internal Lane)|auto]).
split;[exact K|rewrite(Par c K);unfold Yd0M;destruct(bool_decide(c=sib))eqn:E;[apply bool_decide_spec in E;contradiction|exact B]]. }
constructor.
- intros i K;exact(NZ i(proj1 K)).
- unfold Yd0L;destruct(bool_decide(root=p))eqn:E.
+apply bool_decide_spec in E;rewrite(Par sib Sib);unfold Yd0M;destruct(bool_decide(sib=sib))eqn:D;[congruence|assert(bool_decide(sib=sib)=true)by(apply bool_decide_spec;reflexivity);congruence].
+assert(K:YWG live p leaf root)by(split;[exact Root|split;[intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;assumption);congruence|congruence]]).
rewrite(Par root K);unfold Yd0M;destruct(bool_decide(root=sib))eqn:D;[apply bool_decide_spec in D;exfalso;apply(NZ p P);congruence|exact Rp].
- intros i off K Internal Lane;rewrite(Ch i off K Internal Lane);exact(proj2(Changed i off K Internal Lane)).
- intros i K Internal;rewrite(Ch i 8 K Internal(or_introl eq_refl)),(Ch i 16 K Internal(or_intror eq_refl)).
destruct(NonLeaf i 8 K Internal(or_introl eq_refl))as(_&A);destruct(NonLeaf i 16 K Internal(or_intror eq_refl))as(_&B).
pose proof(Dist i(proj1 K)Internal);unfold Yczx;destruct(bool_decide(Ygl m nodes i 8=p))eqn:X;destruct(bool_decide(Ygl m nodes i 16=p))eqn:Y;try(apply bool_decide_spec in X);try(apply bool_decide_spec in Y);congruence.
- intros i K NotRoot;pose proof K as(V&NP&NL);rewrite(Par i K);unfold Yd0M.
destruct(bool_decide(i=sib))eqn:E.
+apply bool_decide_spec in E;assert(D:p<>root)by(intro X;unfold Yd0L in NotRoot;assert(bool_decide(root=p)=true)as Q by(apply bool_decide_spec;congruence);rewrite Q in NotRoot;contradiction).
destruct(Grole D)as(GK&GI&GE);split;[exact GK|split;[exact GI|]].
rewrite(Ch g 8 GK GI(or_introl eq_refl)),(Ch g 16 GK GI(or_intror eq_refl));destruct GE as[->| ->];rewrite Yd0N;auto.
+assert(NS:i<>sib)by(intro X;assert(bool_decide(i=sib)=true)by(apply bool_decide_spec;assumption);congruence).
assert(IR:i<>root).
{ intro X;unfold Yd0L in NotRoot;destruct(bool_decide(root=p))eqn:B;[apply bool_decide_spec in B|];congruence. }
destruct(Parent i V IR)as(Q&QI&Edge);set(q:=Ygl m nodes i 0)in*.
assert(QP:q<>p)by(intro X;rewrite X in Edge;destruct Pair as[(A&B)|(A&B)];destruct Edge;congruence).
assert(QK:YWG live p leaf q)by(split;[exact Q|split;congruence]).
split;[exact QK|split;[exact QI|]];rewrite(Ch q 8 QK QI(or_introl eq_refl)),(Ch q 16 QK QI(or_intror eq_refl)).
destruct Edge as[Eleft|Eright];[left;rewrite Eleft|right;rewrite Eright];apply Yd0O;exact NP.
Qed.
End QaZs.
Module QaZt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJb QaJc QaJe QeM QaJj Qbu QaJl QaZV QaJo QUR Qlj Qh3 QaZX QaP QaZa QaZi QaZm QaZn QaZo QaZk QaZp QaZl QaZq QaZr QaZs.
Theorem Yd0Q {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Ygl m nodes leaf 0 in let sib:=YcBW m nodes leaf p in YDZ s tab nodes order root bytes current cap live tag ->journal_parent_links m nodes root bits live tag ->Yd07 m nodes order current live tag bits ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->let g:=Ygl m nodes p 0 in let after:=YIP m tab leaf in Y8 after tab 56=Yd0L root p sib/\ (forall i,YWG live p leaf i ->Ygl after nodes i 0=Yd0M sib g i(Ygl m nodes i 0)) /\ (forall i,live i ->tag i=bits ->Ygl after nodes i 16=Ygl(YVV m tab leaf)nodes i 16) /\ (forall i off,YWG live p leaf i ->tag i<>bits ->Yd05 off ->Ygl after nodes i off=Yczx p sib(Ygl m nodes i off)).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots).
pose proof Tree as(Order&RootLive&Idx&Leaves).
assert(N:Y8 m tab 40=nodes)by(unfold m,Y8,Yl in*;rewrite Nodes;reflexivity).
assert(O:Y8 m tab 48=order)by(unfold m,Y8,Yl in*;rewrite Ord;reflexivity).
assert(K:Y8 m tab 24=current)by(unfold m,Y8,Yl in*;rewrite Count;reflexivity).
assert(H:Y8 m tab 56=root)by(unfold m,Y8,Yl in*;rewrite Root;reflexivity).
destruct(Yd0F s nodes root bits live tag leaf Order Links L Nonroot)as(P&IP&Sib&Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=Ygl m nodes p 0).
set(ready:=YVV m tab leaf).
destruct(Leaves leaf L Leaf)as(PB&_);change(w2n(Ygl m nodes leaf 16)<=cap)in PB.
destruct(Entries _(YcyW current Pos))as(moved&Cell&ML&MT&MP).
assert(M:w2n(theWord(m(YfR order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx _ ML)).
assert(Head:Y8 ready tab 56=root)by(rewrite<-H;apply(Ycyd _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->Ygl ready nodes i 0=Ygl m nodes i 0).
{ intros i I;rewrite<-N;apply(Yd09 _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->Yd05 off ->Ygl ready nodes i off=Ygl m nodes i off).
{ intros i off V Internal Lane;rewrite<-N;apply(Yd0A _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:YcBW ready nodes leaf p=sib).
{ unfold sib,YcBW;change(theWord(ready(Yb1 nodes p(n2w 8))))with(Ygl ready nodes p 8);change(theWord(ready(Yb1 nodes p(n2w 16))))with(Ygl ready nodes p 16);rewrite(Kid _ 8 P IP(or_introl eq_refl)),(Kid _ 16 P IP(or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g/\tag g<>bits/\(Ygl m nodes g 8=p \/Ygl m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap)by(destruct(classical_dec(g=n2w 0))as[->|D];[apply N.le_0_l|exact(Idx _(proj1(Grole D)))]).
assert(Final:YIP m tab leaf=YYk(YcBP ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with|- _= ?rhs=>change(YcBd ready tab(Y8 m tab 40)leaf=rhs)end;rewrite N;unfold YcBd;rewrite Head.
destruct(bool_decide(leaf=root))eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold YcBT;fold(Ygl ready nodes leaf 0);rewrite(Pr leaf(Idx _ L));fold p;fold(Ygl ready nodes p 0);rewrite(Pr p(Idx _ P));fold g.
lazymatch goal with|- _= ?rhs=>change(YYk(YcBP ready tab nodes p g(YcBW ready nodes leaf p))tab nodes leaf=rhs)end;rewrite SibReady;reflexivity. }
cbv zeta;split.
- rewrite Final,(Yd0J _ _ _ _ _ _ _ cap(Ycya _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L)),Head.
unfold Yd0L;destruct(bool_decide(root=p))eqn:B;destruct(bool_decide(g=n2w 0))eqn:E;try reflexivity.
+apply bool_decide_spec in B;assert(Q:g=n2w 0)by(unfold g;rewrite<-B;exact RootPar).
assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;exact Q);congruence.
+apply bool_decide_spec in E;assert(D:p<>root)by(intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;congruence);congruence).
destruct(Parent p P D)as(GV&_);exfalso;apply(NZ g GV);exact E.
- split.
+intros i(V&NP&NL);rewrite Final,(Yd0H _ _ _ _ _ _ _ cap i(Ycya _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib))(Idx _ L)(Idx _ V)NP NL),(Pr i(Idx _ V));reflexivity.
+split.
*intros i V It;rewrite Final;apply(Yd0I _ _ _ _ _ _ _ cap i(Ycya _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L) (Idx _ V)).
destruct(classical_dec(g=n2w 0));[auto|right;intro Eq;destruct(Grole n)as(_&GI&_);congruence].
*intros i off(V&_&_)Internal Lane;rewrite Final.
rewrite(Yd06 ready tab nodes p g sib leaf cap i off(Ycya _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L) (Idx _ V)Lane).
change((if Yd0B ready nodes p g i off then sib else Ygl ready nodes i off)=Yczx p sib(Ygl m nodes i off));rewrite(Yd0C ready nodes p g i off Lane(NZ _ V)).
-- rewrite(Kid i off V Internal Lane);reflexivity.
-- rewrite(Kid i off V Internal Lane);intro Child;pose proof(Back i off V Internal Lane)as B;rewrite Child in B;symmetry;exact B.
-- intro G;destruct(Grole G)as(GV&GI&Edge);rewrite(Kid g 8 GV GI(or_introl eq_refl)),(Kid g 16 GV GI(or_intror eq_refl));auto.
Qed.
Theorem Yd0R {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Ygl m nodes leaf 0 in let sib:=YcBW m nodes leaf p in YDZ s tab nodes order root bytes current cap live tag ->journal_parent_links m nodes root bits live tag ->Yd07 m nodes order current live tag bits ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->YqH(set_memory(YIP m tab leaf)s)nodes bits(YWG live p leaf)tag.
Proof.
intros m bits p sib T Links Entries Pos L Tag D.
pose proof T as(_&_&_&_&_&_&_& (Order&_&Bounds&_) &_).
destruct(Yd0F s nodes root bits live tag leaf Order Links L D)as(_&_&S&Strict).
destruct(Yd0Q s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(_&_&_&Kids).
apply(Yczz s _ nodes bits live tag p sib leaf Order(journal_children_back _ _ _ _ _ _ Links)eq_refl S Strict).
- intros i V;unfold Ygl,m;rewrite(Yd0E s tab nodes order root bytes current cap live tag leaf i T L Tag Pos(Bounds i V)).
exact(Y4y _ _ _ _ _(proj1(Order i V))).
- exact Kids.
Qed.
End QaZt.
Module QaZu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QaJl QCu Qae QUR Qlj QaP Q0M QaZj Qa6.
Lemma Yd0S tab nodes order cap f:YmX tab nodes order cap ->f<88 ->f<>24 ->f<>56 ->f<>72 -> ~Ycyj tab nodes order cap(tab+n2w f)%w.
Proof.
intros R F A B C[(off&D&E)|[(j&off&J&D&E)|(j&J&E)]].
- destruct D as[->|[->| ->]];apply YdC in E;try congruence;change(dimword 64)with 18446744073709551616;lia.
- exact(YAi tab nodes cap j(n2w off)f(Ycya _ _ _ _ R)J ltac:(destruct D as[->|[->| ->]];reflexivity)F E).
- exact(Yd00 tab nodes order cap j f R J F(eq_sym E)).
Qed.
Theorem Yd0T {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf f:YDZ s tab nodes order root bytes current cap live tag ->live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->f<88 ->f<>24 ->f<>56 ->f<>72 ->YIP(memory s)tab leaf(tab+n2w f)%w=memory s(tab+n2w f)%w.
Proof.
intros T L Tag Pos F0 A B C;set(a:=(tab+n2w f)%w).
apply(Ycyn s tab nodes order root bytes current cap live tag leaf(Yja a(memory s a))T L Tag Pos).
- intros b Eq Inside;change(b=a)in Eq;subst b;exact(Yd0S tab nodes order cap f(proj1 T)F0 A B C Inside).
- reflexivity.
Qed.
End QaZu.
Module QaZv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJd QeM Qbu QaJl QaZV QaJo QaJi QCu Qae QaZW QUR QaP.
Import QaZl QaZm QaZj.
Lemma Yd0U m tab leaf cap:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in let last:=(Y8 m tab 24-n2w 1)%w in let moved:=theWord(m(YfR order last))in YmX tab nodes order cap ->w2n moved<=cap ->pos<>last ->Ygl(YVV m tab leaf)nodes moved 16=pos.
Proof.
intros nodes order pos last moved R M Ne.
pose proof(YAi tab nodes cap moved(n2w 16)24(Ycya _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as H.
unfold YVV;fold nodes last;change(theWord(m(Yb1 nodes leaf(n2w 16))))with pos.
unfold Ygl;rewrite YyQ by congruence;unfold YcBa;fold order moved;unfold YcBY.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|rewrite put_at;reflexivity].
Qed.
Theorem Yd0V m tab leaf current cap live tag bits j k:let nodes:=Y8 m tab 40 in let order:=Y8 m tab 48 in let pos:=Ygl m nodes leaf 16 in Y8 m tab 24=current ->0<w2n current ->w2n current<=cap ->YmX tab nodes order cap ->w2n leaf<=cap ->w2n pos<=cap ->(forall i,live i ->w2n i<=cap) ->Yd07 m nodes order current live tag bits -> (leaf<>Y8 m tab 56 ->YcyY m nodes leaf cap) ->w2n j<w2n(current-n2w 1)%w ->YIP m tab leaf(YfR order j)=Word k ->Ygl(YVV m tab leaf)nodes k 16=j.
Proof.
intros nodes order pos C Pos Size R L P Bound Entries Path J Read;set(last:=(current-n2w 1)%w)in*.
pose proof(YcyW current Pos)as Last;fold last in Last.
destruct(Entries last Last)as(moved&End&ML&MT&MP).
destruct(Entries j ltac:(lia))as(old&Pre&OL&OT&OP).
assert(M:w2n(theWord(m(YfR order(Y8 m tab 24-n2w 1)%w)))<=cap)by(rewrite C;fold last;rewrite End;exact(Bound _ ML)).
assert(Other:old<>moved)by(intro E;rewrite E,MP in OP;rewrite<-OP in J;lia).
pose proof(Yd03 m tab leaf cap j R P M ltac:(lia)L Path)as View.
fold nodes order in View;fold pos in View;rewrite C in View;fold last in View;rewrite End in View.
assert(OldPos:Ygl(YVV m tab leaf)nodes old 16=j).
{ rewrite<-OP;unfold nodes;apply(Yd09 _ _ _ cap);fold nodes order pos;try assumption.
- exact(Bound _ OL).
- lia.
- left;rewrite C;fold last;rewrite End;exact Other. }
destruct(bool_decide(pos=last))eqn:Same.
- rewrite Read,Pre in View;injection View as ->;exact OldPos.
- destruct(bool_decide(j=pos))eqn:At.
+apply bool_decide_spec in At;rewrite Read in View;injection View as ->;rewrite At;pose proof(Yd0U m tab leaf cap R M)as Move;fold nodes order pos in Move;rewrite C in Move;fold last in Move;rewrite End in Move;apply Move;intro E;assert(bool_decide(pos=last)=true)by(apply bool_decide_spec;exact E);congruence.
+rewrite Read,Pre in View;injection View as ->;exact OldPos.
Qed.
End QaZv.
Module QaZw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk Qe2 QaR QfR Qqm QJ QaJe Qbu QaJl QaJo Qlj QaP QaZa QaZi QaZp QaZl QaZs QaZt.
Theorem Yd0W {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Ygl m nodes leaf 0 in YDZ s tab nodes order root bytes current cap live tag ->journal_parent_links m nodes root bits live tag ->Yd07 m nodes order current live tag bits ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->journal_parent_links(YIP m tab leaf)nodes(Y8(YIP m tab leaf)tab 56)bits(YWG live p leaf)tag.
Proof.
intros m bits p T Links Entries Pos L Tag D.
destruct(Yd0Q s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(R&Par&_&Ch);fold m p in R,Par,Ch;rewrite R.
set(sib:=YcBW m nodes leaf p);set(g:=Ygl m nodes p 0).
pose proof T as(_&_&_&_&_&_&_& (Ord&Root&_) &_).
destruct(Yd0F s nodes root bits live tag leaf Ord Links L D)as(P&PI&S&_).
fold m p sib in P,PI,S,Par,Ch.
pose proof Links as K;destruct K as[NZ RP Back Dist Parent].
destruct(Parent leaf L D)as(_&_&E);fold p in E.
assert(Pair:(Ygl m nodes p 8=leaf/\Ygl m nodes p 16=sib) \/ (Ygl m nodes p 8=sib/\Ygl m nodes p 16=leaf)).
{ unfold sib,YcBW;change(theWord(m(Yb1 nodes p(n2w 8))))with(Ygl m nodes p 8).
destruct(bool_decide(Ygl m nodes p 8=leaf))eqn:Hit.
- apply bool_decide_spec in Hit;left;auto.
- assert(Ne:Ygl m nodes p 8<>leaf)by(intro X;assert(bool_decide(Ygl m nodes p 8=leaf)=true)by(apply bool_decide_spec;assumption);congruence).
right;split;[reflexivity|tauto]. }
apply(Yd0P m(YIP m tab leaf)nodes root bits live tag leaf p sib g Links Root L D Tag eq_refl eq_refl S).
- destruct Pair as[[_ A]|[A _]];[rewrite<-A;apply Back;first[assumption|right;reflexivity]|rewrite<-A;apply Back;first[assumption|left;reflexivity]].
- exact Pair.
- intros i off V Int Lane;destruct(Ord i V)as(_&_&Next);destruct(Next Int)as(l&h&A&B&LL&HH&_).
unfold m;destruct Lane as[->| ->];[rewrite(Y4y _ _ _ _ _ A)|rewrite(Y4y _ _ _ _ _ B)];assumption.
- exact Par.
- exact Ch.
Qed.
End QaZw.
Module QaZx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ QeM Qbu QaJl QaZV QaJo QaZW QUR Qlj QaP QaZi QaZp QaZl QaZt QaZv.
Theorem Yd0X {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=Ygl m nodes leaf 0 in YDZ s tab nodes order root bytes current cap live tag ->journal_parent_links m nodes root bits live tag ->Yd07 m nodes order current live tag bits ->0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->Yd07(YIP m tab leaf)nodes order(current-n2w 1)%w(YWG live p leaf)tag bits/\ forall i,YWG live p leaf i ->tag i=bits ->w2n(Ygl(YIP m tab leaf)nodes i 16)<=cap.
Proof.
intros m bits p T Links Entries Pos L Tag D;pose proof T as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&_).
pose proof Tree as(_&_&Idx&Leaves).
assert(N:Y8 m tab 40=nodes)by(unfold m,Y8,Yl in*;rewrite Nodes;reflexivity).
assert(O:Y8 m tab 48=order)by(unfold m,Y8,Yl in*;rewrite Ord;reflexivity).
assert(C:Y8 m tab 24=current)by(unfold m,Y8,Yl in*;rewrite Count;reflexivity).
assert(H:Y8 m tab 56=root)by(unfold m,Y8,Yl in*;rewrite Root;reflexivity).
pose proof(proj1(Leaves leaf L Tag))as P;change(w2n(Ygl m nodes leaf 16)<=cap)in P.
pose proof(YbXv s nodes root bits cap live tag leaf Tree L Tag D)as Path;change(YcyY m nodes leaf cap)in Path.
destruct(Yd0Q s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(_&_&LeafPos&_);fold m bits in LeafPos.
destruct(Entries _(YcyW current Pos))as(moved&End&ML&MT&MP).
assert(M:w2n(theWord(m(YfR order(current-n2w 1)%w)))<=cap)by(rewrite End;exact(Idx _ ML)).
destruct(journal_parent_edge _ _ _ _ _ _ Links leaf L D)as(_&PI&_);fold p in PI.
split.
- intros j J.
pose proof(Yd08 m tab leaf cap current live tag bits p)as Q;rewrite N,O,C in Q.
destruct(Q eq_refl Pos Cap R(Idx _ L)P Idx PI Entries(fun _=>Path)j J)as(k&Read&Alive&Terminal&NP&NL).
exists k;split;[exact Read|split;[split;[exact Alive|auto]|split;[exact Terminal|]]].
rewrite(LeafPos k Alive Terminal).
pose proof(Yd0V m tab leaf current cap live tag bits j k)as Inverse;rewrite N,O,C in Inverse.
exact(Inverse eq_refl Pos Cap R(Idx _ L)P Idx Entries(fun _=>Path)J Read).
- intros i(V&_&_)It;rewrite(LeafPos i V It).
pose proof(Ycyb m tab leaf cap i 16)as Field;rewrite N,O,C in Field.
destruct(Field R P M(Idx _ V)ltac:(lia))as[Old|[_ Changed]];rewrite ?Old,?Changed;[exact(proj1(Leaves i V It))|exact P].
Qed.
End QaZx.
Module Q1y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QaL Qbu QaJl QaZV QaJo Qlj QaZX QaP QaZi QaZp QaZl QaZs QaZt QaZu QaZw QaZx.
Definition Yzb {F}(s:state 64 F)tab nodes order root bytes current cap live tag:=YDZ s tab nodes order root bytes current cap live tag/\ journal_parent_links(memory s)nodes root(bytes*n2w 8)%w live tag/\ Yd07(memory s)nodes order current live tag(bytes*n2w 8)%w.
Theorem Yd0Y {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:let m:=memory s in let p:=Ygl m nodes leaf 0 in let after:=YIP m tab leaf in Yzb s tab nodes order root bytes current cap live tag ->0<w2n current ->live leaf ->tag leaf=(bytes*n2w 8)%w ->leaf<>root ->Yzb(set_memory after s)tab nodes order(Y8 after tab 56)bytes(current-n2w 1)%w cap(YWG live p leaf)tag.
Proof.
intros m p after(T&Links&Entries)Pos L Leaf D;set(bits:=(bytes*n2w 8)%w)in*.
pose proof T as(R&Size&Bytes&Count&Nodes&OrderSlot&Root&Tree&_).
pose proof Tree as(Ord&RootLive&Idx&_).
pose proof(Yd0W s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as Parents.
destruct(Yd0X s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as(Items&Positions).
fold m p after bits in Parents,Items,Positions.
split;[|exact(conj Parents Items)].
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->Yao s tab off v ->Yao(set_memory after s)tab off v).
{ intros off v Small A B C[Dom Old];split;[exact Dom|].
change(YIP(memory s)tab leaf(tab+n2w off)%w=Word v);rewrite(Yd0T s tab nodes order root bytes current cap live tag leaf off T L Leaf Pos Small A B C);exact Old. }
assert(Count':Yao(set_memory after s)tab 24(current-n2w 1)%w).
{ split;[exact(proj1 Count)|];change(after(tab+n2w 24)%w=Word(current-n2w 1)%w).
rewrite(loaded_word after(tab+n2w 24)%w);f_equal;exact(Ycye s tab nodes order root bytes current cap live tag leaf T L Leaf Pos). }
assert(Root':Yao(set_memory after s)tab 56(Y8 after tab 56)).
{ split;[exact(proj1 Root)|exact(loaded_word after(tab+n2w 56)%w)]. }
split;[exact R|split;[pose proof(YcyW current Pos);lia|]].
split;[apply Keep;try discriminate;try lia;exact Bytes|split;[exact Count'|split;[apply Keep;try discriminate;try lia;exact Nodes|split;[apply Keep;try discriminate;try lia;exact OrderSlot|split;[exact Root'|]]]]].
split.
- split;[exact(Yd0R s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)|].
split.
+destruct(Yd0Q s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as(New&_).
fold m after p in New;rewrite New;unfold Yd0L;destruct(bool_decide(root=p))eqn:Same.
*exact(proj1(proj2(proj2(Yd0F s nodes root bits live tag leaf Ord Links L D)))).
*split;[exact RootLive|split;[intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;exact X);congruence|congruence]].
+split;[intros i(V&_);exact(Idx i V)|].
intros i V It;split;[exact(Positions i V It)|].
intro Nonroot;destruct Parents as[NZ Top Back Dist Parent].
destruct(Parent i V Nonroot)as(Q&Internal&Edge).
set(q:=Ygl after nodes i 0)in*.
split;[exact Q|split;[exact Internal|]].
change(w2n(Ygl after nodes q 0)<=cap).
destruct(classical_dec(q=Y8 after tab 56))as[->|Ne];[rewrite Top;apply N.le_0_l|].
exact(Idx _(proj1(proj1(Parent q Q Ne)))).
- intros j J;destruct(Items j J)as(i&Read&V&_);exists i;auto.
Qed.
End Q1y.
Module QaZy.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QN QT QsX Qa6 QaZ Qao Qbb Qgn Qe2 Qab.
Import Parameters.
Import Qmw QQx QaBt QsX QPz QaBx Q1y QaZp QaJo QaZa.
Lemma Yd0Z {F} (s t:state 64 F)tab nodes order root bytes count cap live tag idx value ret:Yzb s tab nodes order root bytes count cap live tag ->live idx ->tag idx=(bytes*n2w 8)%w ->Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->evaluate(YQd,s)=(Some(panSem.Return ret),t) ->Yzb t tab nodes order root bytes count cap live tag.
Proof.
intros(Index&Links&Items)Li Tag T I V Run.
split;[exact(YbbX s t tab nodes order root bytes count cap live tag idx value ret Index Li Tag T I V Run)|].
pose proof Index as((Lo&NR&OR) &Cap&Len&Count&Ns&Ord&Root& (Tree&Top&Bound&_) &_).
pose proof(Ydt _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(YbbO _ _ _ _ _ _ Read I V Run)as(_&Mem).
assert(Field:forall i off,live i ->off<32 ->(off<>8 \/tag i<>(bytes*n2w 8)%w) ->Ygl(memory t)nodes i off=Ygl(memory s)nodes i off).
{ intros i off L Small Diff;unfold Ygl;rewrite Mem;[reflexivity|].
intro Eq;destruct(YbYD nodes order cap i idx off 8 NR(Bound i L) (Bound idx Li)Small eq_refl Eq);intuition congruence. }
assert(Zero:0<>8)by discriminate.
assert(Sixteen:16<>8)by discriminate.
destruct Links as[NZ RP Back Dist Parent];split.
- constructor.
+exact NZ.
+rewrite(Field root 0 Top eq_refl(or_introl Zero));exact RP.
+intros i off L Int Lane;assert(Small:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Small(or_intror Int)).
destruct(Tree i L)as(_&_&Kids);destruct(Kids Int)as(l&h&A&B&LL&HH&_).
assert(Child:live(Ygl(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y4y _ _ _ _ _ A);exact LL|rewrite(Y4y _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl(or_introl Zero));exact(Back i off L Int Lane).
+intros i L Int;rewrite(Field i 8 L eq_refl(or_intror Int)),(Field i 16 L eq_refl(or_intror Int));exact(Dist i L Int).
+intros i L Ne;cbv zeta;rewrite(Field i 0 L eq_refl(or_introl Zero)).
destruct(Parent i L Ne)as(P&Internal&Edge);rewrite(Field _ 8 P eq_refl(or_intror Internal)),(Field _ 16 P eq_refl(or_intror Internal));auto.
- intros j Below;destruct(Items j Below)as(i&Entry&L&It&Pos).
exists i;rewrite(Field i 16 L eq_refl(or_introl Sixteen)).
split;[|auto];rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n)in Eq.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
rewrite(YOL order j cap OR ltac:(lia)),(Ysb nodes idx(n2w 8)cap Fit(Bound idx Li)ltac:(reflexivity))in Eq.
change(w2n order+w2n j*8=w2n nodes+w2n idx*32+8)in Eq;pose proof(Bound idx Li);lia.
Qed.
End QaZy.
Module QaZz.
Import Base Classical.
Import words.
Import panSem.
Import QaZp Qh3 QaZa QaJo QQT Qe2.
Open Scope N_scope.
Theorem Yd0a {F} (s:state 64 F) (m:YEE)nodes moved root bits live tag:journal_parent_links(memory s)nodes root bits live tag ->YqH s nodes bits live tag ->live root -> (forall i off,live i ->off<32 ->m(Yb1 moved i(n2w off))=memory s(Yb1 nodes i(n2w off))) ->journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->off<32 ->Ygl m moved i off=Ygl(memory s)nodes i off).
{ intros i off L Fit;unfold Ygl;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root eq_refl);exact Top.
- intros i off L Int Lane;assert(Fit:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
assert(Child:live(Ygl(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y4y _ _ _ _ _ A);exact LL|rewrite(Y4y _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
Qed.
End QaZz.
Module Qaa0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ QaJo QaP QaZi QaZk QaZp QaZs QQS Q5W.
Theorem Yd0b m after nodes root bits live tag n p ni nl d:journal_parent_links m nodes root bits live tag ->live root ->live n ->Ygl m nodes n 0=p -> ~live ni ->~live nl ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits -> (forall i off,live i ->tag i<>bits ->Yd05 off ->live(Ygl m nodes i off)) -> (forall i,live i ->Ygl after nodes i 0=Yd0M n ni i(Ygl m nodes i 0)) ->Ygl after nodes ni 0=p ->Ygl after nodes nl 0=ni -> (forall i off,live i ->tag i<>bits ->Yd05 off ->Ygl after nodes i off=Yczx n ni(Ygl m nodes i off)) -> ((Ygl after nodes ni 8=n/\Ygl after nodes ni 16=nl) \/ (Ygl after nodes ni 8=nl/\Ygl after nodes ni 16=n)) ->journal_parent_links after nodes(YqN p ni root)bits(YkS live ni nl)(Ymb tag ni nl d bits).
Proof.
intros Old Root N Par FI FL Diff IZ LZ Internal Kids OldP NewP NewL Edge Branch;destruct Old as[NZ RootP Back Children Parent].
set(live':=YkS live ni nl);set(tag':=Ymb tag ni nl d bits).
assert(VI:live' ni)by(unfold live',YkS;auto).
assert(VL:live' nl)by(unfold live',YkS;auto).
assert(V:forall i,live i ->live' i)by(unfold live',YkS;auto).
assert(OT:forall i,live i ->tag' i=tag i)by(intros i L;unfold tag',Ymb;repeat destruct(decide _);subst;intuition).
assert(TI:tag' ni=d)by(unfold tag',Ymb;destruct(decide _);congruence).
assert(TL:tag' nl=bits)by(unfold tag',Ymb;repeat destruct(decide _);congruence).
assert(R0:p=n2w 0<->n=root).
{ split;[intros Z;destruct(classical_dec(n=root))as[Eq|D];[assumption|exfalso;apply(NZ p);[rewrite<-Par;exact(proj1(Parent n N D))|exact Z]]|congruence]. }
assert(Now:Ygl after nodes n 0=ni)by(rewrite(OldP n N);unfold Yd0M;destruct(bool_decide(n=n))eqn:E;[reflexivity|assert(bool_decide(n=n)=true)by(apply bool_decide_spec;reflexivity);congruence]).
assert(Other:forall i,live i ->i<>n ->Ygl after nodes i 0=Ygl m nodes i 0)by(intros i L D;rewrite(OldP i L);unfold Yd0M;destruct(bool_decide(i=n))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
constructor.
- intros i[L|[->| ->]];auto.
- unfold YqN;destruct(decide(p=n2w 0))as[Z|Z];[congruence|rewrite Other;[exact RootP|exact Root|intro Eq;apply Z;apply R0;congruence]].
- intros i off[L|[->| ->]]Int Lane.
+rewrite(OT i L)in Int;rewrite(Edge i off L Int Lane);set(c:=Ygl m nodes i off).
assert(LC:live c)by exact(Kids i off L Int Lane);pose proof(Back i off L Int Lane)as B;fold c in B.
destruct(classical_dec(c=n))as[Eq|D];[rewrite Eq,Yd0N,NewP;congruence|rewrite Yd0O by exact D;rewrite Other by assumption;exact B].
+destruct Branch as[(A&B)|(A&B)];destruct Lane as[->| ->];rewrite ?A,?B;assumption.
+contradiction.
- intros i[L|[->| ->]]Int.
+rewrite(OT i L)in Int;rewrite(Edge i 8 L Int(or_introl eq_refl)),(Edge i 16 L Int(or_intror eq_refl)).
pose proof(Children i L Int);pose proof(Kids i 8 L Int(or_introl eq_refl));pose proof(Kids i 16 L Int(or_intror eq_refl)).
unfold Yczx;destruct(bool_decide(Ygl m nodes i 8=n))eqn:A;destruct(bool_decide(Ygl m nodes i 16=n))eqn:B;try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);intro Eq;try congruence.
+destruct Branch as[(A&B)|(A&B)];congruence.
+contradiction.
- intros i[L|[->| ->]]Nonroot.
+destruct(classical_dec(i=n))as[->|D].
*rewrite Now;split;[exact VI|split;[congruence|destruct Branch as[(A&_)|(_&B)];auto]].
*rewrite Other by assumption.
assert(IR:i<>root)by(intro X;unfold YqN in Nonroot;destruct(decide(p=n2w 0))as[Z|Z];[apply R0 in Z|];congruence).
destruct(Parent i L IR)as(Q&QI&E);set(q:=Ygl m nodes i 0)in*.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge q 8 Q QI(or_introl eq_refl)),(Edge q 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply Yd0O;exact D.
+rewrite NewP;assert(D:p<>n2w 0)by(intro Eq;unfold YqN in Nonroot;destruct(decide(p=n2w 0));congruence).
assert(NR:n<>root)by(intro Eq;apply D;apply R0;exact Eq).
destruct(Parent n N NR)as(Q&QI&E);rewrite Par in Q,QI,E.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge p 8 Q QI(or_introl eq_refl)),(Edge p 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply Yd0N.
+rewrite NewL;split;[exact VI|split;[congruence|destruct Branch as[(_&B)|(A&_)];auto]].
Qed.
End Qaa0.
Module Qaa1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbe QU Qil Qae Qzu Qh3 QaZa QaJo QPz QaBN QaBL QaBH Q7A QaZp QaZk Qaa0 QaZs QaZi QQS Q5W.
Open Scope N_scope.
Lemma Yd0c left right n ni off:left<>right -> (left=n \/right=n) ->Yd05 off -> (if decide(off=Yba0 left n)then ni else if decide(off=8)then left else right) =Yczx n ni(if decide(off=8)then left else right).
Proof.
intros Dist Side[->| ->];unfold Yba0,Yczx;repeat destruct(decide _);repeat destruct(bool_decide _)eqn:H;try reflexivity;repeat match goal with H:bool_decide _=true|- _=>apply bool_decide_spec in H|H:bool_decide ?P=false|- _=>assert(~P)by(intro E;apply(proj2(bool_decide_spec P))in E;congruence);clear H end;intuition congruence.
Qed.
Theorem Yd0d {F}(s t:state 64 F)tab nodes order cap root bits live tag n p ni nl d ret:YmX tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->journal_parent_links(memory s)nodes root bits live tag ->YqH s nodes bits live tag ->live root ->live n ->Ygl(memory s)nodes n 0=p -> (forall i,live i ->w2n i<=cap) -> ~live ni -> ~live nl ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->Ya s(strlit "t")tab ->eval s(Ye3 40)=Some(ValWord nodes) ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yu0,s)=(Some(panSem.Return ret),t) ->journal_parent_links(memory t)nodes(YqN p ni root)bits(YkS live ni nl)(Ymb tag ni nl d bits).
Proof.
intros Range BI BL Links Tree Root N Parent Bound FI FL IL IZ LZ D T Read I L Sub P Run.
pose proof Links as[NZ RootP Back Dist Up].
assert(Pvalid:p=n2w 0 \/live p).
{ destruct(classical_dec(n=root))as[->|Other];[left;congruence|right;rewrite<-Parent;exact(proj1(Up n N Other))]. }
assert(BP:w2n p<=cap)by(destruct Pvalid as[->|V];[apply N.le_0_l|exact(Bound _ V)]).
assert(IP:ni<>p)by(destruct Pvalid;intuition congruence).
assert(BN:=Bound n N).
destruct(YbYE s t tab nodes order cap ni nl n p ret Range BI BL BN BP IL ltac:(congruence)ltac:(congruence)IP T Read I L Sub P Run)as(A&B&C&Branch&_).
assert(Convert:forall i off v,YfQ t nodes i off v ->Ygl(memory t)nodes i off=v)by(intros i off v E;unfold YfQ,Ygl in*;rewrite E;reflexivity).
apply(Yd0b(memory s) (memory t)nodes root bits live tag n p ni nl d);try assumption.
- intros i off V Int[->| ->];destruct(Tree i V)as(_&_&Children);destruct(Children Int)as(l&h&Left&Right&LL&HH&_);first[rewrite(Y4y _ _ _ _ _ Left);exact LL|rewrite(Y4y _ _ _ _ _ Right);exact HH].
- intros i V;unfold Yd0M;destruct(bool_decide(i=n))eqn:Eq.
+apply bool_decide_spec in Eq;subst i;exact(Convert _ _ _ C).
+assert(Ne:i<>n)by(intro E;apply(proj2(bool_decide_spec _))in E;congruence).
unfold Ygl;rewrite(YbZq s t tab nodes order cap ni nl n p ret i Range BI BL BN BP(Bound i V)ltac:(congruence)ltac:(congruence)Ne T Read I L Sub P Run);reflexivity.
- exact(Convert _ _ _ A).
- exact(Convert _ _ _ B).
- intros i off V Int Lane.
destruct(classical_dec(i=p))as[->|Other].
+assert(Nonzero:=NZ p V).
assert(NR:n<>root)by(intro E;subst n;congruence).
destruct(Up n N NR)as(_&_&Edge);rewrite Parent in Edge.
destruct(Tree p V)as(_&_&Kids);destruct(Kids Int)as(l&h&Left&Right&_).
pose proof(Y4y _ _ _ _ _ Left)as Lo;pose proof(Y4y _ _ _ _ _ Right)as Hi.
rewrite Lo,Hi in Edge;pose proof(Dist p V Int)as Ne;rewrite Lo,Hi in Ne.
pose proof(proj2(Yba3 s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(congruence)Nonzero T Read I L Sub P Left Run)off Lane)as Write.
pose proof(Yd0c l h n ni off Ne Edge Lane)as Eq.
assert(At:Ygl(memory s)nodes p off=if decide(off=8)then l else h).
{ destruct Lane as[->| ->];[exact Lo|exact Hi]. }
rewrite At. unfold Ygl at 1;rewrite Write.
destruct(decide(off=Yba0 l n));[exact Eq|rewrite<-At in Eq|-*;exact Eq].
+assert(Small:off<32)by(destruct Lane;subst;lia).
assert(Nonzero:off<>0)by(destruct Lane;subst;lia).
assert(Diff:Ygl(memory s)nodes i off<>n)by(intro E;pose proof(Back i off V Int Lane);rewrite E,Parent in H;congruence).
rewrite Yd0O by exact Diff;unfold Ygl;rewrite(YbZb s t tab nodes order cap ni nl n p ret i off Range BI BL BN BP(Bound i V)Small Nonzero(or_intror(conj(fun E:i=ni=>FI(eq_rect i live V ni E))Other))T Read I L Sub P Run);reflexivity.
- destruct Branch as[(X&Y)|(X&Y)];[right|left];split;apply Convert;assumption.
Qed.
End Qaa1.
Module Qaa2.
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
Import QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QN QT QsX Qa6 Qbe Qao Qbb Qgn Qzu Qe2 QeM QaL Qs2 QdL.
Import Q6M Qlj Qh3 QkS Q7A Q8w Q5W QQS Q4d Q38 Qaa1 Q9l Q1y QaZp QaJo.
Theorem Yd0e {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:let bits:=(n2w size*n2w 8)%w in YzU s tab ni size stride keys nodes order count cap ->Yao s tab 56 root ->YKl s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->Ylz s nodes ni 24 d ->Ylz s nodes nl 24 bits ->w2n(Yk5 s nodes nl 16)<=cap ->memaddrs s(Yb1 nodes ni(n2w 8)) ->memaddrs s(Yb1 nodes ni(n2w 16)) -> (forall j,w2n j<w2n count ->exists i,memory s(YfR order j)=Word i/\((live i/\ tag i=bits) \/i=nl) /\ Ygl(memory s)nodes i 16=j) ->Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yu0,s)=(Some(panSem.Return ret),t) ->Yzb t tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni nl)(Ymb tag ni nl d bits).
Proof.
intros bits Lay Root Tree Links BL IL IZ LZ FI FL N Par Strict TI TL Ord D8 D16 Entries T I L Sub P Run.
pose proof Tree as(Ordered&Top&Bound&_);pose proof Ordered as OrderInfo.
pose proof Lay as(Range&BI&Size&_&_&_&_&_&_&Ns&_).
pose proof(Ydt _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
pose proof Links as[NZ RootP Back Different Parent].
assert(Upper:=proj1(proj2(Ordered n N))).
assert(D:d<>bits)by(intro Eq;rewrite Eq in Strict;lia).
assert(Old:Ygl(memory s)nodes n 0=p).
{ destruct Par as[(-> & ->)|(V&Cut& [Left|Right])];[exact RootP| |].
- assert(B:=Back p 8 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_introl eq_refl)).
unfold Ygl,YfQ in*;rewrite Left in B;exact B.
- assert(B:=Back p 16 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_intror eq_refl)).
unfold Ygl,YfQ in*;rewrite Right in B;exact B. }
split.
- apply(Yba4 s t tab nodes order keys size stride cap root count ni nl n p d live tag ret);try assumption. intros j J;destruct(Entries j J)as(i&Cell&V&Pos);exists i;tauto.
- split.
+exact(Yd0d s t tab nodes order cap root bits live tag n p ni nl d ret Range BI BL Links Ordered Top N Old Bound FI FL IL IZ LZ D T Read I L Sub P Run).
+assert(Cases:p=n2w 0 \/ (live p/\ tag p<>bits)).
{ destruct Par as[(Z&_)|(V&Cut&_)];[auto|right;split;[exact V|intro E;rewrite E in Cut;lia]]. }
assert(BP:w2n p<=cap)by(destruct Cases as[->|(V&_)];[apply N.le_0_l|exact(Bound _ V)]).
intros j J;destruct(Entries j J)as(i&Cell&Kind&Pos).
assert(Live:YkS live ni nl i)by(unfold YkS;tauto).
assert(Tag:Ymb tag ni nl d bits i=bits)by(unfold Ymb;repeat destruct(decide _);intuition congruence).
assert(BoundI:w2n i<=cap)by(destruct Kind as[(V&_)| ->];auto).
assert(Other:i<>ni/\ i<>p).
{ destruct Kind as[(V&It)| ->];[pose proof(NZ i V)|];destruct Cases as[Z|(PV&PT)];split;intuition congruence. }
exists i;rewrite(YbZj s t tab nodes order cap ni nl n p ret j Range BI BL(Bound n N)BP ltac:(lia)T Read I L Sub P Run).
split;[exact Cell|split;[exact Live|split;[exact Tag|]]].
unfold Ygl in*;rewrite(YbZb s t tab nodes order cap ni nl n p ret i 16 Range BI BL(Bound n N)BP BoundI eq_refl ltac:(discriminate) (or_intror Other)T Read I L Sub P Run);exact Pos.
Qed.
End Qaa2.
Module Qaa3.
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
Import QT QU QN Qax Qil QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qa1 QN QT QsX Qa6 Qbe Qao Qbb Qgn Qe2 QaL QSW QaAU Qh3 QaCD QT7 Q8x.
Theorem Yd0f {F} (s t:state 64 F)tab nodes next successor bit ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Yao s tab 72 next ->next<>n2w 0 ->Ylz s nodes next 0 successor ->Yao s tab 40 nodes ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\(forall k,List.In k[0;8;16;24] ->memaddrs s(Yb1 nodes next(n2w k))) /\forall a,memory t a=initialized_word YbWU nodes next bit a(if decide(a=(tab+n2w 72)%w)then Word successor else memory s a).
Proof.
intros C T Bit[D H]NZ Link Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5R,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbz entry z tab nodes next successor id C Ns Link eq_refl D H NZ Call)as(_&Count).
destruct(YbWT entry z tab next id eq_refl D H NZ Call)as(-> &Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye3 40)=Some(ValWord nodes)).
{ apply(Ydt _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 72)%w)by(intro Eq;pose proof(proj1(YdC tab 40 72 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&Get&Init& ->);change(eval pre(Ye3 40)=Some v)in Get;rewrite Read in Get;injection Get as<-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaT.
assert(Dom:forall k,List.In k[0;8;16;24] ->memaddrs s(Yb1 nodes next(n2w k))).
{ intros k In;change(memaddrs entry(Yb1 nodes next(n2w k)));rewrite<-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(Yb1 nodes next(n2w k))).
apply(YbZk YbWU stores last nodes next bit ret ltac:(apply YaT)ltac:(apply Yat;[discriminate|exact Np])ltac:(apply Yat;[discriminate|exact Bp])Init k In). }
destruct(YbWc YbWU stores last nodes next bit ret ltac:(apply YaT)ltac:(apply Yat;[discriminate|exact Np])ltac:(apply Yat;[discriminate|exact Bp])Init)as(-> &Mem).
split;[reflexivity|split;[exact Dom|intros a]];change(memory(last)a=initialized_word YbWU nodes next bit a(if decide(a=(tab+n2w 72)%w)then Word successor else memory s a));rewrite Mem;change(memory stores a)with(memory z a).
destruct(decide(a=(tab+n2w 72)%w))as[->|Ne];[unfold Yl in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End Qaa3.
Module Qaa4.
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
Import QT QU QN QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 QN QT Qa6 Qbe QaZ Qao Qbb Qgn Qe2 QeM QaL QaAU QPz Qmw QCu Qh3 QDv Qaa3.
Theorem Yd0g {F} (s t:state 64 F)tab nodes order next successor cap bit ret:YmX tab nodes order cap ->w2n next<=cap ->code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Yao s tab 72 next ->next<>n2w 0 ->Ylz s nodes next 0 successor ->Yao s tab 40 nodes ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord next/\YfQ t nodes next 24 bit/\ (forall off,off<64 ->Yl t tab off=Yl s tab off) /\ (forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))) /\ (forall j,w2n j<=cap ->memory t(YfR order j)=memory s(YfR order j)).
Proof.
intros Layout Next Code T Bit Head NZ Link Ns Run;pose proof Layout as(Lo&NR&OR).
destruct(Yd0f s t tab nodes next successor bit ret Code T Bit Head NZ Link Ns Run)as(Id&Dom&Mem).
assert(Sep:Ywe tab nodes cap)by(unfold Ywe;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 72)%w ->~YW8 nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,YVD by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold YfQ;rewrite Mem,YbWe by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+intro Eq;apply(proj1(YdC tab off 72 ltac:(change(off<18446744073709551616);lia)ltac:(reflexivity)))in Eq;lia.
+intros(k&In&Eq);assert(K:k<32)by(cbn[List.In]in In;lia).
exact(YAi tab nodes cap next(n2w k)off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia])ltac:(lia)Eq).
- split.
+intros i off I Diff O;apply Keep.
*intro Eq;apply(YAi tab nodes cap i(n2w off)72 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia])ltac:(reflexivity));symmetry;exact Eq.
*intros(k&In&Eq);apply Diff;apply(proj1(YbYD nodes order cap i next off k NR I Next O ltac:(cbn[List.In]in In;lia)Eq)).
+intros j J;apply Keep.
*intro Eq;apply(f_equal w2n)in Eq;rewrite(YOL _ _ _ OR J)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 72:word 64))with 72 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
*intros(k&In&Eq);apply(proj1(YbXk tab nodes order cap next next j k Layout Next Next J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
Qed.
End Qaa4.
Module Qaa5.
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
Import QT QU QN Qax QAZ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qad QN QT Qa6 Qbe QaZ Qao Qbb Qgn Qzu Qe2 QeM QaL Qs2 QdL.
Import Q6M Qlj Qh3 QkS QDv Q8x QQS Q5W QnP Q4d Q38 QaZz Qaa2 Q1y QaJo QaZp Qaa3 Qaa4.
Theorem Yd0h {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:let bits:=(n2w size*n2w 8)%w in YzU s tab ni size stride keys nodes order count cap ->Yao s tab 56 root ->YKl s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) -> (YDM s tab ni(n2w cap) \/ (Yao s tab 72 ni/\ exists successor,Ylz s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->Ylz s nodes nl 24 bits ->w2n(Yk5 s nodes nl 16)<=cap -> (forall j,w2n j<w2n count ->exists i,memory s(YfR order j)=Word i/\((live i/\ tag i=bits) \/i=nl) /\ Ygl(memory s)nodes i 16=j) ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->Yzb t tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni nl)(Ymb tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yu0)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&_&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yy)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(Yb1 nodes ni(n2w off))).
{ intros off Test;destruct Head as[H|(H&successor&Link)].
- apply(YbZl entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl H Ix Ns Call);cbn[List.In];intuition congruence.
- destruct(Yd0f entry z tab nodes ni successor d id Code eq_refl eq_refl H IZ Link Ns Call)as(_&D&_);apply D;cbn[List.In];intuition congruence. }
assert(Effects:id=ValWord ni/\ YfQ z nodes ni 24 d/\ (forall off,off<64 ->Yl z tab off=Yl s tab off) /\ (forall i off,w2n i<=cap ->i<>ni ->off<32 ->memory z(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))) /\ (forall j,w2n j<=cap ->memory z(YfR order j)=memory s(YfR order j))).
{ destruct Head as[H|(H&successor&Link)].
- exact(YbYF entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl H Ns Call).
- exact(Yd0g entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl H IZ Link Ns Call). }
destruct Effects as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:YzU pre tab ni size stride keys nodes order count cap)by exact(YacZ s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YKl pre nodes root bits cap live tag).
{ apply(Y2A s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yl2 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yl2,YfQ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(Yzb fin tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni nl)(Ymb tag ni nl d bits)).
apply(Yd0e pre fin tab nodes order keys size stride cap root count ni nl n p d live tag ret Lay).
- destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yl z tab 56=Word root);rewrite Header by lia;exact Cell].
- exact Tr.
- exact(Yd0a s(memory pre)nodes nodes root bits live tag Links(proj1 Tree)Top Field).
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
- destruct TL as(Val&M);split;[unfold YfQ;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact M].
- unfold Yk5;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Ord.
- rewrite Dom;apply Domain;auto.
- rewrite Dom;apply Domain;auto.
- intros j J;destruct(Entries j J)as(i&E&Kind&Pos);exists i;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|].
split;[exact Kind|]. unfold Ygl;destruct Kind as[(V&_)| ->].
+rewrite(Field i 16 V eq_refl);exact Pos.
+change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Pos.
- apply Yat;[discriminate|exact T].
- apply YaT.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
Theorem Yd0i {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:let bits:=(n2w size*n2w 8)%w in YzU s tab ni size stride keys nodes order count cap ->Yao s tab 56 root ->YKl s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YDM s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->Ylz s nodes nl 24 bits ->w2n(Yk5 s nodes nl 16)<=cap -> (forall j,w2n j<w2n count ->exists i,memory s(YfR order j)=Word i/\((live i/\ tag i=bits) \/i=nl) /\ Ygl(memory s)nodes i 16=j) ->Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->Yzb t tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni nl)(Ymb tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
exact(Yd0h s t tab nodes order keys size stride cap root count ni nl n p d live tag ret Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict(or_introl Head)Code Bit TL Ord Entries T L N P Run).
Qed.
End Qaa5.
Module Qaa6.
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
Import QT QU QN Qax QAZ QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qaa Qad QN QT Qa6 Qbe QaZ Qao Qbb Qgn Qes Qzu Qe2 QdL.
Import Q6M Qlj QkS QQe QaBE Q6S QaAb QBN QdN QaBF QQS Q5W QnP Q4d Q38 Qaa5 Q1y QaZz QaZp QaJo.
Theorem Yd0j {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 -> ~live ni ->~live next ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->Yzb t tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni next)(Ymb tag ni next d bits).
Proof.
intros ni count bits Lay((Ranges&_&_&_&_&_&Root&Tree&Index) &Links&Items)Head Room Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links)as NZ.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yo;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yo;lia).
destruct(Y73 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbX9 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZm entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDM pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YKl pre nodes root bits cap live tag).
{ apply(Y2A s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yl2 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yl2,YfQ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(Yzb fin tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni next)(Ymb tag ni next d bits)).
apply(Yd0i pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret(YZ8 pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(YbZn entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root).
- exact Tr.
- exact(Yd0a s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field).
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
- apply Yat;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(Yk5 z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+destruct(Items j Prior)as(i&E&Valid&Tag' &Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold Ygl;rewrite(Field i 16 Valid eq_refl);exact Position].
+assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold Ygl,YfQ in*;change(memory pre)with(memory z);rewrite Back;reflexivity.
- apply Yat;[discriminate|exact T].
- apply YaT.
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End Qaa6.
Module Qaa7.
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
Import Qh5 Qaa Qad QN QT QsX Qa6 Qao Qbb Qgn Qes Qzu QdL.
Import Q6M QdN QQS Q5W Q4d Q38.
Import alignment.
Import Parameters.
Import QaBe Q8y Qna QaBb QAh Qab Q1y Qaa6.
Theorem Yd0k {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key stored leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLZ s nodes live tag stored bits ->Yc6 s key d<>Yc6 s(stored leaf)d ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE2 YjI,s)=(Some(panSem.Return ret),t) ->exists p,Yzb t tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni next)(Ymb tag ni next d bits).
Proof.
intros ni count bits Lay Index Head Positive Room Pos Before M T D V Key Cut Leaf Parts Diff Path Run.
pose proof(proj1 Index)as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(NextNZ:next<>n2w 0)by(intro E;rewrite E in Positive;contradiction(N.lt_irrefl 0 Positive)).
assert(Fresh:~live ni)by(intro H;specialize(Before _ H);lia).
assert(Free:~live next)by(intro H;specialize(Before _ H);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Ybat s t YjI nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts Diff Path(Ydt s tab 40 nodes T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&_) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Post:Yzb fin tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni next)(Ymb tag ni next d bits)).
{ apply(Yd0j u fin tab keys nodes order pos size stride cap root next i p d live tag value ret);try assumption.
all:first[change(YdQ(Yj u)tab keys nodes order pos size stride cap)|change(Yzb(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yl2(Yj u)nodes)root d p i)|change(mapped(Yj u))];rewrite Fr;assumption. }
exists p.
change(Yzb(Yj t)tab nodes order(YqN p ni root)(n2w size)count cap(YkS live ni next)(Ymb tag ni next d bits));rewrite<-Final;exact Post.
Qed.
End Qaa7.
Module Qaa8.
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
Import QT QU QN Qax QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qa1 QN QT QsX Qa6 Qbe Qao Qbb Qgn Qes QeM QaL QdL.
Import Q6M QdN QQS Q5W.
Import alignment.
Import Parameters.
Import Q8y Qna QaBb QPQ Qm0 QaC5 QOe QQx Qab QaCA QaCB QU9 Qsz QxY QeM Q7U Q1y QaZy Qaa7.
Definition Yd0l {F} (s:state 64 F)tab nodes order root size pos next cap live tag:=Yzb s tab nodes order root(n2w size)pos cap live tag \/exists p d,Yzb s tab nodes order(YqN p(next+n2w 1)%w root)(n2w size)(pos+n2w 1)%w cap(YkS live(next+n2w 1)%w next)(Ymb tag(next+n2w 1)%w next d(n2w size*n2w 8)%w).
Theorem Yd0m {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YvE s tab nodes order root size pos cap live tag stored ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->size=20 \/size=52 ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->Yd0l t tab nodes order root size pos next cap live tag.
Proof.
intros stored bits Lay Routed Linked Head Positive Room Pos Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(Ybbp s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
change(Yzb(Yj t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
apply(Yd0Z pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Linked Live Tag).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&_).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[->| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
destruct(Yd0k pre fin tab keys nodes order pos size stride cap root next d live tag value key stored leaf ret Lay Linked Head Positive Room Pos Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(change(Yc6 s key d<>Yc6 s(stored leaf)d);rewrite Side,Opp;destruct side;discriminate)Path New)as(p&Post).
exists p,d;change(Yzb(Yj t)tab nodes order(YqN p(next+n2w 1)%w root)(n2w size)(pos+n2w 1)%w cap(YkS live(next+n2w 1)%w next)(Ymb tag(next+n2w 1)%w next d bits));rewrite Frame;exact Post.
Qed.
Theorem Yd0n {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key ret:let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YvE s tab nodes order root size pos cap live tag stored ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd0l t tab nodes order root size pos next cap live tag.
Proof.
intros stored Lay Routed Linked Head Positive Room Pos Before M T V K Width Run.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqE panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yd0l last tab nodes order root size pos next cap live tag).
apply(Yd0m st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Yzb(Yj st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Linked.
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Positive.
- exact Room.
- exact Pos.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qaa8.
Module Qaa9.
Import Base Classical.
Import words.
Import panSem.
Import Q1y Qlj QaZa QPQ QaCV Qaa8 QQS Q5W Qm0.
Open Scope N_scope.
Lemma Yd0o {F} (s:state 64 F)tab nodes order root1 root2 bytes a b cap l1 l2 t1 t2:YDZ s tab nodes order root1 bytes a cap l1 t1 ->YDZ s tab nodes order root2 bytes b cap l2 t2 ->a=b/\root1=root2/\forall i,l1 i ->l2 i ->t1 i=t2 i.
Proof.
intros(_&_&_& [_ A] &_&_& [_ R] & (Tree&_) &_) (_&_&_& [_ B] &_&_& [_ S] & (Other&_) &_).
split;[congruence|split;[congruence|]].
intros i L V;destruct(Tree i L)as[X _];destruct(Other i V)as[Y _].
pose proof(Y4y _ _ _ _ _ X);pose proof(Y4y _ _ _ _ _ Y);congruence.
Qed.
Definition Yd0p {F} (s:state 64 F)tab keys nodes order root size stride pos cap live tag:=YvE s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\ Yzb s tab nodes order root(n2w size)pos cap live tag.
Theorem Yd0q {F} (s:state 64 F)tab keys nodes order root size stride pos next cap live tag:pos<>(pos+n2w 1)%w ->Ybcb s tab keys nodes order root size stride pos next cap live tag ->Yd0l s tab nodes order root size pos next cap live tag ->Yd0p s tab keys nodes order root size stride pos cap live tag \/exists p d,Yd0p s tab keys nodes order(YqN p(next+n2w 1)%w root)size stride(pos+n2w 1)%w cap(YkS live(next+n2w 1)%w next)(Ymb tag(next+n2w 1)%w next d(n2w size*n2w 8)%w).
Proof.
intros Room[R|(p&d&R)] [L|(q&e&L)];try solve[left;split;assumption].
all:destruct(Yd0o s tab nodes order _ _ _ _ _ cap _ _ _ _(proj1 R)(proj1 L))as(Count&Root&Tags);try congruence.
set(ni:=(next+n2w 1)%w)in*.
assert(New:YkS live ni next ni)by(unfold YkS;auto).
specialize(Tags ni New New);unfold Ymb in Tags;destruct(decide(ni=ni))in Tags;[|contradiction];subst e.
right;exists p,d;split;[exact R|rewrite Root;exact L].
Qed.
End Qaa9.
Module QaaA.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panProps.
Import Ast.
Import QT QU QN Qax QAZ QQ Qil QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad QaI Qa1 QaA Qh4 QsX Qa6 Qbe QaZ Qao Qbb QpB Qgn Qes Qe2 QeM QaL Qs2 QdN QdL QaAV QaAU QuS.
Lemma Yd0r {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret value:YmX tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yao s tab 48 order ->memory s(Yb1 nodes idx(n2w 0))=value ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes idx(n2w 0))=value.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YaZT _ _ _ _ _ _ R Ix P)as(A&B' &C&E&_).
pose proof(YbWp s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
rewrite Mem;[exact Pos|apply YbWd;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low&NR&OR);change(w2n Yy)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(Ysb nodes idx(n2w 0)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold YfR,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YaYA tab nodes cap idx(n2w 0));[destruct R as(Lo&NR&OR);unfold Ywe;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
Theorem Yd0s {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:YmX tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->Yao s tab 40 nodes ->Yao s tab 24 pos ->Yao s tab 48 order ->evaluate(YaZD,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Ye3 40)=Some v)in Read;rewrite(Ydt _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaT.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcV _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(YacS one u tab nodes order idx cap(n2w 0) (panLang.Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcV _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(YacS u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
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
destruct(YacS pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yao endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yl z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(Yb1 nodes idx(n2w 0))=Word(n2w 0)).
{ destruct(YbmL u z _ _ _ _(YDC u _ _ _(n2w 8)Bu Iu)Vu S8)as(_&_&Keep).
rewrite Keep by(apply YbWd;[reflexivity|reflexivity|discriminate]).
exact(proj1(proj2(YbQ one u _(panLang.Const(n2w 0))_ _(YDC one _ _ _(n2w 0)B I1)eq_refl S0))). }
destruct(YbQ pre endst _(Var Local(strlit "pos"))_ _(YDC pre _ _ _(n2w 16)Bp Ip)P S16)as(_&_&Other).
change(memory fin(Yb1 nodes idx(n2w 0))=Word(n2w 0)).
eapply(Yd0r endst fin tab nodes idx bytes pos order cap ret(Word(n2w 0))Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply YbWd;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem Yd0t {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->FLOOKUP(locals s) (strlit "value")=Some(Val value) ->YzU s tab idx size stride keys nodes order pos cap ->evaluate(Y1Q,s)=(Some(panSem.Return ret),t) ->memory t(Yb1 nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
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
destruct(YaZC two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaT _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yao s tab f x ->Yao u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(Yd0s u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.
Import QBN.
Theorem Yd0u {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->YfQ t nodes next 0(n2w 0).
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1R in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(H:YDM entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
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
assert(LayoutP:YdQ pre tab keys nodes order pos size stride cap).
{ unfold YdQ;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:YzU pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R&KL&KR&W&S&L&StrideSlot&KeySlot&NodeSlot&LengthSlot&OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold YzU;repeat first[assumption|split|lia]. }
pose proof(Yd0t pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaT _ _ _)Vp Ready Tail)as Result.
exact Result.
Qed.
End QaaA.
Module QaaB.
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
Import QT QU QN Qax QQ QZ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 QaI Qa1 Qam QN QT Qa6 Qbe QaZ Qao Qbb Qgn Qes Qe2 QeM QaL QdN QxY Qdj Qsz Qab.
Import QCu QBN Qw0 QaaA QaC7 Q1y QaJo QaZp.
Lemma Yd0v {F} (s t:state 64 F)tab nodes order cap idx ret:YmX tab nodes order cap ->w2n idx<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->YfQ s nodes idx 0(n2w 0) ->evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->YfQ t nodes idx 0(n2w 0).
Proof.
intros(Lo&NR&OR)Ix T I Parent Run.
destruct(YcV _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbQ _ _ _(Var Local(strlit "nl"))_ _(Ybg _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate].
change(YfQ u nodes idx 0(n2w 0));unfold YfQ;rewrite Other;[exact Parent|].
intro Eq;apply(YAi tab nodes cap idx(n2w 0)56);[unfold Ywe;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity|symmetry;exact Eq].
Qed.
Lemma Yd0w {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydj s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(YqE,s)=(Some(panSem.Return ret),t) ->YfQ t nodes idx 0(n2w 0).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y73 entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
pose proof(Yd0u entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as Parent.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
exact(Yd0v pre u tab nodes order cap idx ret(proj1 Layout)Ix(Yat s(strlit "nl") (ValWord idx) (strlit "t")tab ltac:(discriminate)T) (YaT _ _ _)Parent Tail).
Qed.
Theorem Yd0x {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yep s tab ->Ydj s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->YdQ s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfQ t nodes idx 0(n2w 0).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZJ entry z tab val eq_refl Empty Call)as ->.
pose proof(YzD entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 YmV=Some(ValWord(n2w 1)))by(cbn[YmV eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If YmV YqE panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YqE,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaO st0 finish R))].
assert(Head0:Ydj st0 tab(n2w 0)idx cap stride)by(unfold Ydj,Yl;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdQ st0 tab keys nodes order pos size stride cap)by(change(YdQ z tab keys nodes order pos size stride cap);unfold YdQ,Yao,Yl;rewrite Dom,Mem;exact Layout).
exact(Yd0w st0 fin tab idx size stride keys nodes order pos cap value ret(YI _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.
Theorem Yd0y {F} (s:state 64 F)tab keys nodes order size stride cap:1<=cap ->YbXA s tab keys nodes order(n2w 0) (n2w 1)size stride cap ->YfQ s nodes(n2w 1)0(n2w 0) ->Yzb s tab nodes order(n2w 1) (n2w size) (n2w 1)cap(fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Cap Ready Parent;split;[exact(Ybbr s tab keys nodes order size stride cap Cap Ready)|].
rewrite word_mul_n2w;split.
- constructor.
+intros i ->;discriminate.
+unfold Ygl,YfQ in*;rewrite Parent;reflexivity.
+intros i off L D;contradiction.
+intros i L D;contradiction.
+intros i L D;contradiction.
- destruct Ready as(_&_&_&_&Entry&Back).
intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia.
rewrite<-(n2w_w2n j),E;exists(n2w 1);split;[exact Entry|].
split;[reflexivity|split;[reflexivity|unfold Ygl,YfQ in*;rewrite Back;reflexivity]].
Qed.
End QaaB.
Module QaaC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS Qdc QaM QaX Qa3 Qa6 Qad Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ QbH Qoa Qbe QaA Qdj Qhu QFb Qfu Qh7 Qae.
Import alignment.
Import QwS Q1y QaaB.
Lemma Yd0z {F}(s t:state 64 F)tab keys nodes order:mapped s ->Ya s(strlit "aa")tab ->fresh_layout s tab keys nodes order(n2w 0)20 24 64(n2w 1) ->Yep s tab ->evaluate(warm_sender,s)=(None,t) ->Yzb t tab nodes order(n2w 1) (n2w 20) (n2w 1)64(fun i=>i=n2w 1) (fun _=>n2w 160).
Proof.
intros M Aa(Lay&H)Empty Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa in Args;destruct(FLOOKUP(locals s)(strlit "sender"));[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite(proj1 M)in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT.
subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YbXD en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body)as(_&Ready).
pose proof(Yd0x en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body)as Parent.
exact(Yd0y mid tab keys nodes order 20 24 64 ltac:(lia)Ready Parent).
Qed.
Import QaY Q8Z Qac.
Lemma Yd10 {F}(s last:state 64 F)tab:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->follows_route[binding_tail;seq_second;seq_second]YbdD s Y6P last ->exists nodes order,Ya last(strlit "aa")tab/\ Yzb last tab nodes order(n2w 1) (n2w 20) (n2w 1)64(fun i=>i=n2w 1) (fun _=>n2w 160).
Proof.
intros M Hp Base Lim Al Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(Yl0 _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YbX1 entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>exists nodes,order;split;[unfold Ya;rewrite(Yig _ _ _ _ E);apply YaT|exact(Yd0z st t tab keys nodes order(YI _ _ _ _ Body M) (YaT _ _ _) (conj Lay H)Empty E)]end.
Qed.
Theorem Yd11 {F}(start last:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y6P last ->exists tab nodes order,Ya last(strlit "aa")tab/\ Yzb last tab nodes order(n2w 1) (n2w 20) (n2w 1)64(fun i=>i=n2w 1) (fun _=>n2w 160).
Proof.
intros M Base At.
destruct(YeW _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite(proj1 address_constructor_syntax)in Path,Site;destruct Path as(q&v& [= <-] &Edge&Tail).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Bind.
destruct(Ybw2 start v YbdD M Base eq_refl Bind)as(hp&Hp&L&H&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(YbdE,u)=(None,v) |- _=>exists hp;exact(Yd10 v last hp(YI _ _ _ _ E Mu)Hp L H Al Tail)end.
Qed.
End QaaC.
Module QaaD.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QFb Qh7.
Import alignment.
Import QwS.
Local Opaque Yi guestAst evaluate.
Import QnT Qaa9 QaaC QaC8 QaC9.
Definition Yd12 {F}(s:state 64 F)tab keys nodes order j:=exists pos next root live tag,YbdA s keys nodes order 64/\fresh_layout s tab keys nodes order pos 20 24 64 next/\ Yd0p s tab keys nodes order root 20 24 pos 64 live tag/\ (forall i,live i ->0<w2n i<w2n next) /\0<w2n next<=2+2*j/\w2n pos<=1+j/\w2n next=2*w2n pos.
Theorem Yd13 {F}(start s:state 64 F)m:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y6P s ->YbdH s m ->exists tab keys nodes order,Ya s(strlit "aa")tab/\w2n m+176<=w2n tab/\Yd12 s tab keys nodes order 0.
Proof.
intros M Base At(tab&keys&nodes&order&Aa&Low& (Fresh&oldroot&oldlive&oldtag&R&Range) &Back).
destruct(Yd11 start s M Base At)as(a&ns&ord&A&L).
unfold Ya in Aa,A;rewrite Aa in A;injection A as<-.
pose proof(proj1 R)as(_&_&_&_& [_ N] & [_ O] &_).
pose proof(proj1 L)as(_&_&_&_& [_ N'] & [_ O'] &_).
assert(ns=nodes)by congruence;subst ns.
assert(ord=order)by congruence;subst ord.
exists tab,keys,nodes,order;split;[exact Aa|split;[exact Low|]].
exists(n2w 1),(n2w 2),(n2w 1),(fun i=>i=n2w 1),(fun _:word 64=>n2w 160).
split;[exact Back|split;[exact Fresh|split]].
- split;[split;[exact(proj1 L)|split;[apply Ybbt|apply Ybbu]]|exact L].
- split;[intros i ->;change(0<1<2);lia|change(0<2<=2/\1<=1/\2=2*1);lia].
Qed.
End QaaD.
Module QaaE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab QdL.
Import asm.
Import Qmk QaR QfR Qqm QJ.
Import alignment.
Import Qh5 QN QT Qa6 Qao Qbb Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import QeM Q8C QaZp QaJo.
Definition Yd14 {F} (s:state 64 F)tab nodes order root bytes pos nl cap live tag:=YKq s tab nodes order root bytes pos nl cap live tag/\ journal_parent_links(memory s)nodes root(bytes*n2w 8)%w live tag/\ forall j,w2n j<w2n(pos+n2w 1)%w ->exists i,memory s(YfR order j)=Word i/\ ((live i/\ tag i=(bytes*n2w 8)%w) \/i=nl) /\ Ygl(memory s)nodes i 16=j.
End QaaE.
Module QaaF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdL.
Import asm.
Import Qmk Qe2 QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qek QQ Qae Qh5 Qad QN QT Qa6 QaZ Qao Qbb QoE Qe2 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QoE QeM Qes QaB4 QqH QdN QaDy QaDz Q8C Q4d Q38.
Import Base Classical.
Import words.
Import panSem.
Import QaZp Qh3 QaZa QaJo QQT Qe2.
Open Scope N_scope.
Theorem copied_journal_parents {F} (s:state 64 F) (m:YEE)nodes moved root bits live tag:journal_parent_links(memory s)nodes root bits live tag ->YqH s nodes bits live tag ->live root -> (forall i off,live i ->(off=0 \/off=8 \/off=16) ->m(Yb1 moved i(n2w off))=memory s(Yb1 nodes i(n2w off))) ->journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->(off=0 \/off=8 \/off=16) ->Ygl m moved i off=Ygl(memory s)nodes i off).
{ intros i off L Fit;unfold Ygl;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(auto));exact Top.
- intros i off L Int Lane;assert(Fit:off=0 \/off=8 \/off=16)by tauto.
rewrite(Field i off L Fit).
destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
assert(Child:live(Ygl(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y4y _ _ _ _ _ A);exact LL|rewrite(Y4y _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(auto)),(Field i 16 L ltac:(auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(auto)).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P ltac:(auto)),(Field _ 16 P ltac:(auto));auto.
Qed.
Theorem Yd15 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->YKq s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride -> (journal_parent_links(memory s)old root(n2w size*n2w 8)%w live tag/\ (forall j,w2n j<w2n count ->exists i,memory s(YfR order j)=Word i/\((live i/\ tag i=(n2w size*n2w 8)%w) \/i=nl) /\ Ygl(memory s)old i 16=j)) ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,YdQ t tab heap nodes ord count size stride(2*cap) /\ YKq t tab nodes ord root(n2w size)pos nl(2*cap)live tag/\insertion_parent live tag(Yl2 t nodes)root d p n/\ journal_parent_links(memory t)nodes root(n2w size*n2w 8)%w live tag/\ (forall j,w2n j<w2n count ->exists i,memory t(YfR ord j)=Word i/\((live i/\ tag i=(n2w size*n2w 8)%w) \/i=nl) /\ Ygl(memory t)nodes i 16=j).
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End[Greater Bound]BL Fit Large(Links&Inverse)Run.
destruct Lay as(R&KLo&KEnd&P&Width&Len&Str&K&N&Count&O).
pose proof R as(Lo&NR&OR).
destruct(YblM s t tab heap old order idx cap stride ret(proj1 M)R(proj2 N) (proj2 O)T Head Hp Lim Al AO End Greater Fit Large Run)as(nn&oo&PN&PO&AN&_&Above&R2&Root&Copy&OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(YblN s t tab old order nn oo root(n2w size)pos nl cap live tag p n d(YI _ _ _ _ Run M)ltac:(lia)AN R2 Dom Root Copy OC BL P Stage Par)as(Stage2&Par2).
assert(Slots:Yacf s tab size count).
{ split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n Yy)with 2952790016 in Lim.
destruct(YbZ0 s t tab heap idx size stride count cap ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Slots(conj Greater Bound)ltac:(lia)Width ltac:(change(dimword 64)with 18446744073709551616;nia)Run)as(nodes&ord&stop&Layout&_).
pose proof Layout as(_&_&_&_&_&_&_&_& [_ Node] &_& [_ Order]).
rewrite Node in PN;injection PN as<-;rewrite Order in PO;injection PO as<-.
split;[exact(proj1(YacJ s t tab heap idx cap stride ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run))|exists nodes,ord;split;[exact Layout|split;[exact Stage2|split;[exact Par2|split]]]].
- destruct Stage as(_&Tree&_);destruct Tree as(Ordered&Top&Bounds&_).
apply(copied_journal_parents s(memory t)old nodes root(n2w size*n2w 8)%w live tag Links Ordered Top).
intros i off V[->|[->| ->]];first[exact(Copy i 0(Bounds i V)eq_refl)|exact(Copy i 1(Bounds i V)eq_refl)|exact(Copy i 2(Bounds i V)eq_refl)].
- intros j J;destruct(Inverse j J)as(i&Entry&Leaf&Ordinal).
exists i;split;[rewrite(OC j ltac:(lia));exact Entry|split;[exact Leaf|]].
assert(Ix:w2n i<=cap)by(destruct Leaf as[(V&_)| ->];[destruct Stage as(_& (_&_&B&_) &_);exact(B i V)|exact BL]).
pose proof(Copy i 2 Ix eq_refl)as Lane;change(memory t(Yb1 nodes i(n2w 16))=memory s(Yb1 old i(n2w 16)))in Lane;unfold Ygl;rewrite Lane;exact Ordinal.
Qed.
End QaaF.
Module QaaG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qax QdL.
Import asm.
Import Qmk Qe2 Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qax Qek QQ Qae Qh5 Qad QN QT Qa6 Qbe QaZ Qao Qbb QoE Qe2 Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QoE Qes QdN Q4d Q38 QSW QaCG Q6S QaJo QaCF QaaE QaaF QaZz.
Theorem Yd16 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->Yd14 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->Yi9 cap stride ->YjM cap stride ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\exists nodes ord,Ybc2 t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\ Yd14 t tab nodes ord root(n2w size)pos nl(2*cap)live tag.
Proof.
intros count M Base Layout(Stage&Links&Inverse)Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5R,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd15 entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large(conj Links Inverse)Call)as(-> &nodes&ord&Layout2&Stage2&Parent&Links2&Inv2).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YZ8 pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
destruct(Ybc3 pre fin tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done).
split;[exact Ret|exists nodes,ord;split;[exact Done|]].
change(Yd14 fin tab nodes ord root(n2w size)pos nl(2*cap)live tag).
split;[exact(proj1(proj2 Done))|].
pose proof Ready as(Ranges&BI&Count&_&_&_&_&_&_&Ns&_).
destruct(Ybc1 pre fin tab nodes ord idx(2*cap)d ret Ranges BI(YaT _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Ns Tail)as(_&_&Header&Other&Order).
pose proof Stage2 as(_& (Ordered&Top&B&_) &_).
assert(Field:forall i off,live i ->off<32 ->memory fin(Yb1 nodes i(n2w off))=memory pre(Yb1 nodes i(n2w off))).
{ intros i off V Small;apply Other;[exact(B i V)|congruence|exact Small]. }
split;[exact(Yd0a pre(memory fin)nodes nodes root(n2w size*n2w 8)%w live tag Links2 Ordered Top Field)|].
intros j J;change(w2n j<w2n count)in J;destruct(Inv2 j J)as(i&E&Leaf&Slot);exists i;split;[rewrite(Order j ltac:(lia));exact E|split;[exact Leaf|]].
unfold Ygl;destruct Leaf as[(V&_)| ->].
- rewrite(Field i 16 V eq_refl);exact Slot.
- rewrite(Other nl 16 ltac:(lia)ltac:(congruence)ltac:(lia));exact Slot.
Qed.
End QaaG.
Module QaaH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qax QdL.
Import asm.
Import Qmk Qbe QQ QaR QfR Qqm QJ.
Import alignment.
Import QU Qax Qek QQ Qae Qh5 Qad QN QT Qa6 Qbe Qao Qbb QoE QkS Qmk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Parameters SourceSemantics.
Import Qae QQ QoE Qes QdN Q4d Q38 Qzu QQe QQS Q5W QaaE QaaG Qaa2 Q1y.
Theorem Yd17 {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:let count:=(pos+n2w 1)%w in mapped s ->sourceBase<=w2n heap ->YdQ s tab keys old order count size stride cap ->Yd14 s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yl2 s old)root d p n ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydj s tab(n2w 0)idx cap stride ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->Yi9 cap stride ->YjM cap stride ->evaluate(YoZ,s)=(Some(panSem.Return ret),t) ->exists nodes ord,Yzb t tab nodes ord(YqN p idx root)(n2w size)count(2*cap)(YkS live idx nl)(Ymb tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Run.
pose proof(proj1 Stage)as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change YoZ with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yu0)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd16 entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &moved&ord& (Layout& (Root&Tree&Leaf&Back&Entries) &Parent&Internal&D8&D16) & (_&Links&Inverse)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
exists moved,ord;change(Yzb fin tab moved ord(YqN p idx root)(n2w size)count(2*cap)(YkS live idx nl)(Ymb tag idx nl d(n2w size*n2w 8)%w)).
apply(Yd0e pre fin tab moved ord heap size stride(2*cap)root count idx nl n p d live tag ret Layout Root Tree Links ltac:(lia)ltac:(intro E;rewrite E in Bound;lia)IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(Yk5 z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Inverse.
- apply Yat;[discriminate|exact T].
- apply YaT.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QaaH.
Module QaaI.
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
Import QT QU QN Qax QAZ Qek QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT Qa6 Qbe QaZ Qao Qbb Qgn Qes QoE Qzu Qe2 QdL.
Import Q6M Qlj QaBE QaAb QBN QdN QaBF QQS Q5W QnP Q4d Q38.
Import alignment.
Import Parameters.
Import Q8C QaJo QaZz QaaE QaaH Q1y.
Theorem Yd18 {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next n p d live tag value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->sourceBase<=w2n heap ->Yn s heap ->w2n heap<=w2n Yy ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->Yi9 cap stride ->YjM cap stride ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live next ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->exists moved ord,Yzb t tab moved ord(YqN p ni root)(n2w size)count(2*cap)(YkS live ni next)(Ymb tag ni next d bits).
Proof.
intros ni count bits Lay((Ranges&_&_&_&_&_&Root&Tree&Index) &Links&Items)Head AtCap Base Hp Lim AN AO End Fit Large Pos LZ NZ Free Sub Par Strict M T Bit V N P Run.
change YjI with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]YoZ)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yo;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yo;lia).
destruct(Y73 entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbX9 entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZm entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDM pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YKl pre nodes root bits cap live tag).
{ apply(Y2A s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yl2 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yl2,YfQ in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YKq pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZn entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
assert(Full:Yd14 pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact Stage|split;[exact(Yd0a s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field)|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+destruct(Items j Prior)as(i&E&Valid&Tag' &Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold Ygl;rewrite(Field i 16 Valid eq_refl);exact Position].
+assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold Ygl,YfQ in*;change(memory pre)with(memory z);rewrite Back;reflexivity. }
assert(Map:mapped pre)by exact(YI _ _ _ _ Call M).
assert(Hp2:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Gl;exact Hp).
change(exists moved ord,Yzb fin tab moved ord(YqN p ni root)(n2w size)count(2*cap)(YkS live ni next)(Ymb tag ni next d bits)).
exact(Yd17 pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret Map Base Layout Full Pr ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaT _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim AN AO End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict Fit Large Tail).
Qed.
End QaaI.
Module QaaJ.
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
Import QT QU QN Qek QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad QN QT Qa6 Qao Qbb Qgn Qes QoE Qzu QdL.
Import Q6M QdN QQS Q5W Q4d Q38.
Import alignment.
Import Parameters.
Import QaCC Qm0 Qna Qes QoE QaEB QFb QaEF QaaI Qaa9 Q1y.
Definition Y5X {F} (s:state 64 F)tab keys nodes order size stride cap pos next:=fresh_layout s tab keys nodes order pos size stride cap next/\ exists root live tag,Yd0p s tab keys nodes order root size stride pos cap live tag/\ forall i,live i ->0<w2n i<w2n next.
Theorem Yd19 {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YDH s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,Y5X t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal)as Index.
destruct(Yblo s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(Ybly s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Fits:Yi9 cap stride/\YjM cap stride).
{ unfold Yi9,YjM;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
destruct(Yd18 s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_&NR&_);lia)Hp Lim An Ao End(proj1 Fits)(proj2 Fits)Pos LZ NZ Free Sub Par Strict M T Bit V N P Run)as(ns1&od1&J).
pose proof(proj1 J)as(_&_&_&_& [_ NP] & [_ OP] &_).
rewrite NPtr in NP;injection NP as<-;rewrite OPtr in OP;injection OP as<-.
exists nodes2,order2;split;[exact Layout|exists(YqN p ni root),(YkS live ni next),(Ymb tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.
End QaaJ.
Module QaaK.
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
Import QT QU QN Qax QQ Qil QgJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 Qa1 QN QT QsX Qa6 Qbe Qao Qbb Qgn Qes QeM QaL QdL.
Import Q6M QdN.
Import alignment.
Import Parameters.
Import Q8y QaBb QPQ Qm0 QOe QQx Qab QaCA QaCB QU9 Qsz QxY QeM Q7U QaCV.
Theorem Yd1A {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key ret:let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->YvE s tab nodes order root size pos cap live tag stored ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->YAZ tab order cap key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ybcb t tab keys nodes order root size stride pos next cap live tag.
Proof.
intros stored Lay Routed Head Nonzero Room Pos Above SR Before M T V K Width Run.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqE panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Ybcb last tab keys nodes order root size stride pos next cap live tag).
apply(Ybcc st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaaK.
Module QaaL.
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
Import QU QhS Qdc QaM QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA QiV Qux QgQ Qh7.
Import alignment.
Import QwS QgJ.
Local Opaque Yi guestAst evaluate.
Import Qvo QfR QiV Qux QCa QaaD QaaJ Qaa9 Qaa8 QaaK QnT.
Definition Yd1B {F}(s:state 64 F)tab cap keys nodes order pos next:=Y5X s tab keys nodes order 20 24 cap pos next/\YbdA s keys nodes order cap/\2<=cap/\0<w2n next<=cap+1/\w2n pos<=cap/\w2n next=2*w2n pos/\exists half,cap=2*half.
Definition Yd1C {F}(s:state 64 F)tab:=exists cap keys nodes order pos next,Yd1B s tab cap keys nodes order pos next.
Lemma Yd1D {F}(s:state 64 F)tab cap keys nodes order pos next:Yd1B s tab cap keys nodes order pos next ->YbeX s tab cap keys nodes order pos next.
Proof. intros((Fresh&r&l&g& [R J] &B) &Rest);split;[split;[exact Fresh|exists r,l,g;auto]|exact Rest]. Qed.
Lemma Yd1E {F}(s:state 64 F)tab keys nodes order:Yd12 s tab keys nodes order 18 ->Yd1C s tab.
Proof. intros(pos&next&r&l&g&Back&Fresh&Both&Before&Bounds);exists 64,keys,nodes,order,pos,next;split;[split;[exact Fresh|exists r,l,g;auto]|split;[exact Back|repeat split;try lia;exists 32;reflexivity]]. Qed.
Lemma Yd1F {F}(s t:state 64 F)tab m cap keys nodes order pos next key:mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd1B s tab cap keys nodes order pos next ->w2n next+1<=cap ->w2n pos<cap ->eval s access_key=Some(ValWord key) ->YAZ tab order cap key 20 ->w2n key+20<=dimword 64 ->evaluate(Y61 access_key,s)=(None,t) ->Yd1C t tab/\Yl t m 40=Yl s m 40.
Proof.
intros M Aa Low(Fused&Back&Min&Nonzero&Count&Occupancy&Even)Room Pos K Sep Fit E.
destruct Fused as(Fresh&root&live&tag& [Route Link] &Before).
assert(Ready:YwF s tab keys nodes order 20 24 cap pos next)by(split;[exact Fresh|exists root,live,tag;auto]).
pose proof(YbdC s t(Y61 access_key)None keys nodes order cap(YbdG _)M Back E(or_introl eq_refl))as Bt.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";access_key;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(Ybcm en mid tab keys nodes order pos 20 24 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Out.
pose proof(Yd1A en mid tab keys nodes order pos 20 24 cap root next live tag _ key ret(proj1 Fresh)Route(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Sep Fit Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Routed.
pose proof(Yd0n en mid tab keys nodes order pos 20 24 cap root next live tag _ key ret(proj1 Fresh)Route Link(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Linked.
pose proof(proj1(proj1 Fresh))as(_&_&Lim);change(w2n Yy)with 2952790016 in Lim.
assert(One:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Next:w2n(next+n2w 1)%w=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n((next+n2w 1)+n2w 1)%w=w2n next+2)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Ne:pos<>(pos+n2w 1)%w)by(intro Eq;rewrite<-Eq in One;lia).
pose proof(Yd0q mid tab keys nodes order root 20 24 pos next cap live tag Ne Routed Linked)as Aligned.
split.
- destruct Out as[(F0&r&l&g&I&B)|(F1&r&l&g&I&B)];destruct Aligned as[Old|(p&d&New)].
+exists cap,keys,nodes,order,pos,next;split;[split;[exact F0|exists root,live,tag;auto]|exact(conj Bt(conj Min(conj Nonzero(conj Count(conj Occupancy Even)))))].
+destruct(Yd0o mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1 I)(proj1(proj1 New)))as[Eq _];contradiction.
+destruct(Yd0o mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1(proj1 Old))(proj1 I))as[Eq _];contradiction.
+exists cap,keys,nodes,order,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
*split;[exact F1|];eexists _,_,_;split;[exact New|];intros i[Live|[Eq|Eq]];try subst i;[specialize(Before i Live)| |];lia.
*split;[exact Bt|repeat split;try exact Even;lia].
- apply(Ybd1 en mid tab keys nodes order pos 20 24 cap next _ key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
left;rewrite Yo by(pose proof(w2n_lt tab);lia);lia.
Qed.
End QaaL.
Module QaaM.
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
Import Qae Qh5 Qaa Qad QN QT QsX Qa6 Qao Qbb Qgn Qes Qzu QdL.
Import Q6M QdN Q4d Q38.
Import alignment.
Import Parameters.
Import QaBe Q8y Qna QaBb QAh Qab QaCC QaBi Qm0 QFb QaEE QnD QaaJ Q1y.
Theorem Yd1G {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLZ s nodes live tag stored bits ->YRb s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE2 YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,Y5X t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YQa t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index)as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Ybat s t YjI nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydt s tab 40 nodes T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YDH s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,Y5X fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(Yd19 u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yn(Yj u)heap)|change(YdQ(Yj u)tab keys nodes order pos size stride cap)|change(Yzb(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yl2(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(YDH(Yj u)nodes bits live tag stored i leaf d side)|change(Yc6(Yj u)key d=Some side)|change(forall q,w2n q<w2n d ->Yc6(Yj u)key q=Yc6(Yj u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YQa fin tab(2*cap)).
{ apply(Yblx u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yn(Yj u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yj u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YQa(Yj t)tab(2*cap));rewrite<-Final;exact Frame];change(Y5X(Yj t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.
End QaaM.
Module QaaN.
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
Import QT QU QN Qax QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qad Qa1 QN QT QsX Qa6 Qbe Qao Qbb Qgn Qes QeM QaL QdL.
Import Q6M QdN.
Import alignment.
Import Parameters.
Import Q8y QaBb QPQ Qm0 QOe QQx Qab QaCA QaCB QU9 Qsz QxY QeM Q7U.
Import QnD QaBy QaCX QFb QaaJ QaaM QaZy Q1y.
Definition Yd1H {F}(t:state 64 F)tab heap keys nodes order size stride cap pos next:=Y5X t tab keys nodes order size stride cap pos next \/exists ns ord,Y5X t tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w/\YQa t tab(2*cap).
Import Qd4.
Theorem Yd1I {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YvE s tab nodes order root size pos cap live tag stored ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylj size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->Yd1H t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(Ybbo s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yj t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybch pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];split.
2:{ change(Yzb(Yj t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
apply(Yd0Z pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;unfold pre,Ya;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(Ybbv fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(YbbY pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybbm _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
destruct(Yd1G pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YQa(Yj t)tab(2*cap));rewrite Frame;exact Storage];change(Y5X(Yj t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem Yd1J {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:Y5X s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylj size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd1H t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& [Routed Link] &Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqE panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yd1H last tab heap keys nodes order size stride cap pos next).
apply(Yd1I st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Yzb(Yj st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaaN.
Module QaaO.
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
Import QT QU QN Qax Qek QQ Qil.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae Qh5 Qaa Qad Qa1 QN QT QsX Qa6 Qbe Qao Qbb Qgn Qes QoE Qzu QeM QaL QdL.
Import Q6M QdN QQS Q5W Q4d Q38.
Import alignment.
Import Parameters.
Import QaCC Qm0 Qna QPQ Qes QoE QFb QaEF QaaI Q1y QoK QaaJ QaaN QaZy QaCA Qd4.
Theorem Yd1K {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 -> (forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->insertion_parent live tag(Yl2 s nodes)root d p n ->w2n d<w2n(tag n) ->YDH s nodes bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpV tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,Y5X t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal)as Index.
destruct(Ybm3 s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(Ybly s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Fits:Yi9 cap stride/\YjM cap stride).
{ unfold Yi9,YjM;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yy)with 2952790016 in OR2;nia. }
destruct(Yd18 s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_&NR&_);lia)Hp Lim An Ao End(proj1 Fits)(proj2 Fits)Pos LZ NZ Free Sub Par Strict M T Bit V N P Run)as(ns1&od1&J).
pose proof(proj1 J)as(_&_&_&_& [_ NP] & [_ OP] &_).
rewrite NPtr in NP;injection NP as<-;rewrite OPtr in OP;injection OP as<-.
exists nodes2,order2;split;[exact Layout|exists(YqN p ni root),(YkS live ni next),(Ymb tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_&_&OR);change(w2n Yy)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.
Import QaBe Q8y Qna QaBb QAh Qab QaCC QPQ QaBi Qm0 QFb QaCX QaEE QnD QaEF QaaJ Q1y.
Theorem Yd1L {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdQ s tab keys nodes order pos size stride cap ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpV tab heap keys nodes order cap stride key size -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YLZ s nodes live tag stored bits ->YRb s nodes live tag stored bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE2 YjI,s)=(Some(panSem.Return ret),t) ->exists ns ord,Y5X t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YQa t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index)as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(Ybat s t YjI nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydt s tab 40 nodes T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YDH s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,Y5X fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(Yd1K u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yn(Yj u)heap)|change(YdQ(Yj u)tab keys nodes order pos size stride cap)|change(Yzb(Yj u)tab nodes order root(n2w size)pos cap live tag)|change(Ydj(Yj u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yl2(Yj u)nodes)root d p i)|change(mapped(Yj u))|change(YDH(Yj u)nodes bits live tag stored i leaf d side)|change(Yc6(Yj u)key d=Some side)|change(forall q,w2n q<w2n d ->Yc6(Yj u)key q=Yc6(Yj u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YQa fin tab(2*cap)).
{ apply(Yblx u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yn(Yj u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yj u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YQa(Yj t)tab(2*cap));rewrite<-Final;exact Frame];change(Y5X(Yj t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.
Import QaBe Q8y Qna QaBb QAh QPQ Qm0 QOe QQx Qab QaCA QaCB QU9 Qsz QxY QeM Q7U.
Import QnD QaBy QaCX QFb QaaJ QaZy Q1y.
Theorem Yd1M {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdQ s tab keys nodes order pos size stride cap ->YvE s tab nodes order root size pos cap live tag stored ->Yzb s tab nodes order root(n2w size)pos cap live tag ->Ydj s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpV tab heap keys nodes order cap stride key size -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylj size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->Yd1H t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(Ybbo s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yj t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybch pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];split.
2:{ change(Yzb(Yj t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
apply(Yd0Z pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;unfold pre,Ya;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(Ybbv fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(YbbY pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(Ybbm _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
destruct(Yd1L pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YQa(Yj t)tab(2*cap));rewrite Frame;exact Storage];change(Y5X(Yj t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem Yd1N {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:Y5X s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->Yn s heap ->w2n heap<=w2n Yy ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YpV tab heap keys nodes order cap stride key size ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylj size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd1H t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& [Routed Link] &Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqE panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yd1H last tab heap keys nodes order size stride cap pos next).
apply(Yd1M st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdQ(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(Ybbv s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Yzb(Yj st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(Ydj(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaaO.
Module QaaP.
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
Import QU QhS Qdc QaM QaX QZ Qa3 Qa6 Qad Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import QaS Qhz QtJ Qoa QaA Qh7 Qae.
Import alignment.
Import QwS QgJ.
Local Opaque Yi guestAst evaluate.
Import Qvo QfR QCa Q3j QaS QnT QaaL QaaN.
Lemma Yd1O {F}(s t:state 64 F)tab m cap keys nodes order pos next key heap:mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd1B s tab cap keys nodes order pos next ->(cap<w2n next+1 \/cap<=w2n pos) ->eval s access_key=Some(ValWord key) ->w2n key+27<=w2n tab ->sourceBase<=w2n tab ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->aligned 3 heap ->evaluate(Y61 access_key,s)=(None,t) ->Yd1C t tab/\Yl t m 40=Yl s m 40.
Proof.
intros M Aa Low Table Full K KeyLow Base Hp Floor Lim Ah E.
pose proof(Yd1D _ _ _ _ _ _ _ _ Table)as Weaker;pose proof(proj1 Weaker)as Ready.
destruct Table as(Both&Back&Min&Bounds&Count&Occupancy& (half&Even)).
pose proof(YbdC s t(Y61 access_key)None keys nodes order cap(YbdG _)M Back E(or_introl eq_refl))as Bt.
destruct Back as(Ak&An&Ao&h&Hh&End&Limit);unfold Yn in Hp;rewrite Hp in Hh;injection Hh as<-.
assert(Init:YaK 0(globals s))by(exists heap;split;[exact Hp|lia]).
pose proof(Y4W s t _ _ 0(YbdG _)M Init E(or_introl eq_refl))as Top.
assert(KB:sourceBase<=w2n keys)by(pose proof Ready as(((_&L&_) &_) &_);lia).
assert(Edge:w2n next=cap)by lia;assert(Pos:w2n pos<cap)by lia.
assert(Sep:YAZ tab order cap key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";access_key;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- destruct(Yd1J en mid tab heap keys nodes order pos 20 24 3 cap next(panSem.Word(n2w 1))key ret Both ltac:(lia)Edge Pos Hp Lim KB Ak An Ao Ah End eq_refl Min ltac:(lia)M eq_refl eq_refl eq_refl(or_introl(or_introl eq_refl))Body)as[Hit|(ns&ord&Insert&Storage)].
+exists cap,keys,nodes,order,pos,next;unfold Yd1B;split;[exact Hit|];split;[exact Bt|repeat split;try lia;exists half;exact Even].
+exists(2*cap),heap,ns,ord,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;unfold Yd1B;split;[exact Insert|];split;[exact(YbdB mid tab heap ns ord _ 20 24(2*cap) (proj1(proj1 Insert))Storage Top)|].
pose proof Ready as((((_&_&High) &_) &_) &_);change(w2n Yy)with 2952790016 in High.
assert(N1:w2n(next+n2w 1)%w=cap+1)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite !Yo by(change(dimword 64)with 18446744073709551616;lia);repeat split;try lia;exists cap;reflexivity.
- apply(Ybvt en mid tab heap keys nodes order pos 20 24 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Min Hp Floor Lim Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
rewrite Yo by(pose proof(w2n_lt tab);lia);lia.
Qed.
End QaaP.
Module QaaQ.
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
Import QU QhS QaM QaX QaO QZ Qa3 Qa6 Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qvo QdO QfR Qy5 QCa Q7q Q89 QaaL QaaP.
Lemma Yd1P {F} root(start s t:state 64 F)tab m array count j:Ybvz root start tab ->sourceBase<=w2n tab ->reached root start YbeV s ->mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd1C s tab ->Ya s(strlit "al_addrs")array ->Ya s YvL(n2w j) ->j<count ->YPq s tab array count ->evaluate(YbeV,s)=(None,t) ->Ya t(strlit "aa")tab/\Yd1C t tab/\YPq t tab array count/\ Ya t YvL(n2w(j+1)) /\Yl t m 40=Yl s m 40.
Proof.
intros Heap Base Path M Aa Low(cap&keys&nodes&order&pos&next&Table)A I J Bound Run.
rewrite(proj1(proj2 access_commands))in Run,Path.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y61 access_key,s))as[[r|]u]eqn:Call in Run;[discriminate|].
pose proof(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ s))as At.
destruct(Heap s At)as(hp&Hp&Floor&Limit&Al).
destruct(Ybvy s u tab array count j A I Bound J Call)as(key&K&KeyLow).
pose proof(Ybvw s u tab cap keys nodes order pos next key hp M Aa(Yd1D _ _ _ _ _ _ _ _ Table)Hp Floor Limit K KeyLow Call)as Keep.
assert(Ok:Yd1C u tab/\Yl u m 40=Yl s m 40).
{ destruct(N.le_gt_cases(w2n next+1)cap)as[Room|Full];[destruct(N.lt_ge_cases(w2n pos)cap)as[Pos|FullPos]|].
- apply(Yd1F s u tab m cap keys nodes order pos next key M Aa Low Table Room Pos K);[right;lia|pose proof(w2n_lt tab);lia|exact Call].
- exact(Yd1O s u tab m cap keys nodes order pos next key hp M Aa Low Table(or_intror FullPos)K KeyLow Base Hp Floor Limit Al Call).
- exact(Yd1O s u tab m cap keys nodes order pos next key hp M Aa Low Table(or_introl Full)K KeyLow Base Hp Floor Limit Al Call). }
assert(Au:Ya u(strlit "aa")tab)by(unfold Ya;rewrite(QaO.Ybf(strlit "aa") (Y61 access_key)eq_refl s u _ Call Logic.I);exact Aa).
assert(Iu:Ya u YvL(n2w j))by(unfold Ya;rewrite(QaO.Ybf YvL(Y61 access_key)eq_refl s u _ Call Logic.I);exact I).
rewrite evaluate_eqn in Run;cbn[YbdN evaluate_body]in Run;rewrite(Ybg u YvL _(n2w 1)Iu)in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate];rewrite word_add_n2w.
destruct Ok as(Layout&Gas);split;[apply Yat;[discriminate|exact Au]|split;[exact Layout|split;[exact(Ybvx s u tab array count Bound Keep)|split;[apply YaT|exact Gas]]]].
Qed.
Lemma Yd1Q {F} root(start:state 64 F)tab m array n:Ybvz root start tab ->sourceBase<=w2n tab ->forall j s t,reached root start access_loop s ->mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd1C s tab ->Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")n ->Ya s YvL(n2w j) ->j<=w2n(n+n2w 1)%w ->YPq s tab array(w2n(n+n2w 1)%w) ->evaluate(access_loop,s)=(None,t) ->Ya t(strlit "aa")tab/\Yd1C t tab/\Yl t m 40=Yl s m 40.
Proof.
intros Heap Base j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t Path M Aa Low Layout A Nl I J Bound Run.
rewrite evaluate_eqn in Run;cbn[access_loop evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s YbeU)as[[[w]| | ]|]eqn:G in Run;try discriminate.
destruct(negb _)eqn:On in Run;[|injection Run as<-;auto].
assert(Lt:j<w2n(n+n2w 1)%w).
{ destruct(N.eq_dec j(w2n(n+n2w 1)%w))as[->|Ne];[|lia].
rewrite n2w_w2n in I;change(eval s(Cmp Less(Var Local YvL)(increment(strlit "nal")(n2w 1)))=Some(ValWord w))in G.
cbn[eval]in G;rewrite I,(Ybg s _ _ _ Nl)in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs,Z.ltb_irrefl in G;injection G as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(YbeV,dec_clock s))as[[r|]u]eqn:Iter in Run.
{ pose proof(YfF _(proj2(proj2 access_commands))_ _ _ Iter)as Ex;destruct r;try discriminate;contradiction. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as At.
destruct(Yd1P root start(dec_clock s)u tab m array _ j Heap Base At M Aa Low Layout A I Lt Bound Iter)as(Au&Lu&Bu&Iu&Gas).
pose proof(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick Iter(or_introl eq_refl)))as Next.
assert(Au2:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaO.Ybf(strlit "al_addrs")YbeV eq_refl _ _ _ Iter Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")n)by(unfold Ya;rewrite(QaO.Ybf(strlit "nal")YbeV eq_refl _ _ _ Iter Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Iter)as Dec;change(clock u<=clock s-1)in Dec.
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Next(YI _ _ _ _ Iter M)Au Low Lu Au2 Nu Iu ltac:(lia)Bu Run)as(AaT&LtT&End).
exact(conj AaT(conj LtT(eq_trans End Gas))).
Qed.
End QaaQ.
Module QaaR.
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
Import QU QhS Qdc QaM QaX QZ Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa QaA QiV Qux QgQ Qh7.
Import alignment.
Import QwS Qag QgJ.
Local Opaque Yi guestAst evaluate.
Import QnT Qaa9 Qaa8 QaaK Qvo QaaD.
Lemma Yd1R {F}(s t:state 64 F)tab keys nodes order m j e key:mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<18 ->Yd12 s tab keys nodes order j ->eval s e=Some(ValWord key) ->w2n key+27<=w2n tab ->evaluate(Y61 e,s)=(None,t) ->Yd12 t tab keys nodes order(j+1) /\Yl t m 40=Yl s m 40/\ locals t=locals s/\FLOOKUP(globals t)YEC=FLOOKUP(globals s)YEC.
Proof.
intros M Aa Low J(pos&next&root&live&tag&Back&Fresh& [Route Link] &Before&Positive&Slots)K Sep E.
assert(Ready:YwF s tab keys nodes order 20 24 64 pos next)by(split;[exact Fresh|exists root,live,tag;auto]).
pose proof(YbdC s t(Y61 e)None keys nodes order 64(YbdG _)M Back E(or_introl eq_refl))as Bt.
pose proof(Yap _ _ protected_precompiles(Y61 e,s) (proj1 M)eq_refl _ _ E)as Global.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
assert(Query:YAZ tab order 64 key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
pose proof(Ybcm en mid tab keys nodes order pos 20 24 64 next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Query Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Out.
pose proof(Yd1A en mid tab keys nodes order pos 20 24 64 root next live tag _ key ret(proj1 Fresh)Route(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Query Fit Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Routed.
pose proof(Yd0n en mid tab keys nodes order pos 20 24 64 root next live tag _ key ret(proj1 Fresh)Route Link(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Linked.
assert(One:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Next:w2n(next+n2w 1)%w=w2n next+1)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n((next+n2w 1)+n2w 1)%w=w2n next+2)by(rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Ne:pos<>(pos+n2w 1)%w)by(intro Eq;rewrite<-Eq in One;lia).
pose proof(Yd0q mid tab keys nodes order root 20 24 pos next 64 live tag Ne Routed Linked)as Aligned.
split.
- destruct Out as[(F0&r&l&g&I&B)|(F1&r&l&g&I&B)];destruct Aligned as[Old|(p&d&New)].
+exists pos,next,root,live,tag;split;[exact Bt|split;[exact F0|split;[exact Old|split;[exact Before|lia]]]].
+destruct(Yd0o mid tab nodes order _ _ _ _ _ 64 _ _ _ _(proj1 I)(proj1(proj1 New)))as[Eq _];contradiction.
+destruct(Yd0o mid tab nodes order _ _ _ _ _ 64 _ _ _ _(proj1(proj1 Old))(proj1 I))as[Eq _];contradiction.
+eexists _,_,_,_,_;split;[exact Bt|split;[exact F1|split;[exact New|split]]].
*intros i[Live|[Eq|Eq]];try subst i;[specialize(Before i Live)| |];lia.
*lia.
- split;[|split;[reflexivity|exact Global]].
apply(Ybd1 en mid tab keys nodes order pos 20 24 64 next _ key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Query Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
left;rewrite Yo by(pose proof(w2n_lt tab);lia);lia.
Qed.
End QaaR.
Module QaaS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhS QaM QaX QZ Qa3 Qa6 Qaa Qbb QQ QbL.
Import Parameters.
Import lemmas.
Import Qhz QtJ Qoa Qbe Qh7.
Import alignment.
Import QwS.
Local Opaque Yi guestAst evaluate.
Import Qvo QdO QfR Qy5 Q6s QaaD QaaR.
Lemma Yd1S {F}(s t:state 64 F)tab keys nodes order m base j:mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<18 ->Yd12 s tab keys nodes order j ->FLOOKUP(globals s)YEC=Some(ValWord base) ->w2n base+367<=w2n tab ->Ya s YvL(n2w j) ->evaluate(YbdO,s)=(None,t) ->Ya t YvL(n2w(j+1)) /\Ya t(strlit "aa")tab/\Yd12 t tab keys nodes order(j+1) /\Yl t m 40=Yl s m 40/\FLOOKUP(globals t)YEC=Some(ValWord base).
Proof.
intros M Aa Low J Ready Ptr Space I Run;rewrite evaluate_eqn in Run;cbn[YbdO evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y61 YbdM,s))as[[r|]u]eqn:Insert in Run;[discriminate|].
assert(Key:eval s YbdM=Some(ValWord(base+n2w(j*20))%w)).
{ cbn[YbdM eval extra.OPT_MMAP];rewrite Ptr,I.
change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(Fit:w2n(base+n2w(j*20))%w+27<=w2n tab)by(rewrite Yo by(pose proof(w2n_lt tab);lia);lia).
destruct(Yd1R s u tab keys nodes order m j YbdM _ M Aa Low J Ready Key Fit Insert)as(A&G&L&P).
assert(Iu:Ya u YvL(n2w j))by(unfold Ya;rewrite L;exact I).
rewrite evaluate_eqn in Run;cbn[YbdN evaluate_body]in Run;rewrite(Ybg u YvL _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaT|split].
- apply Yat;[discriminate|unfold Ya;rewrite L;exact Aa].
- split;[exact A|split;[exact G|exact(eq_trans P Ptr)]].
Qed.
Theorem Yd1T {F}(s t:state 64 F)tab keys nodes order m base j:mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<=18 ->Yd12 s tab keys nodes order j ->FLOOKUP(globals s)YEC=Some(ValWord base) ->w2n base+367<=w2n tab ->Ya s YvL(n2w j) ->evaluate(warm_loop,s)=(None,t) ->Ya t(strlit "aa")tab/\Yd12 t tab keys nodes order 18/\Yl t m 40=Yl s m 40.
Proof.
remember(18-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Aa Low Range Ready Ptr Space I Run.
rewrite evaluate_eqn in Run;cbn[warm_loop evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s YbdP)as[[[w]| | ]|]eqn:Guard in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;assert(Eq:j=18).
{ destruct(N.eq_dec j 18)as[Done|Ne];[exact Done|].
assert(Check:forallb(fun k=>((n2w(N.of_nat k):word 64)<n2w 18)%w)(List.seq 0 18)=true)by(vm_compute;reflexivity).
apply forallb_forall with(x:=N.to_nat j)in Check;[|apply in_seq;lia].
rewrite N2Nat.id in Check;cbn[YbdP eval]in Guard;rewrite I in Guard;cbn[ValWord word_cmp]in Guard;rewrite Check in Guard;injection Guard as<-;discriminate On. }
subst j;auto. }
assert(J:j<18).
{ destruct(N.eq_dec j 18)as[->|Ne];[|lia].
cbn[YbdP eval]in Guard;rewrite I in Guard;change(Some(ValWord(n2w 0))=Some(ValWord w))in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(YbdO,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfF YbdO eq_refl(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(Yd1S(dec_clock s)u tab keys nodes order m base j M Aa Low J Ready Ptr Space I Step)as(Iu&Au&R&Gas&P).
destruct(IH(18-(j+1))ltac:(lia) (j+1)u eq_refl(YI _ _ _ _ Step M)Au Low ltac:(lia)R P Space Iu Run)as(At&Final&G);exact(conj At(conj Final(eq_trans G Gas))).
Qed.
Lemma Yd1U {F}(start s t:state 64 F)m base tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y6P s ->mapped s ->YbdH s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YEC=Some(ValWord base) ->w2n base+367<=w2n tab ->follows_route YbeQ Y6P s YSr t ->exists keys nodes order,Ya t(strlit "aa")tab/\Yd12 t tab keys nodes order 18/\Yl t m 40=Yl s m 40.
Proof.
intros Ms Base At M Init A Ptr Space Path.
destruct(Yd13 start s m Ms Base At Init)as(a&keys&nodes&order&Aa&Low&Ready);unfold Ya in Aa;rewrite A in Aa;injection Aa as<-.
rewrite warming_commands in Path;destruct Path as(q&x& [= <-] &E1&b&y& [= <-] &E2&r&z& [= <-] &E3&_& <-).
inversion E1;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion E2;subst;match goal with E:evaluate(Assign Local YvL _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
inversion E3;subst.
lazymatch goal with E:evaluate(warm_loop,?st)=(None,_) |- _=>exists keys,nodes,order;apply(Yd1T st _ tab keys nodes order m base 0 M ltac:(apply Yat;[discriminate|exact A])Low ltac:(lia)Ready Ptr Space(YaT _ _ _)E)end.
Qed.
End QaaS.
Module QaaT.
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
Import QdL QcG.
Import asm.
Import Qmk QQ QaR QfR Qqm QJ Qkd QaFs.
Import QQT QaJm QaJl Qbu QaJp QaZY QaJq.
Fixpoint framed_rollback_run(passes depth:nat)(m:YEE)tab(saved:word 64) (owned:word 64->bool):bool:=if w2n(Y8 m tab 24)<=?w2n saved then true else match passes with O=>false|S rest=>YcBs depth m tab(fun leaf=>List.forallb owned(Ycyh m tab leaf) &&framed_rollback_run rest depth(YIP m tab leaf)tab saved owned)end.
Lemma Yd1V {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Break,t).
Proof. intro Run;exact(YiD truncate_body eq_refl _ _ _ Run). Qed.
Lemma Yd1W {F}(s u finish:state 64 F)tab r:mapped s ->Ya s(strlit "t")tab ->Yan YO9 s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YU1,s)=(r,finish) ->r<>Some TimeOut ->exists(findst z:state 64 F)leaf,locals u=locals s/\memory findst=memory s/\Ya findst(strlit "t")tab/\leaf<>n2w 0/\ evaluate(Yh guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\ memory u=YIP(memory s)tab leaf.
Proof. intros M T On Body Loop Done.
destruct(Yb77 truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc&rv&Call&Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(YbvZ YO9 truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args&ls&sh&entry&last&RS&C&Fr&_&Del&End&Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
destruct(YcBl entry last tab(eq_trans Ce(proj1 M))(Arg tab T)Del)as(findst&z&leaf&Tf&Ff&NZ&Lookup&Result).
pose proof(f_equal(@memory 64 F)Ff:memory findst=memory entry)as Mf.
pose proof(f_equal(@memory 64 F)End)as Out;change(memory u=memory last)in Out.
exists findst,z,leaf;split;[exact Loc|split;[congruence|split;[exact Tf|split;[exact NZ|split;[exact Lookup|rewrite Out,Result,Me;reflexivity]]]]].
Qed.
Theorem Yd1X {F} passes depth(s t:state 64 F)tab saved owned:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(YU1,s)=(None,t) ->forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
revert s;induction passes as[|p IH];intros s Map T N Check Run cell Outside;pose proof Run as Loop.
all:change(evaluate(While YO9 truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s YO9)as[[[v]| | ]|]eqn:G;try discriminate Run;destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;try solve[injection Run as<-;reflexivity];assert(NZ:v<>n2w 0)by(intro D;subst;discriminate Take);cbn[framed_rollback_run]in Check;rewrite(YcBu _ _ _ _ T N G NZ)in Check;try discriminate Check.
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(Yd1V _ _ Body)|exact(Yaa8 _ _ Body)]. }
assert(On:Yan YO9 s=true)by(unfold Yan;rewrite G;cbn[ValWord];rewrite Take,C;reflexivity).
destruct(Yd1W s u t tab None Map T On Body Loop ltac:(discriminate))as(st&z&leaf&Loc&Mem&Tb&Nonzero&Lookup&Image).
rewrite<-Mem in Check;destruct(YcBt _ _ _ _ depth _ Tb Check Lookup)as(i&E&Paid);injection E as<-.
destruct Paid as[Z|Paid];[contradiction|];rewrite Mem in Paid;apply Bool.andb_true_iff in Paid as[Slots Next];rewrite<-Image in Next.
transitivity(memory u cell).
- apply(IH u(YI _ _ _ _ Body Map));[unfold Ya;rewrite Loc;exact T|unfold Ya;rewrite Loc;exact N|exact Next|exact Run|exact Outside].
- rewrite Image;apply Ycyi;intro In;apply List.forallb_forall with(x:=cell)in Slots;congruence||exact In.
Qed.
End QaaT.
Module QaaU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qa1 Qil.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QcG.
Import asm.
Import Qmk Qbe QQ QaR Qap Qaz QfR Qqm QJ.
Import Qbu QaJp QaJq QaJo QaaT QaJt QaA.
Lemma Yd1Y depth mem nodes bits(P Q:word 64->bool): (forall i,P i=true ->Q i=true) ->forall i,check_lookup_tree depth mem nodes bits P i=true ->check_lookup_tree depth mem nodes bits Q i=true.
Proof.
intros Weaken;induction depth as[|d IH];intros i Good;cbn[check_lookup_tree]in*;destruct(bool_decide(i=n2w 0));try reflexivity;destruct(bool_decide(Ygl mem nodes i 24=bits));try exact(Weaken i Good);try discriminate Good.
apply Bool.andb_true_iff in Good as[L R];apply Bool.andb_true_iff;split;apply IH;assumption.
Qed.
Lemma Yd1Z passes depth m tab saved owned:framed_rollback_run passes depth m tab saved owned=true ->check_rollback_run passes depth m tab saved=true.
Proof.
revert m;induction passes as[|p IH];intros m Good;cbn[framed_rollback_run]in Good;cbn[check_rollback_run];destruct(w2n(Y8 m tab 24)<=?w2n saved);try reflexivity;try discriminate Good.
unfold YcBs in*;eapply Yd1Y;[|exact Good].
intros i Q;apply Bool.andb_true_iff in Q as[_ Tail];exact(IH _ Tail).
Qed.
Lemma Yd1a {F} g p(s t:state 64 F)value:falls_through p=true ->evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
- destruct r;try discriminate E;pose proof(YiD p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Theorem Yd1b {F} (s t:state 64 F)tab saved passes depth owned ret k:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->source_work YE(Yh guestFn_htab_truncate)s=Some k ->k<=YcCE passes/\ forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
intros M T N Check Run Work;split.
- exact(YcCF s t tab saved depth _ k passes M T N(Yd1Z _ _ _ _ _ _ Check)Run ltac:(discriminate)Work).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&_&Tail& ->).
set(entry:=set_var(strlit "stride")v s)in*.
destruct(YdA YU1(panLang.Return(panLang.Const(n2w 0)))entry fin ret(fun a b w=>Yd1a YO9 truncate_body a b w eq_refl)Tail)as(u&Loop&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
exact(Yd1X passes depth entry u tab saved owned M(Yat s(strlit "stride")v(strlit "t")tab ltac:(discriminate)T) (Yat s(strlit "stride")v(strlit "n")saved ltac:(discriminate)N)Check Loop).
Qed.
End QaaU.
Module QaaV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ QaJj Qbu QaJl QaZV QUR Qlj QaZX QaZr.
Theorem Yd1c {F}(s:state 64 F)tab nodes order root bytes current cap live tag:YDZ s tab nodes order root bytes current cap live tag ->tag root=(bytes*n2w 8)%w ->0<w2n current ->Y8(YIP(memory s)tab root)tab 56=n2w 0.
Proof.
intros T Tag Pos;pose proof T as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & (_&Live&Idx&Leaves) &Slots).
set(m:=memory s).
assert(N:Y8 m tab 40=nodes)by(unfold m,Y8,Yl in*;rewrite Nodes;reflexivity).
assert(O:Y8 m tab 48=order)by(unfold m,Y8,Yl in*;rewrite Ord;reflexivity).
assert(C:Y8 m tab 24=current)by(unfold m,Y8,Yl in*;rewrite Count;reflexivity).
assert(H:Y8 m tab 56=root)by(unfold m,Y8,Yl in*;rewrite Root;reflexivity).
destruct(Slots _(YcyW current Pos))as(i&Entry&LI).
assert(New:Y8(YVV m tab root)tab 56=root).
{ transitivity(Y8 m tab 56);[|exact H];apply(Ycyd _ _ _ cap);rewrite ?N,?O,?C.
- exact R.
- exact(proj1(Leaves root Live Tag)).
- unfold m;rewrite Entry;exact(Idx _ LI). }
change(Y8(YcBd(YVV m tab root)tab(Y8 m tab 40)root)tab 56=n2w 0).
rewrite N;unfold YcBd;rewrite New;destruct(bool_decide(root=root))eqn:E.
- exact(Yd0K _ tab nodes root cap(Ycya _ _ _ _ R)(Idx _ Live)).
- assert(bool_decide(root=root)=true)by(apply bool_decide_spec;reflexivity);congruence.
Qed.
End QaaV.
Module Q51.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbu QaP Q1y QT Qqm QaR QaMu.
Open Scope N_scope.
Local Opaque evaluate.
Definition journal_region {F} tab bytes nodes order cap(m:Yxn) :=Y8 m tab 56=n2w 0 \/exists(s:state 64 F)root current live tag,memory s=m/\ Yzb s tab nodes order root bytes current cap live tag.
End Q51.
Module QaaW.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import QaP QnP Q1y QaZp QaZl QaZa QaL Qe2 QeM QaJo.
Open Scope N_scope.
Definition Yd1d tab nodes order cap(a:word 64) := (exists off,off<64/\ a=(tab+n2w off)%w) \/ (exists(i:word 64)off,w2n i<=cap/\ off<32/\ a=Yb1 nodes i(n2w off)) \/ (exists i,w2n i<=cap/\ a=YfR order i).
Theorem Yd1e {F} (s:state 64 F)m tab nodes order root bytes current cap live tag:Yzb s tab nodes order root bytes current cap live tag -> (forall a,Yd1d tab nodes order cap a ->m a=memory s a) ->Yzb(set_memory m s)tab nodes order root bytes current cap live tag.
Proof.
intros(Table&Parents&Entries)Same.
destruct Table as(Ranges&Size&Bytes&Count&Nodes&Order&Root&Tree&Slots).
pose proof Tree as(Ord&RootLive&Bound&_).
assert(Header:forall off x,off<64 ->Yao s tab off x ->Yao(set_memory m s)tab off x).
{ intros off x Fit(Dom&Cell);split;[exact Dom|].
change(m(tab+n2w off)%w=Word x);rewrite Same;[exact Cell|left;exists off;auto]. }
assert(Node:forall i off,live i ->off<32 ->m(Yb1 nodes i(n2w off))=memory s(Yb1 nodes i(n2w off))).
{ intros i off L Fit;apply Same;right;left;exists i,off;auto. }
assert(Field:forall i off,live i ->off<32 ->Ygl m nodes i off=Ygl(memory s)nodes i off).
{ intros i off L Fit;unfold Ygl;rewrite Node by assumption;reflexivity. }
assert(Item:forall j,w2n j<w2n current ->m(YfR order j)=memory s(YfR order j)).
{ intros j J;apply Same;right;right;exists j;split;[lia|reflexivity]. }
split.
- split;[exact Ranges|split;[exact Size|]].
split;[apply Header;[lia|exact Bytes]|split;[apply Header;[lia|exact Count]|]].
split;[apply Header;[lia|exact Nodes]|split;[apply Header;[lia|exact Order]|split;[apply Header;[lia|exact Root]|]]].
split.
+apply(Y2A s(set_memory m s)nodes nodes root(bytes*n2w 8)%w cap live tag Tree).
intros i off L Fit;split;[apply Node;assumption|auto].
+intros j J;destruct(Slots j J)as(i&Read&L);exists i;split;[exact(eq_trans(Item j J)Read)|exact L].
- split.
+change(journal_parent_links m nodes root(bytes*n2w 8)%w live tag).
destruct Parents as[NZ Top Back Dist Parent]. constructor.
*exact NZ.
*rewrite(Field root 0 RootLive eq_refl);exact Top.
*intros i off L Int Lane.
assert(Fit:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
assert(Child:live(Ygl(memory s)nodes i off)).
{ destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
destruct Lane as[->| ->];[rewrite(Y4y _ _ _ _ _ A);exact LL|rewrite(Y4y _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
*intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
*intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
+change(Yd07 m nodes order current live tag(bytes*n2w 8)%w).
intros j J;destruct(Entries j J)as(i&Cell&L&Tag&Position).
exists i;rewrite(Item j J),(Field i 16 L eq_refl);auto.
Qed.
End QaaW.
Module QaaX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdL QZ.
Import asm.
Import Qmk QaR QfR Qqm QJ QQT Qbu QaJl QaJr QaZV QaJo QaZX QaP QaZi QaZp Q1y QaaV QaZa QaZZ.
Definition Yd1f {F} tab bytes(m:YEE):Prop:=Y8 m tab 56=n2w 0 \/exists(s:state 64 F)nodes order root current cap live tag,memory s=m/\ Yzb s tab nodes order root bytes current cap live tag.
Lemma Yd1g depth m nodes bits accept:covered_lookup_leaves depth m nodes bits accept(n2w 0).
Proof. destruct depth;cbn[covered_lookup_leaves];exact I. Qed.
Theorem Yd1h {F} tab bytes saved m: @Yd1f F tab bytes m ->exists n,rollback_pass_bound(N.to_nat(w2n(Y8 m tab 24)-w2n saved)) (N.to_nat(w2n(bytes*n2w 8)%w))m tab saved=Some n/\ N.of_nat n<=w2n(Y8 m tab 24)-w2n saved.
Proof.
intro Initial;eapply(Ycyp _ tab saved(@Yd1f F tab bytes));[|exact Initial|lia].
intros u[Empty|(s&nodes&order&root&current&cap&live&tag& <- &Linked)]Need.
- rewrite Empty;apply Yd1g.
- pose proof Linked as(T&Parents&Entries);pose proof T as(_&_& [_ Bytes] & [_ Count] & [_ Nodes] &_& [_ Root] & (Order&L&_) &_).
assert(B:Y8(memory s)tab 0=bytes)by(unfold Y8,Yl in*;rewrite Bytes;reflexivity).
assert(C:Y8(memory s)tab 24=current)by(unfold Y8,Yl in*;rewrite Count;reflexivity).
assert(N:Y8(memory s)tab 40=nodes)by(unfold Y8,Yl in*;rewrite Nodes;reflexivity).
assert(R:Y8(memory s)tab 56=root)by(unfold Y8,Yl in*;rewrite Root;reflexivity).
rewrite B,N,R,C;rewrite C in Need;assert(Pos:0<w2n current)by lia.
eapply(Ycyq s nodes(bytes*n2w 8)%w live tag _ Order);[|exact L|lia].
intros i V Tag;split.
+destruct(classical_dec(i=root))as[Eq|D].
*left;subst i;exact(Yd1c s tab nodes order root bytes current cap live tag T Tag Pos).
*right;set(after:=YIP(memory s)tab i);exists(set_memory after s),nodes,order,(Y8 after tab 56),(current-n2w 1)%w,cap,(YWG live(Ygl(memory s)nodes i 0)i),tag.
split;[reflexivity|exact(Yd0Y s tab nodes order root bytes current cap live tag i Linked Pos V Tag D)].
+rewrite(Ycye s tab nodes order root bytes current cap live tag i T V Tag Pos);exact(YcyW current Pos).
Qed.
End QaaX.
