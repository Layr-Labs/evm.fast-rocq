From Candidate Require Import ProofBatch0049 ProofBatch0000 ProofBatch0007 ProofBatch0024 ProofBatch0003 ProofBatch0011 ProofBatch0040 ProofBatch0044 ProofBatch0046 ProofBatch0012 ProofBatch0002 ProofBatch0039 ProofBatch0021 ProofBatch0038 ProofBatch0013 ProofBatch0036 ProofBatch0023 ProofBatch0053 ProofBatch0032 ProofBatch0047 ProofBatch0034 ProofBatch0029 ProofBatch0018 ProofBatch0035 ProofBatch0037 ProofBatch0025 ProofBatch0001 ProofBatch0006 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0051 ProofBatch0043 ProofBatch0052 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0054 ProofBatch0056 ProofBatch0055 ProofBatch0061 ProofBatch0010 ProofBatch0005 ProofBatch0026 ProofBatch0041 ProofBatch0009 ProofBatch0004 ProofBatch0058 ProofBatch0059 ProofBatch0045 ProofBatch0057 ProofBatch0008 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
Module Qaif.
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
Import QG QN QT QJ QQ Qae QaT Qa0 Qc4 QaL Qq9 QeO Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhU QyI QaX Qai Qe7 QaYZ QaYb.
Import QjP.
Theorem YdZf {F}(start sys mid mark after second done_:state 64 F)target lower owner hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->Yj mark=Yj mid ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->Yj second=Yj after ->Ya second(strlit "addr")target ->evaluate(Yep 8 "addr",second)=(None,done_) ->FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner) ->Yn second hp ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->112<=w2n owner ->88<=w2n target ->w2n target+8<=w2n owner ->memory done_ target=memory sys target.
Proof.
intros M B Root New E Addr First Frame K Run Ts H U P Time Floor Above Below.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Ys3 start sys mid lower M B At U P Time New)as(base&Ptr&Tx&FreshKeep).
pose proof(Ycuj start sys mid mark after target M B Root New E Addr First)as Gl.
assert(TsA:FLOOKUP(globals after)(strlit "ts")=Some(ValWord owner))by(change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner))in Ts;rewrite Frame in Ts;exact Ts).
rewrite Gl,Tx in TsA;injection TsA as<-.
pose proof(Ycun start sys mid mark after target base M B Root New E Addr First Tx Floor)as F1.
destruct(ProofBatch0049.QyI.YcbH start sys mid mark after target M B Root New E Addr First)as(o&bound&src&frontier&Map&Lo&Before&Space&Lim&G&Hp&Slot&Live&Rows).
rewrite Gl,Tx in G;injection G as<-.
change(Yn(Yj second)hp)in H;rewrite Frame in H;change(Yn after hp)in H;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Me:mapped second)by(change(mapped(Yj second));rewrite Frame;exact Map).
assert(Fit:w2n frontier<=w2n hp).
{ set(w:=Build_record_table 16 20 24 32);destruct(Rows w ltac:(unfold w;cbn[tx_rows List.tl List.In];tauto)ltac:(cbv[w record_offset];lia))as(q&u& (_&Fit0&_) &Gap0&End);lia. }
assert(F2:older_words second done_ base).
{ apply(Ycue second done_ base hp src frontier target Me Ts);try assumption;try lia.
all:first[change(Yn(Yj second)hp);rewrite Frame;exact H|change(Yan(Yj second)base 8 src);rewrite Frame;exact Slot|change(YJV(Yj second)frontier src 20 24);rewrite Frame;exact Live]. }
destruct FreshKeep as(_&_&_&K0);destruct F1 as(_&_&_&K1).
rewrite(F2 target Above Below);change(memory(Yj second)target=memory sys target);rewrite Frame;change(memory after target=memory sys target).
rewrite(K1 target Above Below);change(memory(Yj mark)target=memory sys target);rewrite E;exact(K0 target Above Below).
Qed.
End Qaif.
Module Qaig.
Import Qaz QaU Qai.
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
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU QhI QbY Qab Qaz Qat QfS Qa0 Qa9.
Import alignment.
Import QbO Qcx QbX QNt QtT QtV Qbj QAo QyI QBM Qc7 Qaif.
Theorem YdZg input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->exists st last rv target tx log builder,Ya sys(strlit "target")target/\memory st target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya6 st bs pl rows n bo arr tx log builder/\exists result,Yj result=Yj last/\Yd6L sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yd6M input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.QyI.YcbH start sys mid mark after target M(Yaa _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycuf _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
assert(Gs:Ya6 second bs pl rows n bo arr tx log builder)by(change(Ya6(Yj second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd6J second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydh second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h&old&fresh&Hp&Al&FitHeap&TxGap&_&_&Tx&_).
assert(KeepWord:memory st target=memory sys target)by(exact(YdZf start sys mid mark after second st target lower tx h M(Yaa _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(ex_intro _ result(conj Final Cont)))))))))).
Qed.
End Qaig.
Module Qaih.
Import Qas QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qa5.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qac QhI Qan Qag QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import QbO Qcx QhW Qh9 Qc1 Qc7.
Import alignment.
Import Qwo Qkt QaiF Qjp QvK Qa5.
Theorem YdZh input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ya sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(memory(Yj last)target=memory st target);now rewrite Eq.
- assert(MarkG:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd40 en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya6 before bs pl rows n bo arr tx log builder)by(change(Ya6(Yj before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y6U start sys target M(Yaa _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YN _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yaf _ _(proj1 nibble_key_checked)YEb post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&_).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(YkW before done_ target rv(YN _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yj last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(Yj before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept(n2w 88)(w2n bs+80-88)target);[change(memory(Yj en)target=memory st target);now rewrite Entry|left;unfold YbE;right;right;right;right;right;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
End Qaih.
Module QJN.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU Qau.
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
Import QfM Qau Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qac6 Qio Qac7 Qcx Qaz QD1 QbO.
Theorem YdZi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,YbE bs pl rows n log bo arr builder tx base bytes ->YD base bytes a -> (w2n a+8<=w2n buf \/w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);pose proof(Y9m entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
destruct(Yd6Z u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm&Keep).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a(or_introl Region)Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Theorem YdZj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):let buf:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run Low High.
eapply(YdZi s t bs pl rows n bo arr tx log builder ret a M G Buf Lo Floor Run(n2w 88)(w2n bs+80-88)).
- unfold YbE;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
- left;change(w2n a+8<=w2n buf);lia.
Qed.
End QJN.
Module Qaii.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI Qan QgP Qag QbY Qab Qaz Qat Qcd QfS Qa9.
Import alignment.
Import QbO Qcx QbX QtT QtV QAo Q62 QiI QCh Qaig Qaih QJN Qcd.
Theorem YdZk input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target/\memory codefin target=memory sys target/\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup/\ evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target/\ w2n(YE bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya6 lookup bs pl rows n bo arr tx log builder/\Yd6K sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Floor BlockOrder.
destruct(YdZg input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init)as(st&last&rv&target&tx&log&builder&Target&Word&Site&Read&Enough&Addr&KeyEnd&Low&High&G&result&Final&lookup&codefin&cv&CodeAt&Code&Key&Done&Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yd6R input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End)as After.
assert(Gr:Ya6 result bs pl rows n bo arr tx log builder)by(change(Ya6(Yj result)bs pl rows n bo arr tx log builder);rewrite Final;exact After).
pose proof Gr as(hp&old&fresh&Ptr&Al&Hi&Fit&TFit&B&_).
destruct(Memory hp Ptr Hi)as(next&Hn&Span&Ts&Dom&Byte&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(Y1Z start lookup next M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:Ya6 lookup bs pl rows n bo arr tx log builder).
{ apply(Yd3c result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(Ym5 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&Bval&Buf).
rewrite Bn,B in Bval;injection Bval as<-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YdZj lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yj result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(YdZh input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
exact(conj Gl Done).
Qed.
End Qaii.
Module Qaij.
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
Import QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qkf Qdy.
Definition system_fields:=match YbSx with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YPe system_fields.
Import QaI QtN QDt QbN Qzr Qai Qac Qbw.
Theorem YdZl {F}(start last:state 64 F)msg ptr lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yh5 last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->Ya last(strlit "target")ptr ->Yl last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(YeX _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdD _ _ _ _ _ Steps)as Reach.
pose proof(Yas _ _ _ _ Reach)as Order.
pose proof(YNg start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(YnB _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbT9),(proj2 YbT9)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>destruct E as(vs&_&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;pose proof(YI _ _ _ _ B Map)as Mu;destruct(YbSn st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcS0 ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exact(Cell eq_refl).
Qed.
End Qaij.
Module Qaik.
Import QaD QFb Qby Qaz QaU Qai.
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
Import QQ QY Qbw QgW Qhy QbN QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qac QhI Qan Qbw QbY Qd5 Qab Qaz Qat Qcd QfS Qa9.
Import alignment.
Import QbO Qcx QbX QtT QtV QSn QMq QQx QRc QD1 Qcd Qd7 Qba Qaii Qahj Qaij Qd5 QkI.
Theorem YdZm input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists wrapper last msg tx log builder target,Ya sys(strlit "target")target/\memory wrapper target=memory sys target/\Yl wrapper msg 24=Word target/\reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\clock fin=clock last/\ Ya wrapper(strlit "m")msg/\(Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 wrapper bs pl rows n bo arr tx log builder/\exists fence first,Ydg wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YdZk input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(lookup&codefin&cv&target&tx&log&builder&Target&Word&CodeAt&Code&Key&End&Low&High&Group&ready&extlast&Ready&Frame&Ext&Exit&Time).
destruct(Ym5 input ctxt s0 k sys _ lookup D At CodeAt)as(owner&B&Buf).
pose proof Group as(h&old&fresh&_&_&_&_&_&BG&_);rewrite BG in B;injection B as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Yd6b lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
assert(Gr:Ya6 ready bs pl rows n bo arr tx log builder)by(change(Ya6(Yj ready)bs pl rows n bo arr tx log builder);rewrite Frame;exact Fin).
destruct(Yd6U YIB Yml Yh5 ready extlast ret returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&_).
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6Y start wrapper next M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaP _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YcyA input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YKc _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YKc _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite<-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}
destruct(YdXx _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par&Self&Path).
pose proof(Ycu4 sys par(proj1 Ms)Self)as<-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(YnB _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(YdZl start wrapper msg target lower M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0&o0&f0&Ptr0&_&_&BsFit&TxFit&_);unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yj ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y92 ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
exact(YcyF ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage).
Qed.
End Qaik.
Module Qail.
Import QDF QaD Qby Qbg QaH QcZ Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc Qgi QbU QbB QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac QhI Qan QaI QaB QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QbO Qcx Qic QbX QtT QtV Qof QLa Q73 QBu QbU Qqs QbB Qgi Qba Qaik QDF Qxu Qzr.
Theorem YdZn input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->exists en mid frame msg te before returned out tx log builder target,Yl en msg 40=Word(n2w 30000000) /\Ya sys(strlit "target")target/\memory en target=memory sys target/\Yl en msg 104=Word target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq en/\ evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\YhR en msg te/\ (Yaj bs tx/\w2n YG<=w2n bs) /\Ya6 en bs pl rows n bo arr tx log builder/\(exists fence first,Ydg en bs pl rows n bo arr tx log builder msg fence first) /\YgJ en msg bs/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before/\ Ya before(strlit "out")out/\Yj before=Yj returned/\ exists entry,reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk entry/\ reached Ybk entry Ycq en/\evaluate(Ybk,entry)=(Some(panSem.Return(ValWord out)),returned).
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(YdZm input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)as(wrapper&last&msg&tx&log&builder&target&Target&OperandEq&To&Site&Wrap&Exit&Time&Msg&Order&G&fence&first&Warm).
pose proof(Yas _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:Yl wrapper msg 40=Word(n2w 30000000)).
{ refine(proj2(Ybec start wrapper msg(proj1 M)Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(YNg start lower M(Yaa _ _ _ D)U P _ x(or_introl eq_refl)Rx ltac:(lia)). }
destruct(YKb start wrapper msg lower M(Yaa _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Yd2J input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:YhR wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd6h input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
destruct Inputs as(actual&Lower&UpperT&Cell24&Cell32&Cell104&Cell136&ZeroTail).
rewrite To in Cell24;injection Cell24 as<-.
assert(Inputs:YgJ wrapper msg bs)by(exists target;auto 8).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YMU _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya6 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd6f entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:Ydg en bs pl rows n bo arr tx log builder msg fence first)by(exact(YEs entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YgJ en msg bs)by(exact(Y4C entry en msg bs h stop Inputs Prefix(YRW entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Room:w2n msg+176<=w2n h)by(exact(YRW entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
pose proof G0 as(heap&o&f&Heap&_&_&BFit&TFit&_);unfold Yn in H0,Heap;rewrite H0 in Heap;injection Heap as<-.
assert(We:memory en target=memory sys target)by(rewrite(Keep target ltac:(lia));exact OperandEq).
assert(Ce:Yl en msg 104=Word target).
{ unfold Yl;rewrite Keep;[exact Cell104|rewrite Yq;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,tx,log,builder,target;split;[unfold Yl;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]|];split;[exact Target|split;[exact We|split;[exact Ce|split;[exact Lower|split;[exact UpperT|]]]]];split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact Order|split;[exact Good|split;[exists fence,first;exact WarmE|split;[exact ArgsEn|split;[exact I|split;[apply YaS|split;[reflexivity|exists entry;auto]]]]]]]]]]].
Qed.
End Qail.
Module Qaim.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf QbP QzZ QfF QZ QBz QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qab QiB QS8 Qa4.
Theorem YdZo input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start preparation s ->exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yl s rec 16=panSem.Word(n2w 0).
Proof.
intros D start Site.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yd7y start s C Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as(prev&Cur).
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Y5o op z parent prev(n2w 0)msg ret(YN _ _ C _ _ Open)Ev Cur K Arg Run)as(child&rec&Ret&Active&Current&A&B&Kind&Payload).
exists rec;change(FLOOKUP(globals(Yj s))(strlit "cur_cont")=Some(ValWord rec) /\Yl(Yj s)rec 16=panSem.Word(n2w 0));rewrite End;exact(conj Current Kind).
Qed.
End Qaim.
Module Qain.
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
Import QT QN QU Qa1 Qax QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK Qc8 QmZ Qap Qa7.
Import MessageFields Qaa.
Import alignment.
Import QIY QQ Qg5 Qa4 Qc8.
Import QaeW QbD Q1H ProtectedGlobal Qbv Qar.
Import Parameters.
Theorem YdZp {F}(s t:state 64 F)parent kind msg ret:mapped s ->YZ s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YH child/\Yl t child 32=panSem.Word(n2w 0) /\Yad t child.
Proof.
intros Map(h&fp&sp& (Hp&Fp&Sp) &_&_&Floor&Order&Roof&_)Ev Cont K Msg E.
destruct(YaXU s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YdH9 entry u msg fp sp val Map eq_refl Fp Sp Floor Order Roof New)as(child& -> &Fr&Gap&B&L&Cap&Placed).
destruct(YcOA entry u msg(ValWord child)Map eq_refl New)as(ch&Eq&Arena&_);injection Eq as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y2k _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(YaxB v z child parent kind msg ret Cv Arena(YaXS _ _ _ _(Cont:Yrz entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
assert(Gf:FLOOKUP(globals z)(strlit "frame_mem_ptr")=FLOOKUP(globals v)(strlit "frame_mem_ptr")).
{ refine(YbU _ _(YbM _ 4)YaMZ _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child;split;[exact Result|split;[exact Global|split;[exact Fr|]]].
assert(Field:forall i,i<=40 ->memory z(child+n2w i)%w=memory u(child+n2w i)%w).
{ intros i Off;apply Keep;rewrite Yq by(pose proof(w2n_lt sp);lia);lia. }
split;[change(memory z(child+n2w 32)%w=panSem.Word(n2w 0));rewrite Field by lia;exact L|].
change(Yad z child);unfold Yad,load_table in*.
destruct Placed as(f&Low&Floor' &Len&Fit);exists f;split;[rewrite Gf;exact Low|].
rewrite !Field by lia;auto.
Qed.
Theorem YdZq {F}(s t:state 64 F)parent kind msg ret:mapped s ->YZ s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yrz s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YH child/\Yad t child.
Proof.
intros M A E C K Msg Run;destruct(YdZp s t parent kind msg ret M A E C K Msg Run)as(child&R&Ev&Fr&_&Buf).
exists child;auto.
Qed.
End Qain.
Module Qaio.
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
Import QT QN QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QIY.
Import ProtectedGlobal.
Import Parameters.
Import Qaeb.
Definition YdZr {F}(s:state 64 F)child:=exists cur gas,Yl s child 32=panSem.Word cur/\Yl s child 64=panSem.Word gas/\ w2n cur mod 32=0/\ YXp(w2n cur/32)+w2n gas<=200000000.
End Qaio.
Module Qaip.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qac QQ Qah Qaw QbP Qai Qar QzZ QfF QYK QjY QZ QBz QU Qaa QaH QbX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qg5 QaYl QaG Qab QiB Qj1 Qco Qbv QS8 Qaim Qaio Qain QYK QiH Qgm Qa2.
Theorem YdZs input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->exists msg rec gas,memory s(msg+n2w 40)%w=panSem.Word gas/\Yl s child 112=panSem.Word msg/\Yre s child rec/\ Yl s child 32=panSem.Word(n2w 0) /\Yl s child 64=panSem.Word gas/\Yl s child 192=panSem.Word(n2w 0) /\ (w2n gas<=200000000<->YdZr s child) /\ exists n,YBo 1 s=Some n/\ w2n gas+1<=n<=w2n gas+2.
Proof.
intros D start U P At Time Active.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(Yd7y start s C At)as(en&z&msg&ret&Open&Msg&Kind&Arg&Run&End&Clock).
destruct(Ycva start s lower M B U P At Time)as(m&Arg' &Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YY6 en z _ Run)as Tick.
destruct(Y8d start en(lower+1)M B U P Open ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=load_table(memory en)msg 120);pose proof(Ybx en msg 120)as L;destruct(Yl en msg 40)as[g]eqn:G;destruct(Yl en msg 48)as[bank]eqn:Bank.
pose proof(YH7 en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YVJ en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(f&_&Ret&Ef&_&Field&Gas&_).
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YXu en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_&Keep&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as Align;subst f.
destruct(YazG en z parent(n2w 0)msg fp sp len g bank ret Me Empty Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(ch&Rc&_&_&_&Spill).
rewrite Ret in Rc;injection Rc as<-.
assert(Arena:YZ en)by(exists hp,fp,sp;repeat split;assumption).
destruct(YdZp en z parent(n2w 0)msg ret Me Arena Ev Cur Kind Msg Run)as(ch&Rc&_&_&Zero&_);rewrite Ret in Rc;injection Rc as<-.
pose proof(f_equal(@memory _ _)End)as Mem;change(memory s=memory z)in Mem.
assert(Cells:Yl s child 32=panSem.Word(n2w 0) /\Yl s child 64=panSem.Word g/\Yl s child 192=panSem.Word(n2w 0)).
{ unfold Yl in*;rewrite Mem;auto. }
destruct(YdZo input ctxt s0 k s D At)as(rec&Cr&Tag).
assert(HG:globals s=globals z)by exact(f_equal(@globals _ _)End).
assert(E:YF s child)by(unfold YF;now rewrite HG).
exists msg,rec,g;split;[rewrite Mem,Keep;[exact G|rewrite Yq by lia;lia]|split;[unfold Yl in*;now rewrite Mem|split;[exact(conj E(conj Cr Tag))|]]].
destruct Cells as(Z&R&S);split;[exact Z|split;[exact R|split;[exact S|split]]].
- split;[intro Cap;exists(n2w 0),g;exact(conj Z(conj R(conj eq_refl Cap)))|].
intros(cur&fuel&Hz&Hg&_&Cap);rewrite Z in Hz;rewrite R in Hg;injection Hz as<-;injection Hg as<-;exact Cap.
- assert(Ch:spill_chain s child rec[(child,rec)])by(now constructor).
exists(Yhk s[(child,rec)]);split.
+unfold YBo,YcCQ;unfold YF in E;rewrite E,Cr;cbn[ValWord];rewrite(YcCS _ _ _ _ Ch 1 ltac:(reflexivity));cbn[option_map];now rewrite YcCW.
+change(w2n g+1<=Ybw s child 64+Ybw s child 192+1+YgL s child rec+0<=w2n g+2).
unfold Ybw;rewrite R,S;change(w2n(n2w 0:word 64))with 0;unfold YgL;destruct(_&&_)%bool;lia.
Qed.
End Qaip.
Module QYM.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QG2 QHj Qbd QaH.
Definition YdZt(p:prog 64):=match p with If _(DecCall _ _ f[]_)_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Definition YDi:=map strlit["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"].
Definition Y5X:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YDi).
Definition YdZu p:=negb(separated YdZt Y5X p).
Lemma YdZv {F} mark p(sys s t:state 64 F):forallb(YaD mark Y5X)(functions guestAst)=true ->forallb(YaD(fun q=>negb(separated mark Y5X q))(outside_names YDi))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark Y5X q))(outside_names YDi)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark Y5X q=true).
{ intros q u At;pose proof(YaR(fun q=>negb(separated mark Y5X q)) (outside_names YDi)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark Y5X p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZc mark Y5X Closed root sys p s(YUw mark Y5X Closed root sys p s C Safe A Live)Hit C p t(YUw mark Y5X Closed root sys p t C Safe B Live)Hit)).
Qed.
Example preparation_unique_tables:forallb(YaD YdZt Y5X)(functions guestAst)=true/\ forallb(YaD YdZu(outside_names YDi))(functions guestAst)=true/\ excludes_site YdZu(outside_names YDi)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YQe {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation s ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation t ->s=t.
Proof. destruct preparation_unique_tables as(A&B&C);exact(YdZv YdZt preparation sys s t A B C eq_refl). Qed.
Import QiB.
Example prepared_unique_tables:forallb(YaD YbNZ Y5X)(functions guestAst)=true/\ forallb(YaD(fun q=>negb(separated YbNZ Y5X q))(outside_names YDi))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated YbNZ Y5X q))(outside_names YDi)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YdZw {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared t ->s=t.
Proof. destruct prepared_unique_tables as(A&B&C);exact(YdZv YbNZ prepared sys s t A B C eq_refl). Qed.
End QYM.
Module Qaiq.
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
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QbK QiB Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaG Qln QaN5.
Import asm.
Import panLang.
Import Q2D QacP Qap QQ Qln.
Import Qig Qacu.
Definition Y0W j:=j<=272/\ ~List.In j[48;56;80].
Lemma YdZx child msg j:Yer child ->YH child ->w2n msg+176<=scratchStart ->Y0W j -> (forall i,List.In i[104;112;120;168] ->(child+n2w j)%w<>(msg+n2w i)%w) /\ (forall i,List.In i[48;56;80] ->(child+n2w j)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size(Fit&Free);split;intros i In Eq;apply(f_equal w2n)in Eq.
- assert(I:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite !Yq in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in*;lia);pose proof(proj1 Fr);lia.
- assert(I:i<=80)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);apply Free;replace j with i by lia;exact In.
Qed.
Lemma YdZy {F}(en:state 64 F)child msg j:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->Y0W j ->forall initial p,Y5b p=true ->forall s r t,reached YaN en p s ->YnW(child+n2w j)%w initial s ->evaluate(p,s)=(r,t) ->YnW(child+n2w j)%w initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure s t r(YN _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;destruct(YdZx child msg j Cells Fr Size Slot)as(Msg&Frame).
unfold YnW in*;rewrite(Yd8R en s t child msg(child+n2w j)%w _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma YdZz {F}(en s t:state 64 F)child msg rv j:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->Y0W j ->YgY en(child+n2w j)%w ->reached YaN en Ygq s ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->Yl t child j=Yl s child j.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:Yez YaN en(YnW(child+n2w j)%w(Yl s child j))Ygq).
{ refine(YAr _ _ _(YyH _ _)Y5b _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(YdZy en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbrI en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma Yda0 {F}(en s t:state 64 F)child msg j:mapped en ->YF en child ->Yer child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->Y0W j ->reached YaN en YpI s ->evaluate(YpI,s)=(None,t) ->Yl t child j=Yl s child j.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:Yez YaN en(YnW(child+n2w j)%w(Yl s child j))YpI).
{ refine(YAr _ _ _(YyH _ _)Y5b _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(YdZy en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qaiq.
Module Qair.
Import QR2 QaD QaU Qai Qaa.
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
Import QQ QY QgW QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QhI Qan QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qba Qb3 Qhl Qig Qaa Qbr Qm6 QacU QacX Qaca Qch Qap Q2D QMR Qacr Qln QR2 Qacw Qacx QW5 Q2i Qbe Qaiq.
Theorem Yda1 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->List.In j[8;16;232] ->YgY en(child+n2w j)%w ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:Y0W j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold Y0W;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZz en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8X copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8Z input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yda0 en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:YlO en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YJQ owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YVH en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qair.
Module Qais.
Import QaD Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Q77 Q2i Q7f QOm QDF QMR Qcu QFM QoG Qln Qair.
Theorem Yda2 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->List.In j[8;16;232] ->YgY en(child+n2w j)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yda1 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qais.
Module Qait.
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
Import Qa4 ProtectedGlobal.
Import Qab Qap.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal.
Import Parameters.
Import QaH QaM.
Import QZC QZz QcS Qdg ProtectedGlobal Qij.
Lemma Yda3 {F}(en z:state 64 F)v cap:code en=Yi ->YeK cap(globals en) ->evaluate(Ya4,en)=(Some(panSem.Return v),z) ->YeK cap(globals z).
Proof.
intros C Order Run.
assert(Marks:Ybr3 en cap 0)by(intros st sh tail R _;exact(YbrA en st cap _ C Order R eq_refl)).
exact(Ybr6 en cap 0 C Marks(Ya4,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I(N.le_0_l _)Order).
Qed.
Example depth_keeps_frame_floor:call_global_check(strlit "frame_mem_ptr")(enabled(YHB(strlit "frame_mem_ptr")))Ya4=true.
Proof. vm_compute;reflexivity. Qed.
End Qait.
Module Qaiu.
Import Qas QR2 QaD Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI Qan QgP Qag QbY Qab Qat Qcd QfS Qa9 QcH Qau.
Import alignment.
Import QbO.
Import alignment.
Import QDS Qba QO5 Qcd QCh Qbj Qdw Q2i QR2 Qacd Qig QJN Qaih Qacp QbO.
Theorem Yda4 input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ya sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd44 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:YJQ owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold YbE;right;right;right;right;right;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:YaV result bs tx msg fence first owns/\memory result target=memory after target).
{ destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|change(memory(Yj result)target=memory after target);now rewrite Hit].
change(YaV(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd44 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yd7s input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb).
split;[change(YaV(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(Yj result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(reached_trans _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(YdZh input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P(YpP z bs pl rows n bo arr tx log builder msg fence first owns Cover G3)Floor K3 Low ltac:(lia)Read Time Target),(Wz target Obs).
change(memory(Yj m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YJ2 result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(Yj ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(YdZj lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M Root) (YpP lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code ltac:(lia)ltac:(lia)).
pose proof Gr as(h2&_o&_f&_w&H2&_&_&Bf&Tf&Mf&Mt&End&_);unfold Yn in H,H2;rewrite H in H2;injection H2 as<-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(Yj mark)target=memory ex target);now rewrite Entry.
Qed.
End Qaiu.
Module Qaiv.
Import QaD Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QhI Qan Qag QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qhl Qig Qaa Qm6 Qch Qap Ql4 Q77 Q2i Q7f QOm QDF QMR Qcu QFM QoG Qln Qact Qaiu.
Theorem Yda5 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->YgY en(child+n2w 112)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Ya sys(strlit "target")operand ->Yl en msg 104=panSem.Word operand ->Yl ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_&Field104&_);rewrite Field104 in Op;injection Op as<-;rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
pose proof(Yda4 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Targ ltac:(unfold sourceBase in Low;lia)High)as Hold.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yd8Q input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yl(Yj ended)msg 168=panSem.Word(n2w 1) \/memory(Yj ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+change(memory(Yj gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(Yj ex)ptr=memory en ptr);now rewrite Frame,Eq.
+pose proof G as(hp0&o&f&w&_&_&Hi&Bf0&Tf0&Mf0&Top0&Hf&_);change(w2n Yy)with scratchStart in Hi;lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yq in V by(pose proof(w2n_lt hp);lia);lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yq in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qaiv.
Module Qaiw.
Import Qby QaH.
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
Import QZ QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QfF Qgk.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import ProtectedGlobal.
End Qaiw.
Module Qaix.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qad Qaa.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT QaL Qaa.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qbj Qad Qr7 Qbe QaL Qkr.
Import Q0d QaT Qjf.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qhl Qa9 Q3n Qap.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yd73 fee,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(Ydh s t None _ _ Charge)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names).
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YKq(set_locals l(dec_clock s))done_ child rv Ev Call)as(G&Word).
split;[exact Names|split;[change(globals(Yj t)=globals s);now rewrite Fr|intros a A B;change(memory(Yj t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Import QcU QjU QadJ Qfu Qbh Qbv.
Lemma Yda6 {F}(s t:state 64 F)child fee floor a b tab:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->YfF s floor child a b ->evaluate(Yd73 fee,s)=(None,t) ->YfF t floor child a b/\locals t=locals s/\globals t=globals s/\Yan t child 168 tab.
Proof.
intros M Fr Ev(D&Cell) (Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)E.
destruct(returning_delegation_fee s t child fee M Ev E)as(Names&Gl&W).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Keep:forall i,i=168 \/i=176 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
assert(Row:forall r,YaT s floor r ->YaT t floor r).
{ intros r R;apply(Yfc s t floor r R Dom Byte).
pose proof(YdBb s floor r R)as((Base&Width&Wide&Rep) &_).
intros base len addr Seg(Lo&Hi);pose proof(YcE s Yy _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
pose proof(proj1 Fr)as Bound;change(w2n Yy<=w2n child)in Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia. }
split;[|split;[exact Names|split;[exact Gl|split;[now rewrite Dom|unfold Yl;rewrite Keep by auto;exact Cell]]]].
unfold YfF,load_table in*;rewrite !Keep by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Row a Ra)(conj(Row b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qaix.
Module Qaiy.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qr7 Qbe.
Import QaT Qjf.
Definition warm_mark_args:list(exp 64):=[Yhb 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qhl Qa9 Q3n QacQ Qaix Qap.
End Qaiy.
Module Q6X.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QjU Qap Qaa Qbv QcU Qfu Qbh Qa9.
Open Scope N_scope.
Lemma Yda7 {F}(s t:state 64 F)hp child a b:YfF s hp child a b ->YH child ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) -> (forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->YfF t hp child a b.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)(Low&End&_)Dom Byte Old High.
assert(P:forall r,YaT s hp r ->YaT t hp r).
{ intros r R;apply(Yfc s t hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&Hi).
pose proof(YcE s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound);apply Old;lia. }
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply High;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YfF;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra)(conj(P b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Q6X.
Module Qaiz.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qow QOD QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qad Qaa.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab.
Import QaT Qaa.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QF0 Qad Qr7 Qbe QacC QBF.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:code s=Yi ->@YbOI F f ->reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yj t=Yj last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(Yd6j _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&Site&End&Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YCz _ _ _ _ _ _ _ _ _ R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&_&Site&End& ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Import QjU Qap Qbv QacK Q6X Qb2.
Lemma Yda8 {F}(s t:state 64 F)floor hp stop child a b:YfF s floor child a b ->w2n floor<=w2n hp ->YH child ->w2n hp+20<=w2n Yy ->Yd7B s t hp stop ->memaddrs t=memaddrs s ->be t=be s ->YfF t floor child a b.
Proof.
intros Rows Older Fr Room(_&_&W)Dom Byte.
apply(Yda7 s t floor child a b Rows Fr Dom Byte).
- intros addr Low;apply W;left;lia.
- intros addr High;apply W;right;change(w2n hp+20<=scratchStart)in Room;lia.
Qed.
Lemma Yda9 {F}(s t:state 64 F)msg child hp stop:Ybi s child msg ->YH child ->w2n msg+176<=w2n hp ->w2n hp+20<=w2n Yy ->Yd7B s t hp stop ->Ybi t child msg.
Proof.
intros(A&B)(Low&End&_)Msg Room(_&_&W);change(w2n child+280<=2965299200)in End;change(w2n hp+20<=scratchStart)in Room.
assert(C:forall i,i<=176 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i I;unfold load_table;f_equal;apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i I;unfold load_table;f_equal;apply W;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybi;rewrite !C,!M by lia;exact(conj A B).
Qed.
End Qaiz.
Module Qaj0.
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
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import QbK Qaq QiB Qac Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ Qln QaN5 QacF.
Import asm.
Import panLang.
Import Q2D Qdw Qa4 Qac Qap QacY QaEt QaAM Qmx Qai QQ Qa5r Qln QaU.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ygq s ->lower<=clock(snd(evaluate(Ygq,s))) ->w2n addr<scratchStart ->forall initial site args,YJ site(strlit "compute_jumpdests")args ->YcR Ygq s(YnW addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaP _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd7c start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbVY u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y44(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)as(bm&_&Lo&_&_&Keep);unfold YnW in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)Ygq)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QoB Qaiq QaJ QjU Qb2.
Theorem YdaA {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en Ygq s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->Ybi s child msg -> (forall f,f=168 \/f=176 ->YgY en(child+n2w f)%w) ->exists hp,YfF t hp child a b/\Ybi t child msg.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Rt R L Order.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof G as(hp&_&_&_&Ptr&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YdBp s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yez Ygq s(YnW addr(memory s addr))Ygq).
{ refine(YAr _ _ _(YyH addr(memory s addr))Y5b _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y5b in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure u z o(YN _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold YnW in*;rewrite(Yd6y en u z child msg addr _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower addr M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
- intros j J;apply(YdZz en s t child msg rv j Me Ev Cells Fr Link);try assumption.
+change(w2n hp<=scratchStart)in Hi;lia.
+split;[lia|cbn;lia].
+exact(Order j J).
Qed.
End Qaj0.
Module Qaj1.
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
Import QZ QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import Qa4 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QbK QiB Qdx Qbf Qdb Qap Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN QZJ QaQ QaN5 QacF.
Import asm.
Import panLang.
Import Q2D QacP Qdw Qa4 Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->Yez YaN en(YnW addr initial)YpI.
Proof.
intros M Ev Cells V Away Below.
refine(YAr _ _ _(YyH addr initial)Y5b _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y5b in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YyH _ _ _ _(YdJ _(@Yh3 _)p Pure s z o(YN _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold YnW in*;rewrite(Yd6y en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)YpI)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QoB Qaiq QaJ QjU Qb2.
Theorem YdaB {F}(en s t:state 64 F)child bs tx msg fence first owns pl rows n bo arr log builder floor a b:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->reached YaN en YpI s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(YpI,s)=(None,t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->YfF s floor child a b ->Ybi s child msg ->exists hp,YfF t hp child a b/\Ybi t child msg.
Proof.
intros M Ev Cells Fr Link At Reg G Run Rt R L.
pose proof G as(hp&_&_&_&Ptr&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YdBp s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg addr(memory s addr)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
- intros j J;apply(Yda0 en s t child msg j M Ev Cells Fr Link);try assumption.
+change(w2n hp<=scratchStart)in Hi;lia.
+split;[lia|cbn;lia].
Qed.
End Qaj1.
Module Qaj2.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qad Qae.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork Qgk Qab.
Import QaT QaL Qae.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU QF0 Qbj QaZ Qad Qae Qr7 Qbe QacG QaL.
Import QaT Qacv QR2 Qdw Qhl Qa9 QcH Qau QDS QacQ QacG Q0d Qaix QjU Qx5 QcU Qap.
Theorem YdaC {F}(copied last:state 64 F)child tab key bs tx msg fence first owns floor hp account storage:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->YfF copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->Yn copied hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\(exists stop target,w2n floor<=w2n stop/\YfF warmed stop child target storage) /\forall a,YJQ owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root YlD copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YCz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd71 c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YFM,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yl;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yl mid msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:Yn mid hp)by(unfold Yn;rewrite Gl;exact H).
assert(Rm:YfF mid floor child account storage).
{ destruct Rows as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
unfold YfF;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Yh6 copied mid floor account Mem Dom Byte Ra)(conj(Yh6 copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YJ2 copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya5 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd7M mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
destruct(Yda6 mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw&_).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya5 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd7M mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8W paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
destruct(Yda6 mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp&_).
assert(Hp:Yn paid hp)by(unfold Yn;rewrite GpGl;exact Hm).
destruct(YdBj paid warmed child tab key floor hp account storage(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_&stop&target&Span&Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qaj2.
Module Qaj3.
Import QR2 Qaa.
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
Import QaX Qad.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QbY Qab Qat QfS Qa9 Qau.
Import alignment.
Import alignment.
Import Qdw QW5 QR2 Qau Qap Qbv Qb2.
Lemma YdaD {F}(s t:state 64 F)bs tx msg fence first owns child:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YH child -> (forall a,YJQ owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a) ->Ybi s child msg ->Ybi t child msg/\ load_table(memory t)child 168=load_table(memory s)child 168.
Proof.
intros G Region Fr Keep(Ac&St).
pose proof G as(hp&old&fresh&warm&_&_&Lim&_&_&_&MsgEnd&First&_).
destruct Fr as(Scratch&End&_);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off=168 \/off=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off O;unfold load_table;f_equal;apply Keep.
- right;change(w2n Yy)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->load_table(memory t)msg off=load_table(memory s)msg off).
{ intros off Small;unfold load_table;f_equal;apply Keep.
- assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)).
- intro E;apply(f_equal w2n)in E;change(w2n Yy)with scratchStart in Lim;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);lia.
- intro E;apply(f_equal w2n)in E;change(w2n Yy)with scratchStart in Lim;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);lia. }
unfold Ybi;rewrite !C,!M by lia;auto.
Qed.
End Qaj3.
Module Qaj4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qad Qab QaL QU Qau QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QgY QaJ Qhl Qat Qa9 Qy6 Q1u QcU QaD.
Theorem YdaE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->List.In row tx_rows ->Yan s tx(record_offset row)(Yo item) ->Yn s hp ->YaT s hp item ->YMH(Yo item)(array_order(table_arrays_at item))(Yde(table_arrays_at item))key hp(Yaw item) ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Yo target=Yo item/\Yaw target=Yaw item/\YaT t stop target) /\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
destruct(YdF2 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiZ s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)as(stop&target&Hp&Span&Addr&Size&Done&Tables' &Keep).
split;[eapply Ycu;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(YiZ fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yj t)addr=memory(Yj s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End Qaj4.
Module Qaj5.
Import Qdq Qbm.
Import alignment.
Import Qaz.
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
Import Qbm QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa0 Qa9 Qau QbE Qdq QaJ QaD Qbh Qio Qaz Qbe.
Lemma YdaF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yn;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YlZ s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
End Qaj5.
Module Qul.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qa9 QcU Qfu Qaj4.
Definition Ygz {F}(s:state 64 F)(tx buf:word 64):=exists hp item,Yn s hp/\Yan s tx 40(Yo item) /\YaT s hp item/\ Yaw item=52/\ w2n buf+59<=w2n(Yo item).
Lemma Yx2 {F}(s t:state 64 F)tx buf:Ygz s tx buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Ygz t tx buf.
Proof.
intros(hp&item&Ptr& (D&G) &Row&Size&Older)Gl Dom Byte Mem;exists hp,item.
split;[unfold Yn;now rewrite Gl|split;[split;[now rewrite Dom|unfold Yl in*;now rewrite Mem]|]].
exact(conj(Yh6 s t _ _ Mem Dom Byte Row)(conj Size Older)).
Qed.
Lemma YdaG {F}(s t:state 64 F)tx buf:Ygz s tx buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->Ygz t tx buf.
Proof.
intros(hp&item&Ptr& (D&G) &Row&Size&Older)Floor Fit Gl Dom Byte W.
exists hp,item;split;[unfold Yn;now rewrite Gl|split].
- split;[now rewrite Dom|unfold Yl in*;rewrite W;[exact G|right;rewrite Yq by lia;lia]].
- split;[|exact(conj Size Older)].
apply(Yfc s t hp item Row Dom Byte).
pose proof Row as((Base&Width&Stride&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_) &_).
destruct Layout as((F0&N0&O0) &K0&K1&_).
intros b n a[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] [Low Top];apply W;right;unfold Yde in*;nia.
Qed.
End Qul.
Module QRH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE Qbh Qa9 QcU QaD Qaj4 Qul QlN QcF Qs2 QsA Qfu Qbi.
Theorem YdaH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->Yn s hp ->Ybl s hp r ->Yau owns r ->(forall q,YaT s hp q ->Yan s tx 40(Yo q) ->Yau(YV q)r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ygz t tx buf.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size&Low)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Ylk s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YqA s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L&N&End).
rewrite(W tx 72 _ L N End(proj1(YfV _ _)Outside tx 72 O));[exact Cell|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size Low)];apply(YrR t hp stop q(proj1 Span)).
apply(Yfc s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcE s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfV _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdaI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf o row tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->List.In row(owner_rows o) ->record_key_size row=20 ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ygz t tx buf.
Proof.
intros Tables Cache Member Width Slot M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybv _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybv _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&target&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as ->.
assert(It:List.In target((old++fresh)++warm))by(rewrite ListEq;apply in_elt).
destruct(proj1 Group target It)as(Ready&Away).
apply(YdaH s t bs pl rows n bo arr tx log builder msg fence first buf hp target key value ret Tables Cache H Ready Away);try assumption.
intros q Row Qslot.
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh code_row Tx Mem)as(prefix&actual&suffix&Id& ((_&Cell) &Sz&_)).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Id;apply in_elt).
assert(Eq:q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));pose proof(proj2 Qslot)as S;change(Yl s tx 40=Word(Yo actual))in Cell;congruence).
subst q;apply(proj2 Group target actual It Iq);intro Same.
pose proof(Yba s hp hp target actual Ready(proj1(proj1 Group actual Iq))Same)as ->.
change(Yaw actual=52)in Sz;lia.
Qed.
End QRH.
Module Qx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QgY QaJ Qhl Qat QbE Qa9 Qaj4 Qul Qbi QRH.
Lemma Yj5 {F}(s t:state 64 F)tx buf:Yj t=Yj s ->Ygz s tx buf ->Ygz t tx buf.
Proof.
intros E C;exact(Yx2 s t _ _ C(f_equal(@globals 64 F)E) (f_equal(@memaddrs 64 F)E) (f_equal(@be 64 F)E) (f_equal(@memory 64 F)E)).
Qed.
Theorem Y6R {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf row name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->List.In row tx_rows ->record_key_size row=20 ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->Ygz t tx buf.
Proof.
intros G C Member Width M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row)name tx(Yo item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
apply(Yj5 fin t _ _ Exit).
exact(YdaI en fin bs pl rows n bo arr tx log builder msg fence first buf transaction_fields row _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yj5 s en _ _ Entry C)Member Width SlotE Me T K V Body).
Qed.
Import Qbm Qrz.
Theorem YdaJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Ygz s tx buf ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ygz t tx buf.
Proof.
intros G C M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Field:Yl en bs(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
apply(Yj5 fin t _ _ Exit).
exact(YdaI en fin bs pl rows n bo arr tx log builder msg fence first buf block_fields row _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yj5 s en _ _ Entry C)Member eq_refl Field Me T K V Body).
Qed.
End Qx1.
Module Qgo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QgY QaJ Qhl Qat Qa9 Q1u QcU Qaj4 Qul Qx1 Qbm Qrz.
Definition YcB {F}(s:state 64 F)bs:=exists hp item,Yn s hp/\Yan s bs 72(Yo item) /\YaT s hp item/\Yaw item=20.
Lemma Yov {F}(s t:state 64 F)bs:Yj t=Yj s ->YcB s bs ->YcB t bs.
Proof.
intros E(hp&item&H&S&Row&Width);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yan(Yj t)bs 72(Yo item));now rewrite E|exact(conj(YiZ s t _ _ E Row)Width)].
Qed.
Theorem YdaK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->YcB s bs ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\YcB t bs.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size)High Fit M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yo item))by(change(Yl(Yj en)bs 72=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(YdF2 en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaL item hp key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiZ s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Ycu;[exact Exit|exact Rt]|].
apply(Yov fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yj en)(bs+n2w 72)%w=Word(Yo item));rewrite Entry;exact Slot.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qgo.
Module QUw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qad Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat Qa9 QcU Qaj4 Qul Qx1.
Definition Y3C {F}(s:state 64 F)tx:=exists hp item,Yn s hp/\Yan s tx 8(Yo item) /\YaT s hp item/\Yaw item=20.
Lemma Y6S {F}(s t:state 64 F)tx:Yj t=Yj s ->Y3C s tx ->Y3C t tx.
Proof.
intros E(hp&item&H&S&Row&Width);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yan(Yj t)tx 8(Yo item));now rewrite E|exact(conj(YiZ s t _ _ E Row)Width)].
Qed.
Theorem YdaL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->Y3C s tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\Y3C t tx.
Proof.
intros R Tables(hp&item&H&Slot&Row&Width)High Fit M Key Run.
destruct(YdaE s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row ltac:(right;rewrite Width;auto)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QUw.
Module Qec.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panSem.
Import QaD Qbm QZ QlN QUw Qgo QaL Qbi Qab QcF QaJ Qau Qat QaT Qae QbE Qa0 Qfu QcU.
Open Scope N_scope.
Definition Yb0 {F}(s:state 64 F)bs tx:=Y3C s tx/\YcB s bs.
Lemma Yek {F}(s t:state 64 F)bs tx:Yj t=Yj s ->Yb0 s bs tx ->Yb0 t bs tx.
Proof. intros E(A&B);exact(conj(Y6S s t _ E A)(Yov s t _ E B)). Qed.
Lemma YEI {F}(s t:state 64 F)bs tx:Yb0 s bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Yb0 t bs tx.
Proof.
intros(A&B)G D End Mem.
assert(Carry:forall base off,(exists hp r,Yn s hp/\Yan s base off(Yo r) /\YaT s hp r/\Yaw r=20) ->exists hp r,Yn t hp/\Yan t base off(Yo r) /\YaT t hp r/\Yaw r=20).
{ intros base off(hp&r&H& (Dom&Cell) &Row&Size);exists hp,r;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite D|unfold Yl in*;now rewrite Mem]|exact(conj(Yh6 s t _ _ Mem D End Row)Size)]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Theorem YdaM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb0 s bs tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yl t tx 8=Yl s tx 8 ->Yl t bs 72=Yl s bs 72 -> (forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yo q) ->YaT s hp q ->Yau owns q ->forall b n a,YV q b n ->YD b n a ->memory t a=memory s a) ->Yb0 t bs tx.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (A&B)Ptr Next Grow Dom Byte TxC BsC Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Carry:forall base row rs items, (base=bs/\record_offset row=72 \/base=tx/\record_offset row=8) -> (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaU s base)rs items ->List.In row rs -> (exists h q,Yn s h/\Yan s base(record_offset row)(Yo q) /\YaT s h q/\Yaw q=20) ->exists h q,Yn t h/\Yan t base(record_offset row)(Yo q) /\YaT t h q/\Yaw q=20).
{ intros base row rs items Which Side Bind Member(hq&q&P&S&R&Width).
unfold Yn in P;rewrite Ptr in P;injection P as<-.
destruct(Ybv s base rs items row Bind Member)as(pre&actual&post&E& ((_&Fld) &_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite E;apply in_elt).
destruct(proj1 Group actual I)as(Ra&Away).
assert(Eq:q=actual)by(apply(Yba s hp hp q actual(proj1 R)Ra);pose proof(proj2 S);congruence);subst actual.
exists stop,q;split;[exact Next|split].
- destruct S as(D&C);split;[now rewrite Dom|destruct Which as[(-> &Ofs)|(-> &Ofs)];rewrite Ofs in*;congruence].
- split;[apply(YrR t hp stop q Grow);apply(Yfc s t _ _ R Dom Byte);exact(Keep base _ q Which S R Away)|exact Width]. }
split.
- apply(Carry tx(Build_record_table 8 20 24 32)tx_rows fresh);[right;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact A].
- apply(Carry bs YaL(block_rows++[YaL])old);[left;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact B].
Qed.
End Qec.
Module Q8X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qbh Qa9 Qaj4 Qul Qfu Qbi QRH QlN.
Lemma YdaN {F}(s t:state 64 F)hp stop tx buf:Ygz s tx buf ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ygz t tx buf.
Proof.
intros(h&item&H& (D&G) &R&Width&Lo)Ptr New Grow End Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact G|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]].
- split;[|exact(conj Width Lo)];apply(YrR t hp stop item Grow).
apply(Yfc s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base&Wi&Stride&Rep) &_).
destruct(YcE s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Roof);apply Keep;lia.
Qed.
End Q8X.
Module Qaj6.
Import QR2 QaD QaU Qai Qaa.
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
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qac QhI Qan QbY Qab Qat QfS Qa9 QcH Qau.
Import alignment.
Import Qc7.
Import alignment.
Import Qkt Qdw QR2 Qln Qig Qau Q2i Qb2 QBp QjU Qap Qbv QgY Qx5 QadO QadP.
Lemma YdaO {F}(s t dispatch:state 64 F)child msg:YH child ->w2n msg+176<=dimword 64 -> (forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w) -> (forall addr,YlO dispatch msg addr ->memory t addr=memory s addr) ->Ybi s child msg ->Ybi t child msg.
Proof.
intros(Low&End&_)Room Ord W(Ac&St);change(w2n child+280<=2965299200)in End.
assert(C:forall f,f=168 \/f=176 ->load_table(memory t)child f=load_table(memory s)child f).
{ intros f Fld;unfold load_table;f_equal;apply W;right;split;[rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia|exact(Ord _ Fld)]. }
assert(M:forall f,f+8<=176 ->load_table(memory t)msg f=load_table(memory s)msg f).
{ intros f Off;unfold load_table;f_equal;apply W;left;unfold YD;rewrite Yq by lia;lia. }
unfold Ybi;rewrite !C,!M by(auto||lia);auto.
Qed.
Theorem YdaP input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv child floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->YfF st floor child a b ->Ybi st child msg ->YH child ->w2n bs<=w2n(Yo a) ->w2n bs<=w2n(Yo b) ->(forall f,f=168 \/f=176 ->YgY dispatch(child+n2w f)%w) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->exists hp,YfF last hp child a b/\Ybi last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yd7s input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG&Changed).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(LinksT:Ybi last child msg)by(apply(YdaO st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Order Changed Links)).
destruct(YqK _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exists floor;split;[exact(Yi5 st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yi5 st en _ _ _ _ Entry R)as Ren.
pose proof(YoC st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
pose proof(YdBn en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(YGI en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp&Ptr&Al&Hi&Reb).
pose proof(YdBl en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(Yd46 en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YdBW en fin bs tx msg fence first owns child MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(YoC fin before _ _(f_equal(@memory _ _)Next)Lf)as Lw.
pose proof(Yi5 fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YdBn before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(YGI before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next&Hn&An&Roof&Rn).
pose proof Gw as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ EntryD AtW))as End;rewrite Read in End;cbn[snd]in End.
pose proof(YdBm input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(Yi5 done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
End Qaj6.
Module Qaj7.
Import QR2 QaD.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI QbY Qab Qat QfS Qa0 Qa9 QcH Qau.
Import alignment.
Import QeO.
Import alignment.
Import Qdw QR2 Qau Qb2 QBp QjU Qap QgY QadP.
Lemma YdaQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns child floor a b row key name: (forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->mapped s ->YaV s bs tx msg fence first owns ->YH child ->YfF s floor child a b ->Ybi s child msg ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 -> (forall c,YcI key(record_key_size row)c ->exists base len,owns base len/\YD base len c) ->evaluate(Yep(record_offset row)name,s)=(None,t) ->YaV t bs tx msg fence first owns/\Ybi t child msg/\exists hp,YfF t hp child a b.
Proof.
intros Cover M G Fr R Links I K Fit Query Run.
destruct(Yd44 s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G I K Fit Query Run)as(Gt&W).
pose proof(YdBn s bs pl rows n bo arr tx log builder msg fence first owns G Cover)as Runtime.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime R(proj1 Links)(proj2 Links))as(hp&Ptr&Al&Limit&Rh).
split;[exact Gt|split;[exact(YdBW s t bs tx msg fence first owns child G(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr W Links)|]].
exists hp;exact(YdBk s t bs pl rows n bo arr tx log builder msg fence first hp child a b row key name M Runtime Ptr Fr Rh(proj1 Links)(proj2 Links)I K Run).
Qed.
End Qaj7.
Module Qaj8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qad Qab QU Qau.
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
Import QfM Qau Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qac6 Qaz QaD Qba Qdw QR2 Qau.
Definition message_external_word(msg a:word 64):=YD msg 176 a \/w2n Yy<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YJQ owns a/\w2n tx<=w2n a.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&Top&First&_)Reg[Cell|High].
- destruct Cell as(L&E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Import QjU Qx5 QgY QBp QJy Qb2 QadP Qap.
Theorem YdaR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret floor child account storage:let buf:=YE bs in mapped s ->YaV s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YH child ->YfF s floor child account storage ->Ybi s child msg ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,YfF t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd4A s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(YoC s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);let Gentry:=fresh "Gentry" in pose proof(YdBn en bs pl rows n bo arr tx log builder msg fence first owns Ge0 Cover)as Gentry;destruct(YdBt entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycu en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Gentry)(Yi5 en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz&Lz);pose proof(Yd49 entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YdBn u bs pl rows n bo arr tx log builder msg fence first owns Gz0 Cover)as Runtime.
pose proof(Yi5 z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YGI u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h&H&Al&Lim&R).
pose proof(YdBk u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qaj8.
Module Qaj9.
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
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE QDU Qbh.
Theorem YdaS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Ready:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YOh en fin hp item key(n2w 1)ret Ready Ptr Limit Me T Key V Body)as High.
intros a Big;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Qaj9.
Module QajA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat Qa9 Qaj4 Qul.
Theorem YdaT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->Ygz s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(Yep 40 "k",s)=(None,t) ->R t/\Ygz t tx buf.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Older)M Key Run.
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YdaE s t bs pl rows n bo arr tx log builder msg fence first code_row "k" buf item hp Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target].
pose proof Tables as(h&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
split;[exact Hp|split;[|rewrite Addr,Sz;exact(conj Done(conj Size Older))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QajA.
Module Q4V.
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
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qy0 Qac6 Qaz QD1 Qbh Qaj5 QgY Qaj9 QaJ Qul QajA.
Lemma YTt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Data Dom Byte;pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&Rest).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(YXQ s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;exact(f_equal(fun pair=>fst pair a)Data).
Qed.
Theorem YdaU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->R t/\Ygz t tx buf.
Proof.
intros buf R Tables Cache Lo Floor M Buf Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[eapply YTt;eassumption|exact(Yx2 s t _ _ Cache(f_equal snd Data)D B(f_equal fst Data))].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXQ s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ce:Ygz en tx buf)by(apply(Yx2 s en _ _ Cache Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycu en entry);[reflexivity|exact Re]);pose proof(YdaF entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;assert(Centry:Ygz entry tx buf)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl));pose proof(YdaG entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycu z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:Ygz u tx buf)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct(YdaT u mid bs pl rows n bo arr tx log builder msg fence first buf Ru Cu Mu Key Write)as(Rmid&Cmid).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split;[exact(YTt mid t _ _ _ _ _ _ _ _ _ _ _ _ Rmid All D B)|exact(Yx2 mid t _ _ Cmid Gl D B Mem)].
Qed.
End Q4V.
Module QajB.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 QaZ Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QND QEe QcU Q2S Qaaa Qox QpN QuP.
Definition YdaV {F}(s:state 64 F)r:=exists pos frontier live tag root,0<w2n pos/\YsP s r pos frontier live tag[]root.
Theorem YdaW {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yo r in let cap:=Yde a in let size:=Yaw r in Ybl s hp r ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (YaT t hp r/\YdaV t r) \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order) /\YdaV t(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd4v s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YuK in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,Yde,a;lia).
destruct(Yd1b s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qat.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd4w t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split.
+split;[exact(conj Base(conj Width(conj Wide(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
+exists pos,frontier,l,g,rt;exact(conj Pos Link).
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':YuK cnt next[])by(unfold YuK;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=Yde(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd4w t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yl t tab 32=Word hp)in Ks;change(Yl t tab 40=Word ns)in Ns;change(Yl t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split;[split|exists cnt,next,l,g,rt;split;[lia|exact Link]]]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd4h t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
Theorem YdaX {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yo r in let cap:=Yde a in let size:=Yaw r in Ybl s hp r ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qat.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order) /\YdaV t(relocated_row r hp nodes order).
Proof.
intros a tab cap size Ready Pos Row Full Heap Align Limit Region Map T V K Run.
destruct(YdaW s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Align Limit Region Map T V K Run)as[(Same&_)|Grown].
- left;exact Same.
- right;exact Grown.
Qed.
End QajB.
Module QajC.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QcU QuP QhM QpN Qxy QajB.
Definition YdaY {F}(s:state 64 F)(hp:word 64)r key:=let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YdBc tab(array_order a)(Yde a)key hp size \/ (YdaV s r/\YpU tab hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key size).
Lemma YdaZ {F}(t:state 64 F)stop r keys nodes order key:let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in YpU(Yo r)keys(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key(Yaw r) ->w2n keys<=w2n stop ->YaT t stop q ->YdaV t q ->YdaY t stop q key.
Proof.
intros a q(Foot&End&_)Grow((Base&Width&Str&Min&Ak&An&Ao&Roof&pos&next&live&slots&Lay&Rest) &Shape)Fresh.
right;split;[exact Fresh|];split.
- intros addr Word;destruct(Foot addr Word)as(B&H);split;[lia|exact H].
- split;[change(w2n key+Yaw r<=w2n stop);lia|].
exact(Yblt t(Yo q)keys nodes order pos(Yaw q)(table_stride q)(Yde(table_arrays_at q))key Lay Foot End).
Qed.
End QajC.
Module QajD.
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
Import Qae QiF Qaa Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QYL Qhl QwX QEe QcU QIc QuP Q2u Q1P Qxy QajB QajC QsA.
Theorem Ydaa {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdBc tab(array_order a)(Yde a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order) /\YdaY t stop(relocated_row r hp nodes order)key.
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
destruct(YdBd s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(Yde a)key size(Qat.table_stride r)Lay0 End0 Al Relative)as(Sep&Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd4u s t hp r value ret Ready Empty M T V Run)). }
set(cap:=Yde a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- destruct(YdaX s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run)as[Same|(ns&ord&stop&Ptr&Align&Grown&Fresh)].
+left;exact Same.
+destruct(YqA s t hp ret M Heap Al Lim Run)as(_&h&H&_&Span).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
right;exists ns,ord,stop;split;[exact Ptr|split;[exact Align|split;[exact Grown|]]].
exact(YdaZ t stop r hp ns ord key Q(proj1 Span)Grown Fresh).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5Q frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold YuK in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yde in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd5X s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End QajD.
Module QajE.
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
Import QiF Qaa Qad QN QT Qa7 Qap Qbe QgI QAI Qab QDu.
Import Parameters.
Import QgR QwX Qa9.
Import alignment.
Import Qat QgR QYL Qhl QwX QND Q4a Q30 QRn Q55 QAI QaCI QnW QnD QaCc QaaI QaE8 QhM.
Theorem Ydab {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QnD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag[]root ->w2n frontier+2<=cap ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->YEQ s ns bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->YSK tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YsP t r(pos+n2w 1)%w((ni+n2w 1)%w)(Ylh live ni frontier)(YmI tag ni frontier d bits)[](Yrn p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yy)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold YuK in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(Ybd0 s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd0x s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(Ybm0 s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcUW t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold YuK;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End QajE.
Module QajF.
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
Import QiF QN QT Qa7 Qap Qbe QgI QAI Qab QDu.
Import Parameters.
Import Qa9.
Import alignment.
Import Qat QYL Qhl QND Q4a Q30 QRn Q55 QAI QaCI Qhg QnW QnD Qabd QajE QhM Q1P.
Definition Ydac(r:table_instance)(slots:list(word 64))(key:word 64):=let a:=table_arrays_at r in match slots with| []=>YSK(Yo r)(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key(Yaw r) |_::_=>YBZ(Yo r)(array_order a)(Yde a)key(Yaw r)end.
Theorem Ydad {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let i:=Yd5N frontier slots in let ni:=Yd5O frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QnD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->live n ->insertion_parent live tag(Ymz s ns)root d p n ->w2n d<w2n(tag n) ->YEQ s ns bits live tag stored n witness d side ->Ydj s key d=Some side -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored witness)q) ->Ydac r slots key ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->YsP t r(pos+n2w 1)%w(Yd5P frontier slots)(Ylh live ni i)(YmI tag ni i d bits)(tl(tl slots))(Yrn p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(Ydab s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(Yd5M s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End QajF.
Module QajG.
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
Import Parameters.
Import QT QU QN Qax QQ Qjj QiF Qa1 Qt2 Qa7 Qbg Qap Qbe QgI QAI Qe6 QaL QdH Q6R QRn Q55 Q4a Q30 QaBk Q8B QnW QaBh QBn Qab QaCI QaBo QnD Q1P QND QEe Qat Qa9 QOC QQO QaCH QVX QsX Qy1 Q7T Q2m Qeg QajF Q2u Qabf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ydae {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let ord:=array_order a in let cap:=Yde a in let i:=Yd5N frontier slots in let ni:=Yd5O frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->Ydac r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->exists p,YsP t r(pos+n2w 1)%w(Yd5P frontier slots)(Ylh live ni i)(YmI tag ni i d bits)(tl(tl slots))(Yrn p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YNi s ns live tag stored(n2w(size*8)))in Parts;change(YSk s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbbE s t YjD ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 ns T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YEQ s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:YsP u r pos frontier live tag slots root).
{ apply(YMe s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YEQ u ns bits live tag stored n leaf d side)by(change(YEQ(Yj u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Ymz u ns)root d p n)by(change(insertion_parent live tag(Ymz(Yj u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Ydj u key d=Some side)by(change(Ydj(Yj u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Ydj u key q=Ydj u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Ydj(Yj u)key q=Ydj(Yj u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
pose proof(Ydad u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YMe fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
Theorem Ydaf {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->Ydac r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->YlI size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->Yd5U t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcA s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:YsP pre r pos frontier live tag slots root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yd5T pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YMe fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:YsP pre r pos frontier live tag slots root)by(exact(YMe s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Ydae pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p&Post).
exists p,d;apply(YMe fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.
Theorem Ydag {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yo r in let size:=Yaw r in let order:=array_order a in let cap:=Yde a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->YsP s r pos frontier live tag slots root ->Yd5Q frontier slots cap ->Ydac r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->YlI size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd5U t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Yd5W last);[reflexivity|].
apply(Ydaf st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YMe s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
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
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QajG.
Module QajH.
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
Import Qae QiF Qaa Qad QN QT Qa7 Qap Qbe QgI Qab QDu.
Import Parameters.
Import QwX Qa9.
Import alignment.
Import Qat QaJ QYL Qhl QwX QEe QcU QuP Q1P QpN QajB QajG.
Theorem Ydah {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in Ybl s hp r ->YdaV s r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU tab hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (YaT t hp r/\YdaV t r) \/exists nodes order stop,Yn t stop/\aligned 3 stop/\ YaT t stop(relocated_row r hp nodes order) /\YdaV t(relocated_row r hp nodes order).
Proof.
intros a tab size Ready(pos&frontier&live&tag&root&Pos&Row)Heap Al Lim Q M T K V Run.
set(cap:=Yde a).
destruct(classical_dec(w2n frontier=cap))as[Full|Spare].
- exact(YdaW s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5Q frontier[]cap).
{ intros _;unfold YuK in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,Yde in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct Q as(_&KeyBound&SeparatedRanges).
destruct(Ydag s t r pos frontier live tag[]root value key ret Base An Pos Row Room SeparatedRanges ltac:(pose proof(w2n_lt hp);lia)M T V K Width Run)as[Old|(p&d&New)].
+split.
*split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
*do 5 eexists;exact(conj Pos Old).
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split.
*split;[exact(conj Base(conj Width(conj Step(Yd4h t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
*do 5 eexists;exact(conj P New).
Qed.
Theorem Ydai {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yo r in let size:=Yaw r in Ybl s hp r ->YdaV s r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpU tab hp(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order).
Proof.
intros a tab size Ready Fresh Ptr Align Limit Region Map T K V Run.
destruct(Ydah s t hp r key value ret Ready Fresh Ptr Align Limit Region Map T K V Run)as[(Same&_)|(nodes&order&stop&Next&Aligned&Grown&_)].
- left;exact Same.
- right;exists nodes,order,stop;exact(conj Next(conj Aligned Grown)).
Qed.
End QajH.
Module QajI.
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
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal QcU.
Import Qab QMs QaM QKr Qad Qhl QaD QaT Qat Qau QaJ Qa9 QuP Qae2 QlN QMX QEE QsA Qs2.
Theorem Ydaj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> ( (YaT t hp r/\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Yak t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(Ylk s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(YqA s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same&SamePost)|(ns&ord&stop2&Hp2&_&Grown&Post)].
- pose proof(YrR t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(YdEe s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(YdEj s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
Theorem Ydak {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall stop,w2n hp<=w2n stop ->post stop r) -> (YaT t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Yak t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(Ydaj s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret post Tables Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.
End QajI.
Module QajJ.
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
Import QT.
Open Scope N_scope.
Import QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qad Qhl QaD QaT Qat Qau QaJ Qa9 QuP Qae2 QadK Qxy QajD QajC QajH QajI QcU.
Definition Ydal hp r key:=let a:=table_arrays_at r in YdBc(Yo r)(array_order a)(Yde a)key hp(Yaw r).
Definition Ydam {F}(first:bool)(s:state 64 F)hp r key:=if first then Ydal hp r key else YdaY s hp r key.
Definition Ydan {F}(first:bool)(t:state 64 F)stop target key:=if first then YdaY t stop target key else True.
Theorem Ydao {F}(first:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence firstmsg in Yak s bs pl rows n bo arr tx log builder msg fence firstmsg ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ydam first s hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Ydan first t stop target key/\Yo target=Yo r/\Yaw target=Yaw r/\YaT t stop target/\ Yak t bs pl rows n bo arr tx log builder msg fence firstmsg/\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
apply(Ydak s t bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret(fun stop target=>Ydan first t stop target key)Tables Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After&Align&Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+exact(Ydaa s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+assert(Cases:YaT t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh&Q)].
- exact(YdBe s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(Ydai s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns&ord&stop&Hp&Ast&Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.
End QajJ.
Module QajK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qbm QZ QT QU Qaa QaL QQ Qab QaJ Qau Qat QaT Qae QbE Qa0 QcU.
Open Scope N_scope.
Import QlN QcF Qs2 Qbh QsA Qfu.
Import Qgo.
Lemma Ydap {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->YcB s bs ->Yn s hp ->Ybl s hp r ->Yau owns r ->(forall q,YaT s hp q ->Yan s bs 72(Yo q) ->Yau(YV q)r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcB t bs.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Ylk s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YqA s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(YfV _ _)Outside bs 80 O));[exact Cell|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(YrR t hp stop q(proj1 Span)).
apply(Yfc s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcE s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfV _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Ydaq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->YcB s bs ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcB t bs.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(Ydap s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yl s bs 72=Word(Yo actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo(old++pre))(map Yo(post++warm))(Yo r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End QajK.
Module Q4W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeO QZ QT QU QQ QgY Qab QaJ Qat QaT QbE Qa0.
Open Scope N_scope.
Import Qgo QajK.
Theorem Ydar {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->YcB s bs ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->YcB t bs.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row)name tx(Yo item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
apply(Yov fin t _ Exit).
exact(Ydaq en fin bs pl rows n bo arr tx log builder msg fence first row _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yov s en _ Entry C)Member SlotE Me T K V Body).
Qed.
End Q4W.
Module QRs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qbm QZ QT QU Qaa QaL QQ Qab QaJ Qau Qat QaT Qae QbE Qa0 QcU.
Open Scope N_scope.
Import QlN QcF Qs2 QajJ Qbh QsA Qfu.
Definition Y1z {F}(s:state 64 F)bs addr:=exists hp item,Yn s hp/\Yan s bs 72(Yo item) /\YaT s hp item/\Yaw item=20/\Ydal hp item addr.
Lemma YDU {F}(s t:state 64 F)bs addr:Yj t=Yj s ->Y1z s bs addr ->Y1z t bs addr.
Proof.
intros E(hp&item&H&S&Row&Size&Key);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yan(Yj t)bs 72(Yo item));now rewrite E|exact(conj(YiZ s t _ _ E Row)(conj Size Key))].
Qed.
Lemma Ydas hp stop r key:w2n hp<=w2n stop ->Ydal hp r key ->Ydal stop r key.
Proof. intros G[Below|(Above&A&End)];[now left|right;repeat split;try assumption;lia]. Qed.
Lemma Ydat {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->Y1z s bs addr ->Yn s hp ->Ybl s hp r ->Yau owns r ->(forall q,YaT s hp q ->Yan s bs 72(Yo q) ->Yau(YV q)r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y1z t bs addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size&Pos)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Ylk s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YqA s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(YfV _ _)Outside bs 80 O));[exact Cell|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size(Ydas hp stop q addr(proj1 Span)Pos))];apply(YrR t hp stop q(proj1 Span)).
apply(Yfc s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcE s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfV _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Ydau {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Y1z s bs addr ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y1z t bs addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(Ydat s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yl s bs 72=Word(Yo actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo(old++pre))(map Yo(post++warm))(Yo r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End QRs.
Module Q1v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeO Qbm QZ QT QU QQ QgY Qab QaJ Qat QaT Qae QbE Qa0 QcU.
Open Scope N_scope.
Import Qrz QRs Qhl Q1u.
Theorem Ydav {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->Y1z s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yo item))by(change(Yl(Yj en)bs 72=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(YdF3 en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaL item hp key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiZ s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
eapply Ycu;[exact Exit|exact Rt].
Qed.
Theorem Ydaw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Y1z s bs key ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->Y1z t bs key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row)name tx(Yo item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
apply(YDU fin t _ _ Exit).
exact(Ydau en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YDU s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End Q1v.
Module QajL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qad Qab QaL QU Qau QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QgY QaJ Qhl Qat Qa9 QcU QaD QajJ QajC QEe.
Lemma Ydax {F}(s t:state 64 F)hp r key:Yj t=Yj s ->YdaY s hp r key ->YdaY t hp r key.
Proof.
intros E[Rel|((pos&frontier&live&tag&root&Pos&Row) &Q)];[now left|right;split;[|exact Q]].
exists pos,frontier,live,tag,root;split;[exact Pos|exact(YMe s t _ _ _ _ _ _ _(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)Row)].
Qed.
Theorem Yday {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->List.In row tx_rows ->Yan s tx(record_offset row)(Yo item) ->Yn s hp ->YaT s hp item ->Ydam initial s hp item key ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Ydan initial t stop target key/\Yo target=Yo item/\Yaw target=Yaw item/\YaT t stop target) /\ forall base bytes addr,owns base bytes ->YD base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:Ydam initial en hp item key)by(destruct initial;[exact Rel|exact(Ydax s en _ _ _ Entry Rel)]).
destruct(Ydao initial en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiZ s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Post&Addr&Size&Done&Tables' &Keep).
split;[eapply Ycu;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(Ydax fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(YiZ fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yj t)addr=memory(Yj s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End QajL.
Module QRI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat Qa9 QcU Qaj4 Qul Qx1 QUw QajL QajJ.
Definition Ydaz {F}(first:bool)(s:state 64 F)tx key:=exists hp item,Yn s hp/\Yan s tx 8(Yo item) /\YaT s hp item/\Yaw item=20/\Ydam first s hp item key.
Lemma YJS {F}first(s t:state 64 F)tx key:Yj t=Yj s ->Ydaz first s tx key ->Ydaz first t tx key.
Proof.
intros E(hp&item&H&S&R&Size&Pos);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yan(Yj t)tx 8(Yo item));now rewrite E|].
split;[exact(YiZ s t _ _ E R)|split;[exact Size|destruct first;[exact Pos|exact(Ydax s t _ _ _ E Pos)]]].
Qed.
Theorem Ydb0 {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->Ydaz initial s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\(if initial then Ydaz false t tx key else Y3C t tx).
Proof.
intros R Tables(hp&item&H&Slot&Row&Width&Pos)M Key Run.
destruct(Yday initial s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row Pos M Key Run)as(Rt& (stop&target&Hp&Span&Post&Addr&Sz&Done) &Keep).
split;[exact Rt|].
assert(SlotT:Yan t tx 8(Yo target)).
{
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YD;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.
End QRI.
Module QSv.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaD Qbm Qdq QbO Qbh QaJ Qau Qat QaT Qae QbE Qa0 Qad.
Open Scope N_scope.
Lemma Y6y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base&Width&Wide&Rep) &Sep).
destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB&Size&Limit).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
specialize(Sep _ _ b len P Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.
End QSv.
Module QWB.
Import Base.
Import words.
Import panSem.
Import QaD QZ Qbi QaJ QaT Qat Qae QbE Qa0 Qad.
Open Scope N_scope.
Theorem YAZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->exists hp row,Yn s hp/\w2n hp<=w2n Yy/\Yo row=tab/\ YaU s tx spec row/\Ybl s hp row/\ Yau(YS bs pl rows n bo arr tx log builder fence first)row.
Proof.
intros Layout Member Field.
pose proof Layout as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybv s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
exists hp,row;split;[exact Ptr|split;[exact Hi|split;[now symmetry|]]].
exact(conj Binding(proj1 Group row Found)).
Qed.
End QWB.
Module Qkg.
Import Base.
Import panSem.
Import QZ Qaj Qat QaT QcU Qae.
Definition Ygp {F}(s:state 64 F)tx spec:=exists hp row,Yn s hp/\ Yl s tx(record_offset spec)=Word(Yo row) /\YaT s hp row.
Lemma YBQ {F}(s t:state 64 F)tx spec:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ygp s tx spec ->Ygp t tx spec.
Proof.
intros Data Domain Endian(hp&row&Hp&Field&Linked).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Glob.
exists hp,row;split;[unfold Yn;now rewrite Glob|].
split;[unfold Yl in*;now rewrite Mem|exact(Yh6 s t hp row Mem Domain Endian Linked)].
Qed.
End Qkg.
Module QP9.
Import Base.
Import words.
Import panSem.
Import QaD QZ QlN Qaa QcF Qbh QaJ QWB Qau Qat QaT Qae Qkg Qa0 Qfu.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YV2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop base bytes:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->YS bs pl rows n bo arr tx log builder fence first base bytes ->w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->memory t a=memory s a) -> (forall off,off+8<=72 ->Yl t tx off=Yl s tx off) /\ (forall spec,List.In spec tx_rows ->Ygp s tx spec ->Ygp t tx spec).
Proof.
intros Tables Ptr Stop Span Owned Before Domain Byte Keep.
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&_&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply Keep;[|right];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact RecordCell|].
intros spec Member(cap&row&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first spec(Yo row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Yba s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(YrR t hp stop row Span).
apply(Yfc s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents Low Wide b len Seg)as(_&_&Top).
specialize(Apart base bytes b len Owned Seg).
unfold YU in Apart;unfold YD in Cell;apply Keep;lia.
Qed.
End QP9.
Module QdB.
Import Base.
Import words.
Import panSem.
Import QZ Qat Qaz QaT Qa0.
Open Scope N_scope.
Definition Yb7 {F}(s:state 64 F)tx:Prop:=forall spec tab,List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->w2n tx+72<=w2n tab.
Lemma Yic {F}(s t:state 64 F)tx:Yb7 s tx -> (forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)) ->Yb7 t tx.
Proof.
intros Ordered Frame spec tab Member Field.
apply(Ordered spec tab Member);now rewrite<-(Frame spec Member).
Qed.
Lemma Ydb1 {F}(s:state 64 F)bs tx spec selected:Yb7 s tx ->List.In spec tx_rows ->w2n(YE bs)+64<=w2n tx ->Yl s tx(record_offset spec)=Word(Yo selected) ->Yaw selected<=52 ->w2n(YE bs)+Yaw selected+7<=w2n(Yo selected).
Proof.
intros Floor Member Before Field Width.
pose proof(Floor spec _ Member Field);lia.
Qed.
End QdB.
Module Qtt.
Import Base.
Import words.
Import panSem.
Import QaD QZ Qaa QP9 Qec Qbh QaJ Qat QaT Qae Qby QdB Qkg Qa0.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yq1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->table_heap_frame s t hp stop ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec).
Proof.
intros R Layout Indexes Floor Links Frame.
split;[exact(YIP s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Frame)|].
destruct Frame as[Ptr Next Align Span Block Tx Domain Byte Keep].
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
split.
- refine(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Indexes Ptr Next(proj1 Span)Domain Byte _ _ _).
+unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros base off q _ _ Q _ b len a Seg[Lo End].
destruct(proj1 Q)as(Min&Width&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents Min Wide b len Seg)as(_&_&Top).
apply Keep;lia.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YV2 s t bs pl rows n bo arr tx log builder msg fence first hp stop bs 80 Layout Ptr Next(proj1 Span)Own BsTx Domain Byte(fun a Lo _=>Keep a Lo))as(Cells&Rows).
split.
+apply(Yic s t tx Floor);intros spec Member;exact(Cells _(transaction_field_fits spec Member)).
+intros spec Member;exact(Rows spec Member(Links spec Member)).
Qed.
End Qtt.
Module Q44.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT QU Qav Qeh QdI Qaj Qaf Qaq Qaci QJ QN.
Local Definition move_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition Ydb2:=Eval vm_compute in call_closure 5000[](Qeh.callees prologue).
Local Definition Ydb3 f:=existsb(fun k=>bool_decide(f=k))Ydb2.
Local Example prologue_before_move_checked:forallb(YaD move_site Ydb3)(functions guestAst)=true/\ reached_prefix_check move_site Ydb3(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Ydb4 {F}(en caller:state 64 F)site args:code en=Yi ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->Yx caller=Yx en.
Proof.
intros Code Visit Called.
assert(Mark:move_site site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct prologue_before_move_checked as(Closed&Prefix).
refine(reached_prefix_sound move_site Ydb3(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue en(fun s=>Yx s=Yx en) (fun s t Same Prior=>eq_trans Same Prior)_ _ Closed prologue Prefix en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(YdJ _(@Yb3 F 3)p Pure u t outcome(YN _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YN _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yx t=Yx en).
rewrite(Yb3 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.
Definition transfer_arguments:list(exp 64):= [panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")].
Local Definition Ydb5(xs:list(exp 64)):bool:=match xs with| [panLang.Load One(Op asm.Add[Var Local s;Const so]);panLang.Load One(Op asm.Add[Var Local t;Const to]);Var Local v] =>bool_decide(s=strlit "msg")&&bool_decide(so=n2w 16)&&bool_decide(t=strlit "msg")&&bool_decide(to=n2w 32)&&bool_decide(v=strlit "v") |_=>false end.
Local Definition Ydb6(p:prog 64):bool:=match p with Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "move_ether")&&negb(Ydb5 xs) |_=>false end.
Local Example move_operands_checked:forallb(YaD Ydb6 Ydb3)(functions guestAst)=true/\ excludes_site Ydb6 Ydb3 prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydb7 {F}(en s:state 64 F)site args:code en=Yi ->reached prologue en site s ->YJ site(strlit "move_ether")args ->args=transfer_arguments.
Proof.
intros Code Visit Called.
pose proof(YaR _ _(proj1 move_operands_checked)_ _ _ _ Code(proj2 move_operands_checked)Visit)as Valid.
assert(Operands:Ydb5 args=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];cbn[Ydb6]in Valid;rewrite(proj2(bool_decide_spec(strlit "move_ether"=strlit "move_ether"))eq_refl)in Valid;now apply Bool.negb_false_iff in Valid. }
unfold Ydb5 in Operands.
repeat match type of Operands with|context[match ?x with _=>_ end] =>first[is_var x;destruct x;try discriminate Operands|fail 1]end;try discriminate Operands.
cbn[Ydb5]in Operands;repeat rewrite Bool.andb_true_iff in Operands.
destruct Operands as((((A&B)&C)&D)&E).
apply bool_decide_spec in A,B,C,D,E;subst;reflexivity.
Qed.
Import Qam Qbs QcT QbG Qa9u.
Local Definition Ydb8:=match prologue with Seq _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
Local Example prologue_message_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybc(strlit "ev")112)Ydb8).
Proof. reflexivity. Qed.
Local Definition Ydb9(p:prog 64):bool:=match p with Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "move_ether")&&Ydb5 xs|_=>false end.
Local Definition YdbA(p:prog 64):bool:=match p with Seq a b=>Ydb9 a&&negb(Ydb9 b)|_=>false end.
Local Example prologue_move_parent_checked:forallb(Yrq Ydb9(fun _=>false))(functions guestAst)=true/\ forallb(YaD(Yiw Ydb9 YdbA)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yiw Ydb9 YdbA)(fun _=>true)Ydb8=true/\ Ydb9 Ydb8=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example prologue_move_msg_checked:forallb(YaD YdbA Ydb3)(functions guestAst)=true/\ scoped_slot(strlit "msg")YdbA Ydb3 Ydb8=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdbB {F}(en s:state 64 F)site:code en=Yi ->reached Ydb8 en site s ->Ydb9 site=true ->exists p,reached Ydb8 en p s/\YdbA p=true.
Proof.
intros Code Visit Mark.
destruct prologue_move_parent_checked as(Decl&Parents&Root&Off).
destruct(Ygm Ydb9 YdbA(fun _=>false)Decl Parents Ydb8 en s site Code Root Off Visit Mark)as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YdbA]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold YdbA;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Theorem YdbC {F}(en caller:state 64 F)site args msg:code en=Yi ->reached prologue en site caller ->YJ site(strlit "move_ether")args ->eval en(Ybc(strlit "ev")112)=Some(ValWord msg) ->Ya caller(strlit "msg")msg.
Proof.
intros Code Visit Called Value.
pose proof(Ydb7 en caller site args Code Visit Called)as ->.
assert(Mark:move_site site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[->_];reflexivity. }
assert(Exact:Ydb9 site=true).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
destruct prologue_before_move_checked as(Closed&_).
rewrite prologue_message_shape in Visit.
destruct(Ya3 _ _ _ _ Visit)as[(<- &_)|(q&middle&Edge&Within)];[discriminate Mark|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &First)].
{ pose proof(YaR move_site Ydb3 Closed panLang.Skip en site caller Code eq_refl Within)as NotMove.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya3 _ _ _ _ Within)as[(<- &_)|(p&entry&Bind&After)];[discriminate Mark|].
inversion Bind;subst.
match goal with Eq:eval en(Ybc _ _)=Some _|- _=>rewrite Value in Eq;injection Eq as<- end.
assert(Entry:code(set_var(strlit "msg")(ValWord msg)en)=Yi)by exact Code.
destruct(YdbB _ caller site Entry After Exact)as(p0&AtParent&Parent).
unfold Ya.
rewrite(YbRJ(strlit "msg")YdbA Ydb3(proj1 prologue_move_msg_checked)Ydb8(proj2 prologue_move_msg_checked)_ caller p0 Entry AtParent Parent).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Q44.
Module QajM.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qab QJ QN.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation YqM:= (Yh guestFn_get_account).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Example read_declarations:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(YqM,One)) /\ FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yi.
End QajM.
Module QEa.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT Qaj QJ Qbh QaJ Qae.
Open Scope N_scope.
Theorem YxO {F}(en enter:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yx enter=Yx en ->memaddrs enter=memaddrs en ->be enter=be en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yak enter bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte Tables.
assert(G:globals enter=globals en)by exact(f_equal snd Data).
assert(Mem:memory enter=memory en)by exact(f_equal fst Data).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Hi&_).
refine(YXQ en enter bs pl rows n bo arr tx log builder msg fence first hp hp Tables Ptr _ Al(conj(N.le_refl _)Hi)_ _ Domain Byte _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;now rewrite Mem.
Qed.
End QEa.
Module QajN.
Import Base.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qav Qbk QQ Qac Qaj Qaf Qaq Qaci QJ QbK QY.
Section FramedPrefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.
Theorem YdbD mark allow leaf callee p s target t: (forall q,leaf q=true ->Yez root start P q) -> (forall q f args,callee f=true ->YJ q f args ->YcR root start P q f args) ->forallb(YaD mark allow)(functions guestAst)=true ->reached_prefix_check mark allow leaf callee p=true ->reached root start p s ->P s ->reached p s target t ->mark target=true ->P t.
Proof.
intros Leaves Calls Closed Prefix Path Before Within Mark.
set(Lift:=fun y:state 64 F=>exists x,P x/\memaddrs x=memaddrs start/\ be x=be start/\Yx y=Yx x).
assert(Same:forall u v,Yx v=Yx u ->Lift u ->Lift v).
{ intros u v Data(x&Px&Mem&Byte&Eq);exists x;exact(conj Px(conj Mem(conj Byte(eq_trans Data Eq)))). }
assert(AtMapped:forall q u,reached root start q u ->memaddrs u=memaddrs start).
{ intros q u At;rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity. }
assert(Supply:forall q u,reached root start q u ->Lift u ->P u).
{ intros q u At(x&Px&Mem&Byte&Data).
exact(transfer x u Data(eq_trans(AtMapped q u At)(eq_sym Mem)) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Px). }
assert(Ready:forall q u,reached root start q u ->P u ->Lift u).
{ intros q u At Pu;exists u.
exact(conj Pu(conj(AtMapped q u At)(conj(reached_byte_order _ _ _ _ At)eq_refl))). }
assert(Returned:forall q(entry v:state 64 F)r,mapped entry ->be entry=be start ->P v ->evaluate(q,entry)=(r,v) ->Lift v).
{ intros q entry v r Me B Pv Run.
pose proof(YI _ _ _ _ Run Me)as Mv.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
exists v;split;[exact Pv|split;[rewrite(proj2 Mv),(proj2 mapped_start);reflexivity|]].
exact(conj(eq_trans Byte B)eq_refl). }
apply(Supply target t(reached_trans _ _ _ _ _ _ Path Within)).
refine(reached_prefix_sound mark allow leaf callee root start Lift Same _ _ Closed p Prefix s target t(YN _ _(proj1 mapped_start)_ _ Path)Path(Ready p s Path Before)Within Mark).
- intros q Ok u r v At Earlier Run End.
assert(Pv:P v)by exact(Leaves q Ok u r v At(Supply q u At Earlier)Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned q u v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
- intros q f args Ok Here u body ls rt r v At Earlier Entry Run End.
assert(Pv:P v)by exact(Calls q f args Ok Here u body ls rt r v At(Supply q u At Earlier)Entry Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned body(set_locals ls(dec_clock u))v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
Qed.
End FramedPrefix.
End QajN.
Module Q2T.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QT Qav QajN QQ Qeh Qaj Qaf Qaq Qaci QJ QbK QN.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition YdbE(p:prog 64):bool:=match p with DecCall k One f[Var Local addr]_=>bool_decide(k=strlit "r")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "recipient") |_=>false end.
Definition YdbF(p:prog 64):bool:=match p with Call(Some(None,None))f[Var Local addr;Var Local account]=>bool_decide(f=strlit "modify_state_commit")&&bool_decide(addr=strlit "sender")&&bool_decide(account=strlit "s") |_=>false end.
Definition YQc(p:prog 64):bool:=YdbF p||YdbE p.
Definition YdbG(p:prog 64):bool:=match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb") |_=>false end.
Definition transfer_writer f:=bool_decide(f=strlit "get_account")||bool_decide(f=strlit "acct_copy")||bool_decide(f=strlit "modify_state_commit").
Local Definition YdbH:=Eval vm_compute in call_closure 5000[](Qeh.callees move_body).
Local Definition YdbI f:=existsb(fun k=>bool_decide(k=f))YdbH.
Local Definition YdbJ:=arithmetic_reader 10.
Local Definition YdbK p:=arithmetic_read_only YdbJ p||YdbG p.
Local Definition YdbL f:=YdbJ f||transfer_writer f.
Local Example recipient_prefix_checked:forallb(YaD YQc YdbI)(functions guestAst)=true/\ reached_prefix_check YQc YdbI YdbK YdbL move_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Yi evaluate.
Theorem YdbM {F}(en caller:state 64 F)site(R:state 64 F->Prop):mapped en ->R en -> (forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) -> (forall p,YdbG p=true ->Yez move_body en R p) -> (forall p f args,transfer_writer f=true ->YJ p f args ->YcR move_body en R p f args) ->reached move_body en site caller ->YQc site=true ->R caller.
Proof.
intros Map Init Same Store Call Visit Mark.
destruct recipient_prefix_checked as(Closed&Prefix).
refine(YdbD move_body en R Same Map YQc YdbI YdbK YdbL move_body en site caller _ _ Closed Prefix(reached_root _ _)Init Visit Mark).
- intros p Checked;unfold YdbK in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Store p Write)].
intros s r t At Prior Run Flow.
pose proof(YN _ _(proj1 Map)_ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(YdJ YdbJ(@Yb3 F 10)p Read s t r Code Run)Domain Byte Prior).
- intros p f args Checked Here;unfold YdbL in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Call p f args Write Here)].
intros s body ls rt r t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YN _ _(proj1 Map)_ _ At)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(arithmetic_reader 10 f=true)in Read.
pose proof(@Yb3 F 10 f Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)as Data.
change(Yx t=Yx s)in Data.
change(memaddrs t=memaddrs s)in Domain;change(be t=be s)in Byte.
exact(Same s t Data Domain Byte Prior).
Qed.
End Q2T.
Module QRz.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QhB QQm Qlc QaI Qci Qf7 Qav QJ QcW Qbs Qmo Qaw Qah QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdbN {F}(s t:state 64 F)observe p:mapped s ->base_addr s=n2w sourceBase ->forallb(YaD observe Qlc.writer_family)(functions guestAst)=true ->forallb(YaD observe Ykd)(functions guestAst)=true ->observe QG.entry_call=false ->observe(Seq YgO Ypq)=false ->excludes_site observe Ykd YgO=true ->observe p=true ->reached QG.entry_call s p t ->YgZ t.
Proof.
intros Map Base Writers Init Entry Main FirstInit Check At.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(body&en&First&Tail)];[congruence|].
inversion First;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Lookup&_);unfold lookup_code in Lookup;rewrite(proj1 Map),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p t)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(body&en&Edge&Within)];[congruence|].
inversion Edge;subst.
- pose proof(YaR observe Ykd Init YgO(set_locals ls(dec_clock s))p t(proj1 Map)FirstInit Within)as No.
congruence.
- lazymatch goal with Boot:evaluate(YgO,?st)=(None,?ready)|-_=>pose proof(Yzy st ready Map Base Boot)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Boot)as(_&_&_&_&BaseReady&_);assert(H:YgZ ready)by exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))));assert(Code:code ready=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Boot)(proj1 Map));assert(B:base_addr ready=n2w sourceBase)by exact(eq_trans BaseReady Base);assert(Rel:YXK Ypq ready 0)by(apply(Yb2p Ypq ready Code post_init_marks);intros lower Sites k sh tail u Visit Low;exact(YbLe Ypq ready lower Code B Sites H post_init_heap_frame _ u Visit eq_refl Low));exact(Ybdm Ypq ready 0 Code B Rel observe Writers H post_init_heap_frame p t Within Check(N.le_0_l _))end.
Qed.
Local Definition allocation_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Local Example allocation_writers_closed:forallb(YaD allocation_mark Qlc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example allocation_init_closed:forallb(YaD allocation_mark Ykd)(functions guestAst)=true/\ excludes_site allocation_mark Ykd YgO=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Transparent Yi.
Theorem YdbO input ctxt initial k key sh args tail s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(DecCall key sh(strlit "alloc")args tail)s ->YgZ s.
Proof.
intros Decls Visit.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
exact(YdbN start s allocation_mark(DecCall key sh(strlit "alloc")args tail)Map(Qaw.Yaa _ _ _ Decls)allocation_writers_closed(proj1 allocation_init_closed)eq_refl eq_refl(proj2 allocation_init_closed)eq_refl Visit).
Qed.
End QRz.
Module QajO.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qix QaB Qbt QRz Qci Qad QU QT QN QJ Qaq QG Qax.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition YdbP:=Yh guestFn_acct_copy.
Local Definition YdbQ:=Seq(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b"))).
Local Example account_copy_alloc:YdbP=DecCall(strlit "b")One(strlit "alloc")[Const(n2w 56)]YdbQ.
Proof. reflexivity. Qed.
Local Example account_copy_decl:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(YdbP,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YdbR {F}(s t:state 64 F)ret a:code s=Yi ->YgZ s ->scratchStart<=w2n a ->evaluate(YdbP,s)=(Some(panSem.Return ret),t) ->exists base,ret=ValWord base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Code(hp&Ptr&_&Upper&_)Above Run.
rewrite account_copy_alloc in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&value&z&finish&Args&Lookup&Alloc&Tail& ->).
injection Args as<-.
rewrite Code in Lookup.
destruct(Yed _ _ _ _ _ _ _ _ Yey Lookup)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(Yd8(set_locals ls(dec_clock s))z(n2w 56)value Code Narg Alloc)as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-.
specialize(Room Upper).
change(w2n hp+56<=w2n(Yac hp(n2w 56)))in Room.
change(w2n(Yac hp(n2w 56))<=scratchStart)in Fit.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YaG(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b")))en finish ret eq_refl Tail)as(u&Write&Return).
assert(Ce:code en=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Code).
assert(Destination:Ya en(strlit "b")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Qix.copy_call_range en u(Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56))hp 56 Ce Destination eq_refl ltac:(vm_compute;reflexivity)ltac:(unfold scratchStart in Fit;change(dimword 64)with 18446744073709551616;lia)Write)as(Lu&Keep).
assert(Returned:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Destination).
rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return;rewrite Returned in Return.
destruct(_<=?_)in Return;[injection Return as<- <-|discriminate Return].
exists hp;split;[reflexivity|split;[lia|]].
change(memory u a=memory s a);rewrite Keep by(right;lia).
change(memory z a=memory s a);rewrite Same;reflexivity.
Qed.
Theorem YdbS input ctxt initial k site s args body ls rt ret t a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site s ->YJ site(strlit "acct_copy")args ->code s=Yi ->QJ.entry_call s(strlit "acct_copy")args body ls rt ->scratchStart<=w2n a ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists base,ret=ValWord base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Decls Visit Called Code Entry Above Run.
pose proof Entry as(vs&Values&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code,account_copy_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(CallEdge:child_run site s YdbP(set_locals ls(dec_clock s))).
{ destruct site;cbn[YJ]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit CallEdge)as Actual.
rewrite account_copy_alloc in Actual.
pose proof(YdbO input ctxt initial k(strlit "b")One[Const(n2w 56)]YdbQ(set_locals ls(dec_clock s))Decls Actual)as Heap.
exact(YdbR(set_locals ls(dec_clock s))t ret a Code Heap Above Run).
Qed.
Import lemmas.
Import list.
Import Qbj QdT Qaa Qab.
Definition YdbT key:prog 64:=Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")).
Theorem YdbU {F}(s t:state 64 F)key hp v a:Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->w2n hp+56<=scratchStart ->scratchStart<=w2n a ->evaluate(YdbT key,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Above Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybj s key hp(n2w 8)Ptr). }
assert(Narrow:w2n hp+56<dimword 64).
{ unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Offset:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YMV _(Var Local(strlit "nb"))s t None dst 32 Address ltac:(lia)Width Run)as(_&Keep).
apply Keep;right;lia.
Qed.
Definition Y7f key:prog 64:=panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key].
Theorem YdbV input ctxt initial k key s t a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(Y7f key)s ->code s=Yi ->scratchStart<=w2n a ->evaluate(Y7f key,s)=(None,t) ->exists base,Ya t key base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Decls Visit Code Above Run.
destruct(Ydh s t(Some key)(strlit "acct_copy")[Var Local key]Run)as(body&ls&rt&value&out&Entry&Body&Frame&Bind).
destruct(YdbS input ctxt initial k(Y7f key)s[Var Local key]body ls rt value out a Decls Visit(conj eq_refl eq_refl)Code Entry Above Body)as(base& -> &Fit&Keep).
exists base;split.
- unfold Ya;rewrite Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|change(memory(Yj t)a=memory s a);rewrite Frame;exact Keep].
Qed.
End QajO.
Module QajP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qagp QRy QT QU Qaa QQ QdT Qab QJ Qbj QN Qae Qby Qak Qad.
Open Scope N_scope.
Local Example copy_decl:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YdbW {F}(s t:state 64 F)key hp:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->let next:=Yac hp(n2w 56)in Ya t key hp/\w2n hp+56<=w2n next/\globals t=globals s|+(strlit "heap_ptr",ValWord next) /\table_heap_frame s t hp next/\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Ptr Align Limit Run next.
destruct(Ydh s t(Some key)(strlit "acct_copy")[Var Local key]Run)as(body&ls&rt&value&out& (vs&Args&Lookup&Tick) &Body&Frame&Bind).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)copy_decl Lookup)as ->.
destruct(Y9k(set_locals ls(dec_clock s))out hp value Map Ptr Limit Body)as(-> &Span&G&Keep).
change(w2n hp+56<=w2n next<=w2n Yy)in Span.
assert(NextAlign:aligned 3 next).
{ apply aligned_iff in Align;apply aligned_iff.
change(w2n hp mod 8=0)in Align.
unfold next;change 56 with(8*7);rewrite YcQf by(try exact Align;change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Gout:globals t=globals s|+(strlit "heap_ptr",ValWord next)).
{ change(globals(Yj t)=globals s|+(strlit "heap_ptr",ValWord next));rewrite Frame;exact G. }
split.
- unfold Ya;rewrite Bind;cbn[YFM];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact(proj1 Span)|split;[exact Gout|]].
split;[|intros a High;change(memory(Yj t)a=memory s a);rewrite Frame;apply Keep;right;change(w2n Yy<=w2n a)in High;lia].
constructor.
+exact Ptr.
+unfold Yn;rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+exact NextAlign.
+lia.
+rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+exact Domain.
+exact Byte.
+intros a End;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Keep a(or_introl End)).
Qed.
Theorem YdbX {F}(s t:state 64 F)key hp:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->let next:=Yac hp(n2w 56)in Ya t key hp/\w2n hp+56<=w2n next/\table_heap_frame s t hp next.
Proof.
intros Map Ptr Al Hi Run;destruct(YdbW s t key hp Map Ptr Al Hi Run)as(A&B&_&Fr&_);auto.
Qed.
Theorem YdbY {F}(s t:state 64 F)key hp v:Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybj s key hp(n2w 8)Ptr). }
assert(Offset:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YMV _(Var Local(strlit "nb"))s t None dst 32 Address ltac:(lia)Width Run)as(G&Keep).
split;[exact G|intros a End;apply Keep;left;lia].
Qed.
End QajP.
Module QajQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qav Qbs QbN Qeh QJ QN.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition YdbZ:prog 64:=Store(Op asm.Add[Var Local(strlit "s");Const(n2w 8)])(Var Local(strlit "nb")).
Definition Ydba:prog 64:=panLang.Call(Some(Some(Local,strlit "s"),None))(strlit "acct_copy")[Var Local(strlit "s")].
Local Definition quad:=Comb[One;One;One;One].
Local Definition Ydbb:list(exp 64):= [panLang.Load quad(Op asm.Add[Var Local(strlit "s");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition sender_check:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0))) (Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition Ydbc:=match move_body with DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq _ tail)))))=>tail|_=>panLang.Skip end.
Local Definition store_tail:=Seq YdbZ Ydbc.
Local Definition Ydbd:=DecCall(strlit "nb")quad(strlit "u256_sub")Ydbb store_tail.
Definition Ydbe:=Seq Ydba Ydbd.
Local Definition Ydbf:=Seq sender_check Ydbe.
Local Definition Ydbg:=DecCall(strlit "lt")One(strlit "u256_lt")Ydbb Ydbf.
Local Example transfer_store_shape:move_body=DecCall(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]Ydbg.
Proof. reflexivity. Qed.
Definition Ydbh(p:prog 64):bool:=match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb") |_=>false end.
Local Definition Ydbi:=Eval vm_compute in call_closure 5000[](map strlit["get_account";"u256_lt";"acct_copy";"u256_sub";"modify_state_commit";
"u256_add"]).
Local Definition prefix_call f:=existsb(fun k=>bool_decide(k=f))Ydbi.
Local Example store_exclusion:forallb(YaD Ydbh prefix_call)(functions guestAst)=true/\ excludes_site Ydbh prefix_call Ydbc=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma Ydbj {F} key sh f args tail(en st:state 64 F)p:code en=Yi ->prefix_call f=true ->Ydbh(DecCall key sh f args tail)=false ->reached(DecCall key sh f args tail)en p st ->Ydbh p=true ->exists body ls rt v mid,QJ.entry_call en f args body ls rt/\ evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return v),mid) /\shape_of v=sh/\ child_run(DecCall key sh f args tail)en tail(set_var key v(set_locals(locals en)mid)) /\ reached tail(set_var key v(set_locals(locals en)mid))p st.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _(proj1 store_exclusion)_ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaR _ _(proj1 store_exclusion)body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No.
congruence.
- do 5 eexists;repeat first[eassumption|reflexivity|split].
Qed.
Local Lemma Ydbk {F} first tail(en st:state 64 F)p:code en=Yi ->Ydbh(Seq first tail)=false ->excludes_site Ydbh prefix_call first=true ->reached(Seq first tail)en p st ->Ydbh p=true ->exists u,evaluate(first,en)=(None,u) /\reached tail u p st.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaR _ _(proj1 store_exclusion)_ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.
Local Lemma Ydbl {F}(en st:state 64 F)p:code en=Yi ->reached store_tail en p st ->Ydbh p=true ->p=YdbZ/\st=en.
Proof.
intros Code Visit Mark.
destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)].
- assert(Off:Ydbh store_tail=false)by reflexivity;congruence.
- inversion Step;subst.
+destruct(Ya3 _ _ _ _ Rest)as[(<- & <-)|(? & ? &Edge&_)];[auto|inversion Edge].
+pose proof(YaR _ _(proj1 store_exclusion)Ydbc entered _ _(YfE _ _ _ _ Code Step)(proj2 store_exclusion)Rest)as No.
exfalso;congruence.
Qed.
Theorem Ydbm {F}(en st:state 64 F)p:code en=Yi ->reached move_body en p st ->Ydbh p=true ->exists pre copied body ls rt value fin,reached move_body en Ydbe pre/\ evaluate(Ydba,pre)=(None,copied) /\ QJ.entry_call copied(strlit "u256_sub")Ydbb body ls rt/\ evaluate(body,set_locals ls(dec_clock copied))=(Some(panSem.Return value),fin) /\ shape_of value=quad/\p=YdbZ/\ st=set_var(strlit "nb")value(set_locals(locals copied)fin).
Proof.
intros Code Visit Mark;rewrite transfer_store_shape in Visit.
destruct(Ydbj(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]Ydbg en st p Code eq_refl eq_refl Visit Mark)as(g&gl&gt&account&r1&A1&Get&_&S1&V1).
lazymatch type of V1 with reached _ ?s _ _=>set(b1:=s)in*end.
assert(C1:code b1=Yi)by exact(YfE _ _ _ _ Code S1).
destruct(Ydbj(strlit "lt")One(strlit "u256_lt")Ydbb Ydbf b1 st p C1 eq_refl eq_refl V1 Mark)as(ltb&ltl&ltt&flag&r2&A2&Less&_&S2&V2).
lazymatch type of V2 with reached _ ?s _ _=>set(b2:=s)in*end.
assert(C2:code b2=Yi)by exact(YfE _ _ _ _ C1 S2).
destruct(Ydbk sender_check Ydbe b2 st p C2 eq_refl eq_refl V2 Mark)as(pre&Check&Tail).
assert(Cpre:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C2).
destruct(Ydbk Ydba Ydbd pre st p Cpre eq_refl eq_refl Tail Mark)as(copied&Copy&Sub).
assert(Ccopied:code copied=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cpre).
destruct(Ydbj(strlit "nb")quad(strlit "u256_sub")Ydbb store_tail copied st p Ccopied eq_refl eq_refl Sub Mark)as(body&ls&rt&value&fin&Entry&Run&Shape&S3&V3).
lazymatch type of V3 with reached _ ?s _ _=>set(b3:=s)in*end.
assert(C3:code b3=Yi)by exact(YfE _ _ _ _ Ccopied S3).
destruct(Ydbl b3 st p C3 V3 Mark)as(Place&State).
exists pre,copied,body,ls,rt,value,fin;split.
- rewrite transfer_store_shape.
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)S1)S2) (seq_right_run _ _ _ _ Check)).
- repeat first[assumption|split].
Qed.
End QajQ.
Module QajR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QajO Qbf QT QU Qav QajN Qbo QQ Qeh Qac Qaj Qaf Qaq Qaci QJ QbK Q2T QN Qae Qby QajP QajQ Qad.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Definition Ydbn(p:prog 64):=match p with Seq(panLang.Call _ f _) (DecCall _ _ g _ _)=>bool_decide(f=strlit "acct_copy")&&bool_decide(g=strlit "u256_sub") |_=>false end.
Local Definition callees:=Eval vm_compute in call_closure 5000[](Qeh.callees move_body).
Local Definition called f:=existsb(fun k=>bool_decide(k=f))callees.
Local Definition is_get f:=bool_decide(f=strlit "get_account").
Local Definition Ydbo f:=arithmetic_reader 10 f||is_get f.
Local Definition Ydbp p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example before_copy_checked:forallb(YaD Ydbn called)(functions guestAst)=true/\ reached_prefix_check Ydbn called Ydbp Ydbo move_body=true/\ Ydbn Ydbe=true/\arithmetic_reader 10(strlit "u256_sub")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Theorem Ydbq {F}(en pre:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) -> (forall p args,YJ p(strlit "get_account")args ->YcR move_body en R p(strlit "get_account")args) ->reached move_body en Ydbe pre ->R pre.
Proof.
intros Map Ready Same Read At.
destruct before_copy_checked as(Closed&Check&Mark&_).
refine(YdbD move_body en R Same Map Ydbn called Ydbp Ydbo move_body en Ydbe pre _ _ Closed Check(reached_root _ _)Ready At Mark).
- intros p Good s r t Visit Tables Run _.
change(arithmetic_read_only(arithmetic_reader 10)p=true)in Good.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(YdJ _(@Yb3 F 10)p Good s t r Code Run)Domain Byte Tables).
- intros p f args Good Here;apply orb_true_iff in Good as[Pure|Get].
+intros s body ls rt r t Visit Tables(vs&Args&Lookup&Tick)Run _.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(@Yb3 F 10 f Pure vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Domain Byte Tables).
+unfold is_get in Get;apply bool_decide_spec in Get;subst f;exact(Read p args Here).
Qed.
Theorem Ydbr {F}(en s t:state 64 F)p outcome:mapped en -> (forall pre,reached move_body en Ydbe pre ->exists hp,Yn pre hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) ->YdbG p=true ->reached move_body en p s ->evaluate(p,s)=(outcome,t) ->YaX outcome ->exists pre hp,reached move_body en Ydbe pre/\ globals t=globals pre|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))) /\(forall a,scratchStart<=w2n a ->memory t a=memory pre a) /\table_heap_frame pre t hp(Yac hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow.
change(Ydbh p=true)in Mark.
destruct(Ydbm en s p(proj1 Map)Site Mark)as(pre&copied&body&ls&rt&value&finish&Entry&Copy&Arg&Sub&Shape& -> &Eq).
destruct(Heap pre Entry)as(hp&Ptr&Align&Hi).
pose proof(path_mapped _ _ _ _ Map Entry)as Mp.
destruct(YdbW pre copied(strlit "s")hp Mp Ptr Align Hi Copy)as(Bound&Fit&Gcopy&Frame&CopyHigh).
destruct Frame as[_ Next Al Span Block Tx Dom Byte Older].
destruct Arg as(vs&Expr&Lookup&Tick).
pose proof(evaluate_code_invariant _ _ _ _ Copy)as Code;rewrite(proj1 Mp)in Code;rewrite Code in Lookup.
pose proof(@Yb3 F 10(strlit "u256_sub")(proj2(proj2(proj2 before_copy_checked)))vs body ls rt Lookup(set_locals ls(dec_clock copied))finish _ Code Sub)as Pure.
assert(Ps:Ya s(strlit "s")hp).
{ unfold Ya in*;rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Vs:FLOOKUP(locals s)(strlit "nb")=Some value).
{ rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Normal:outcome=None).
{ unfold YdbZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[addr]| |]|]in Run;try solve[injection Run as<- _;contradiction].
destruct(eval s _)as[v|]in Run;[|injection Run as<- _;contradiction].
destruct(mem_stores addr(flatten v)(memaddrs s)(memory s))in Run;injection Run as<- _;[reflexivity|contradiction]. }
subst outcome.
destruct(YdbY s t(strlit "s")hp value Ps Vs Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)Run)as(Names&Stable).
assert(G:globals t=globals copied).
{ rewrite Names,Eq;exact(f_equal snd Pure). }
destruct(evaluate_invariants _ _ _ _ Sub)as(Dsub&_&Bsub&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dput&_&Bput&_).
exists pre,hp;split;[exact Entry|split;[exact(eq_trans G Gcopy)|split;[|constructor]]].
- intros a High;rewrite(YdbU s t(strlit "s")hp value a Ps Vs Shape ltac:(change(w2n hp+56<=w2n Yy);lia)High Run),Eq.
change(memory finish a=memory pre a);rewrite(f_equal fst Pure:memory finish=memory copied);exact(CopyHigh a High).
- exact Ptr.
- unfold Yn in*;now rewrite G.
- exact Al.
- exact Span.
- now rewrite G.
- now rewrite G.
- rewrite Dput,Eq;change(memaddrs finish=memaddrs pre);rewrite Dsub;exact Dom.
- rewrite Bput,Eq;change(be finish=be pre);rewrite Bsub;exact Byte.
- intros a End;rewrite Stable by exact End.
rewrite Eq;change(memory finish a=memory pre a).
rewrite(f_equal fst Pure:memory finish=memory copied);exact(Older a End).
Qed.
Theorem Ydbs {F}(en s t:state 64 F)p outcome:mapped en -> (forall pre,reached move_body en Ydbe pre ->exists hp,Yn pre hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) ->YdbG p=true ->reached move_body en p s ->evaluate(p,s)=(outcome,t) ->YaX outcome ->exists pre hp,reached move_body en Ydbe pre/\ table_heap_frame pre t hp(Yac hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow;destruct(Ydbr en s t p outcome Map Heap Mark Site Run Flow)as(pre&hp&Entry&_&_&Frame).
exists pre,hp;auto.
Qed.
End QajR.
Module Qc5.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT Qtt QQ QEa Qec Qaj Qaq QJ QbK Q2T QaJ QajR QaT Qae QdB Qkg Qa0 QajQ Qad.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition Ybu {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yak s bs pl rows n bo arr tx log builder msg fence first/\ Yb0 s bs tx/\Yb7 s tx/\ forall spec,List.In spec tx_rows ->Ygp s tx spec.
Lemma Yd0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte(Tables&Reads&Floor&Links).
split.
- exact(YxO s t bs pl rows n bo arr tx log builder msg fence first Data Domain Byte Tables).
- split.
+exact(YEI s t bs tx Reads(f_equal snd Data)Domain Byte(f_equal fst Data)).
+split.
*apply(Yic s t tx Floor);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YBQ s t tx spec Data Domain Byte(Links spec Member)).
Qed.
Theorem Ydbt {F}(en:state 64 F)p bs pl rows n bo arr tx log builder msg fence first:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en -> (forall q args,YJ q(strlit "get_account")args ->YcR move_body en R q(strlit "get_account")args) ->YdbG p=true ->Yez move_body en R p.
Proof.
intros R Map Ready Read Mark s outcome t Site _ Run Flow.
pose proof(fun pre At=>Ydbq en pre R Map Ready(fun s t=>Yd0 s t bs pl rows n bo arr tx log builder msg fence first)Read At)as Before.
assert(Heap:forall pre,reached move_body en Ydbe pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy).
{ intros pre At;destruct(proj1(Before pre At))as(hp&old&fresh&warm&Ptr&Align&Bound&_).
exists hp;auto. }
destruct(Ydbs en s t p outcome Map Heap Mark Site Run Flow)as(pre&hp&Entry&Frame).
destruct(Before pre Entry)as(Tables&Indexes&Floor&Links).
exact(Yq1 pre t bs pl rows n bo arr tx log builder msg fence first hp _ Tables Indexes Floor Links Frame).
Qed.
End Qc5.
Module QajS.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaD QZ QlN Qaa QbO Qec QcF QSv Qbh QaJ QWB Qau Qc5 Qat QaT Qae QdB Qa0 Qfu Qad.
Open Scope N_scope.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Ydbu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Ybu s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(Tables&Indexes&Floor&Links)Ptr Stop Align Span BG TG Domain Byte Keep.
split;[exact(Y6y s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span BG TG Domain Byte Keep)|].
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
assert(Segments:forall row,Ybl s hp row ->Yau(YS bs pl rows n bo arr tx log builder fence first)row ->forall b len a,YV row b len ->YD b len a ->memory t a=memory s a).
{ intros row(Base&Width&Wide&Contents)Sep b len a Seg[Low End].
destruct(YcE s hp _ _ _ _ Contents Base Wide b len Seg)as(FloorB&Size&Limit).
specialize(Sep _ _ b len Gap Seg);unfold YU in Sep.
change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia. }
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Indexes Ptr Stop(proj1 Span)Domain Byte(Cells 8 ltac:(lia))_ _).
+unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros base off q _ _ Ready Apart;exact(Segments q(proj1 Ready)Apart).
- split.
+apply(Yic s t tx Floor);intros spec Member;exact(Cells _(field_fit spec Member)).
+intros spec Member;destruct(Links spec Member)as(h&q&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YAZ s bs pl rows n bo arr tx log builder msg fence first spec(Yo q)Tables Member Slot)as(h&actual&Hp&_&Addr&_&Ready&Apart).
assert(Eq:actual=q)by(exact(Yba s h hp actual q Ready(proj1 Linked)Addr));subst actual.
exists stop,q;split;[exact Stop|split;[rewrite Cells by(exact(field_fit spec Member));exact Slot|]].
apply(YrR t hp stop q(proj1 Span)).
exact(Yfc s t hp q Linked Domain Byte(Segments q(proj1 Linked)Apart)).
Qed.
End QajS.
Module QQ6.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc7 Qci Qag Qaw Qan Qah Qex QajS QhB QQ Qc1 Qai Qaf Qaq QJ Qcw QSv QaJ Qc5 QG Qae QhX QmK QhW Qad Qh9.
Open Scope N_scope.
Theorem YyS input ctxt initial k en last lower(bs hp nib:word 64)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Yn en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n Yy ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->exists next,Yn last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ memaddrs last=memaddrs en/\be last=be en/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Ptr Al(Room&Hi)Sponge Nib Below Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as Base.
pose proof(YN _ _(proj1 Map)_ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(YkW en last a ret Code);[|exact Run].
exact(initialized_witness_word input ctxt initial k en last hp nib a lower ret D At Ptr Hi Fit Nib ltac:(lia)ltac:(lia)Earlier Saved Run Low). }
destruct(Yie after_block_read en last(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Init:YgZ en).
{ exists hp;split;[exact Ptr|unfold Yt2].
assert(Source:sourceBase<=w2n YG)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(YxZ QG.entry_call start 0(proj1 Map)Base(Yxd start Map Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Init)as(other&PtrAfter&_&_&Align).
unfold Yn in H;rewrite H in PtrAfter;injection PtrAfter as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Globals:Y6N en last).
{ intros g Member.
pose proof witness_withdrawal_globals as Checks;rewrite forallb_forall in Checks.
specialize(Checks g Member);apply andb_true_iff in Checks as(Closed&Scope).
exact(Yao _ _ Closed(_,en)Code Scope _ _ Run). }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[|split;[|exact(conj Domain(conj Byte Old))]]]]].
all:apply Globals;unfold Yys;cbn[List.map List.In];tauto.
Qed.
Theorem YWi input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Yak en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Yak last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Tables Sponge Nib Below Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Hi&BsFit&TxFit&Fence&Msg&First&_).
destruct(YyS input ctxt initial k en last lower bs hp nib ret D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)as(next&Stop&Align&Span&Block&Tx&Domain&Byte&Cells).
exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Block Tx Domain Byte Cells).
Qed.
Import Qau.
Theorem Ydbv input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Ybu last bs pl rows n bo arr tx log builder msg fence first/\ forall a,YD msg 176 a ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Al&Hi&BsFit&TxFit&Fence&Msg&First&_).
destruct(YyS input ctxt initial k en last lower bs hp nib ret D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)as(next&Stop&Align&Span&Block&Tx&Domain&Byte&Cells).
split.
- exact(Ydbu en last bs pl rows n bo arr tx log builder msg fence first hp next Live Ptr Stop Align Span Block Tx Domain Byte Cells).
- intros a Cell;unfold YD in Cell;apply Cells;lia.
Qed.
Theorem Ydbw input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Ybu last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
exact(proj1(Ydbv input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret D At Earlier Saved Low Live Sponge Nib Below Run)).
Qed.
End QQ6.
Module QajT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE Qbh Qa9 QcU QaD Qaj4 Qul QlN QcF Qs2 QsA Qfu Qbi Qgo Qbm QUw.
Lemma Ydbx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->Y3C s tx ->Yn s hp ->Ybl s hp r ->Yau owns r ->(forall q,YaT s hp q ->Yan s tx 8(Yo q) ->Yau(YV q)r) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y3C t tx.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Ylk s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YqA s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L&N&End).
rewrite(W tx 72 _ L N End(proj1(YfV _ _)Outside tx 72 O));[exact Cell|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(YrR t hp stop q(proj1 Span)).
apply(Yfc s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcE s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfV _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Ydby {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Y3C s tx ->Yl s bs 72=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y3C t tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Mem:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Mem)as(pre&r&post&Eo& ((_&Cell) &_));change(Yl s bs 72=Word(Yo r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(Ydbx s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
destruct(Ybv s tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(p&actual&z&Ef& ((_&Cell) &_)).
assert(In:List.In actual fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yl s tx 8=Word(Yo actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=pre++r::(post++fresh++warm))by(rewrite Eo;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh++warm))(Yo r)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto.
Qed.
End QajT.
Module QajU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QgY QaJ Qhl Qat QbE Qa9 Qaj4 Qul Qbi Qgo Qbm QUw QajT.
Theorem Ydbz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Y3C s tx ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Y3C t tx.
Proof.
intros G C M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaL).
assert(Member:List.In row(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Field:Yl en bs(record_offset row)=Word(Yo item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
apply(Y6S fin t tx Exit).
exact(Ydby en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Y6S s en tx Entry C)Field Me T K V Body).
Qed.
End QajU.
Module QajV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 Qhl Qat Qbh Qa9 Qaj4 Qul Qfu Qbi QRH QlN.
Lemma Ydc0 {F}(s t:state 64 F)hp stop(bs:word 64)tx buf:Ygz s tx buf ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->w2n bs<=w2n buf ->w2n bs<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ygz t tx buf.
Proof.
intros(h&item&H& (D&G) &R&Width&Lo)Ptr New Grow End Bbuf Btx Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact G| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[|exact(conj Width Lo)];apply(YrR t hp stop item Grow).
apply(Yfc s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base&Wi&Stride&Rep) &_).
destruct(YcE s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Roof).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Layout&_);destruct Layout as((F0&N0&O0) &K0&K1&_).
apply Keep;[destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]|];lia.
Qed.
End QajV.
Module QajW.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qio Qaz QD1 QbO QaJ Qhl Qat Qbh Qa9 QaD Qaj4 Qul Qbi QRI QUw Qgo Qec Qau.
Theorem Ydc1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YE bs in Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb0 s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->Yb0 t bs tx.
Proof.
intros buf Tables Idx Lo End G D B W.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&Rest).
apply(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Idx H);try assumption.
- unfold Yn;now rewrite G.
- lia.
- unfold Yl;apply W;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply W;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
assert(Key:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
Theorem Ydc2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb0 s bs tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yb0 t bs tx.
Proof.
intros Tables Idx H Ptr Grow D B W.
pose proof Tables as(h&old&fresh&warm&Eq&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&Rest).
unfold Yn in Eq;rewrite H in Eq;injection Eq as<-.
apply(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Ptr Grow D B).
- unfold Yl;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(FloorB&Size&Roof).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbE;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
Qed.
End QajW.
Module QajX.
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
Import QQ QY QgW QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QhI Qan Qcw Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import QhX QmK QhB Qaq Qci Qex Qcw QhW Qh9 Qc7 QmA.
Import alignment.
Import QSv QaJ Qul QajV Qec QajW.
Theorem Ydc3 input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yak en bs pl rows n bo arr tx log builder msg fence first ->Yb0 en bs tx ->Ygz en tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yak last bs pl rows n bo arr tx log builder msg fence first/\Ygz last tx buf/\Yb0 last bs tx.
Proof.
intros D start Sys Site U P G Idx Cache Bbuf Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ycvk input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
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
split.
- apply(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold Yys;cbn[List.map List.In];tauto.
- split;[exact(Ydc0 en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(Ydc2 en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
Qed.
End QajX.
Module QajY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qrz.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QgY QaJ Qhl Qat Qa9 Q1u QcU Qaj4 Qul Qx1 Qbm Qrz QRs QUw Qgo QRI.
Theorem Ydc4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->Y1z s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\YcB t bs.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yo item))by(change(Yl(Yj en)bs 72=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(YdF3 en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaL item hp key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiZ s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Ycu;[exact Exit|exact Rt]|].
apply(Yov fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yj en)(bs+n2w 72)%w=Word(Yo item));rewrite Entry;exact Slot.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Ydc5 {F}initial(s:state 64 F)tx key:Ydaz initial s tx key ->Y3C s tx.
Proof. intros(h&q&H&S&R&Sz&_);exists h,q;auto 7. Qed.
Lemma Ydc6 {F}(s:state 64 F)bs key:Y1z s bs key ->YcB s bs.
Proof. intros(h&q&H&S&R&Sz&_);exists h,q;auto 7. Qed.
End QajY.
Module QajZ.
Import QaU Qai.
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
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import Qc7.
Import alignment.
Import Qkt QaJ Qx1 Qul QgY QUw Qec QajU QajX QRs QajY.
Theorem Ydc7 input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R st ->Y3C st tx ->Y1z st bs target ->Ygz st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last/\Ygz last tx buf/\Yb0 last bs tx.
Proof.
intros D start Sys Site U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycu;[exact Eq|exact Tables]|exact(conj(Yj5 st last _ _ Eq Cache)(Yek st last _ _ Eq(conj Acc(Ydc6 st bs target Block))))].
- pose proof(Ycu st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Ydc4 en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YDU st en bs target Entry Block)Me Key Mark)as(Rf&Bf).
pose proof(Ydbz en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y6S st en tx Entry Acc)Me Mark)as Af.
pose proof(YdaJ en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(Yj5 st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Ydc3 input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycu fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(Yek fin before _ _ Next(conj Af Bf))(Yj5 fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycu;[exact Exit|exact Rw]|exact(conj(Yj5 done_ last _ _ Exit Cw)(Yek done_ last _ _ Exit Iw))].
Qed.
End QajZ.
Module Qaja.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaL QU Qau Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE Qbh Qa9 QaD Qaj4 Qul QcF Qs2 QsA Qbi Qbm QRI QUw Qgo Qec.
Theorem Ydc8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb0 s bs tx ->Yl s tx 40=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yb0 t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh code_row Tx Mem)as(pre&r&post&Ef& ((_&Cell) &Size&_)).
change(Yl s tx 40=Word(Yo r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YqA s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ylk s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfV _ _)Away base len Own));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
apply(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaU s base)rs items ->List.In rw rs ->Yan s base(record_offset rw)(Yo q) ->List.In q((old++fresh)++warm) /\Yaw q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybv s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Yba s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\Yaw q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaL _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yo r<>Yo q)by(intro Eq;pose proof(Yba s hp hp r q Ready(proj1 Row)Eq)as ->;change(Yaw q=52)in Size;lia).
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfV _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End Qaja.
Module Qajb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QgY QaJ Qhl Qat QbE Qa9 Qaj4 Qul Qbi QRI QUw Qgo Qec Qaja.
Lemma Ydc9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yb0 s bs tx ->mapped s ->Ya s(strlit "k")key ->evaluate(Yep 40 "k",s)=(None,t) ->Yb0 t bs tx.
Proof.
intros G I M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh code_row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Field:Yl en tx 40=Word(Yo item))by(change(Yl(Yj en)tx 40=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
apply(Yek fin t bs tx Exit).
exact(Ydc8 en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yek s en _ _ Entry I)Field Me T K V Body).
Qed.
End Qajb.
Module Qajc.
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
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qy0 Qac6 Qaz QD1 Qbh Qaj5 QgY Qaj9 QaJ Qajb Qec QajW.
Theorem YdcA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->Yb0 s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yb0 t bs tx.
Proof.
intros buf R Tables Idx Lo Floor M Buf Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YEI s t _ _ Idx(f_equal snd Data)D B(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXQ s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ie:Yb0 en bs tx)by(apply(YEI s en _ _ Idx Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycu en entry);[reflexivity|exact Re]);pose proof(YdaF entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;pose proof(Ydc1 entry z bs pl rows n bo arr tx log builder msg fence first Rentry(Yek en entry _ _ eq_refl Ie)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Iz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycu z u);[unfold u;reflexivity|exact Rz]).
pose proof(Ydc9 u mid bs pl rows n bo arr tx log builder msg fence first buf Ru(Yek z u _ _ eq_refl Iz)Mu Key Write)as Iend.
apply(YEI mid t _ _ Iend Gl);[rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))| |exact Mem].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)).
Qed.
End Qajc.
Module Qajd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW Qhy QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdf Qac QhI QgP Qag QbY Qab Qaz Qat Qcd QfS Qa9.
Import alignment.
Import QeO.
Import alignment.
Import Qba Qcd QCh Qacd Qap QaJ Qbh Qaz Q8X Q4V Qx1 Qul QgY Qec QajW Qajc.
Theorem YdcB input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let buf:=YE bs in R ex ->Ygz ex tx buf ->Yaj bs tx ->Ya ex(strlit "addr")target -> (forall mark after result rv,Yj mark=Yj ex ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->Ygz after tx buf ->reached(Yh guestFn_ext_code_of)ex(Yoe(Yh guestFn_get_account_optional))after ->evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->R result/\Ygz result tx buf/\Yb0 result bs tx) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Ygz ef tx buf/\Yb0 ef bs tx.
Proof.
intros D start Sys Site R buf Tables C Order Key Prefix Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7u _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:R mark)by(eapply Ycu;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
pose proof(Y6R mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
destruct(Prefix mark after result rv Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y1Z start lookup next M(Yaa _ _ _ D)Root Hn)as An.
destruct(Ym5 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:R lookup)by(eapply(YXQ result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(YdaN result lookup hp next tx buf Cr H Hn(proj1 Span)ltac:(lia)Dom Byte Old)as Ck.
destruct(YdaU lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ck(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as(Rf&Cf).
pose proof(Ydc2 result lookup bs pl rows n bo arr tx log builder msg fence first hp next Rr Ir H Hn(proj1 Span)Dom Byte(fun a _=>Old a))as Ik.
pose proof(YdcA lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ik(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as Ifin.
split;[eapply Ycu;[exact Exit|exact Rf]|exact(conj(Yj5 codefin ef _ _ Exit Cf)(Yek codefin ef _ _ Exit Ifin))].
Qed.
End Qajd.
Module Qaje.
Import QaU Qai.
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
Import QQ QY QgW Qhy QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import Qc7.
Import alignment.
Import Qkt QaJ Qgo Qx1 Qul QgY QUw Qec QajU QajX.
Theorem YdcC input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R st ->Yb0 st bs tx ->Ygz st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last/\Ygz last tx buf/\Yb0 last bs tx.
Proof.
intros D start Sys Site U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YqK _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycu;[exact Eq|exact Tables]|exact(conj(Yj5 st last _ _ Eq Cache)(Yek st last _ _ Eq Idx))].
- pose proof(Ycu st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(YdaK en fin bs pl rows n bo arr tx log builder msg fence first target v Re(Yov st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf&Bf).
pose proof(Ydbz en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y6S st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(YdaJ en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(Yj5 st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Ydc3 input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycu fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(Yek fin before _ _ Next(conj Af Bf))(Yj5 fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycu;[exact Exit|exact Rw]|exact(conj(Yj5 done_ last _ _ Exit Cw)(Yek done_ last _ _ Exit Iw))].
Qed.
End Qaje.
Module Qajf.
Import Qai.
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
Import QQ QY QgW Qhy QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qbj Qap QaJ Qaz Qx1 Qul QgY QUw QO5 Qgo Q4W Qec Qaje Qajd.
Theorem YdcD input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let buf:=YE bs in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->R ex ->YcB ex bs ->Y3C ex tx ->Ygz ex tx buf ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Ygz ef tx buf/\Yb0 ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
apply(YdcB input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(YdaL mark after bs pl rows n bo arr tx log builder msg fence first target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y6S ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Ydar mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Yov ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycu;[exact Hit|exact Ra]|exact(conj(Yj5 after result _ _ Hit Ca)(Yek after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdaL m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y6S after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y6R m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydar m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Yov after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YdcC input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycu;[exact Final|exact Rf]|exact(conj(Yj5 last result _ _ Final Cf)(Yek last result _ _ Final Ifin))].
Qed.
End Qajf.
Module Qajg.
Import Qai.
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
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qbj Qap QaJ Qaz Qx1 Qul QgY QO5 QRs Q1v QRI QajZ Qec QajY Qajd.
Theorem YdcE input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let buf:=YE bs in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->R ex ->Y1z ex bs target ->Ydaz true ex tx target ->Ygz ex tx buf ->Yaj bs tx ->Ya ex(strlit "addr")target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Ygz ef tx buf/\Yb0 ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
apply(YdcB input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Ydb0 true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJS true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(Ydaw mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YDU ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycu;[exact Hit|exact Ra]|exact(conj(Yj5 after result _ _ Hit Ca)(Yek after result _ _ Hit(conj(Ydc5 false after tx target Aa)(Ydc6 after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydb0 false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJS false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y6R m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydaw m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YDU after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydc7 input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycu;[exact Final|exact Rf]|exact(conj(Yj5 last result _ _ Final Cf)(Yek last result _ _ Final Ifin))].
Qed.
End Qajg.
Module Qf8.
Import Qai.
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
Import Qaj QgW Qhy QaX QG Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaj QhI Qan QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qba Qap QaJ Qaz Qul QRs QRI Qec Qajf Qajg Q4V.
Definition Yd5 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yak s bs pl rows n bo arr tx log builder msg fence first/\ Ygz s tx(YE bs) /\Yb0 s bs tx.
Definition Yet {F}(s:state 64 F)bs tx(addr:word 64):= (w2n Yy<=w2n addr/\w2n addr+20<=dimword 64) \/(Ydaz true s tx addr/\Y1z s bs addr).
Lemma YiX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yd5 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&C&I)G D B;split;[eapply YTt;eassumption|].
split;[eapply Yx2;[exact C|exact(f_equal snd G)|exact D|exact B|exact(f_equal fst G)]|exact(YEI s t _ _ I(f_equal snd G)D B(f_equal fst G))].
Qed.
Theorem YdcF input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Yd5 ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Site U P Time Floor(R&C&A&B)Order Key[(High&Fit)|(Ap&Bp)]Run.
- exact(YdcD input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R B A C Order Key High Fit Run).
- exact(YdcE input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R Bp Ap C Order Key Run).
Qed.
End Qf8.
Module Qajh.
Import Qaa.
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
Import QaT QaL Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap Qf8 QajJ QcU Q8X QajW Qfu Qbh.
Theorem YdcG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp addr:Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Yet s bs tx addr ->Yn s hp ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yd5 t bs pl rows n bo arr tx log builder msg fence first/\Yet t bs tx addr.
Proof.
intros(R&Cache&Idx)Key Ptr G Dom Byte Keep.
pose proof R as(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Pt:Yn t hp)by(unfold Yn;now rewrite G).
split.
- split;[apply(YXQ s t bs pl rows n bo arr tx log builder msg fence first hp hp R Ptr Pt Al(conj(N.le_refl _)Lim));try assumption;now rewrite G|].
split;[exact(YdaN s t hp hp tx _ Cache Ptr Pt(N.le_refl _)ltac:(lia)Dom Byte Keep)|exact(Ydc2 s t bs pl rows n bo arr tx log builder msg fence first hp hp R Idx Ptr Pt(N.le_refl _)Dom Byte(fun a _=>Keep a))].
- destruct Key as[High|(A&B)];[now left|right].
assert(Carry:forall base off,w2n base+off+8<=w2n hp -> (exists h item,Yn s h/\Yan s base off(Yo item) /\YaT s h item/\Yaw item=20/\Ydal h item addr) ->exists h item,Yn t h/\Yan t base off(Yo item) /\YaT t h item/\Yaw item=20/\Ydal h item addr).
{ intros base off End(h&item&P& (D&Cell) &Row&Size&Pos);unfold Yn in P;rewrite Ptr in P;injection P as<-.
exists hp,item;split;[exact Pt|split;[split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[apply(Yfc s t _ _ Row Dom Byte)|exact(conj Size Pos)].
intros b len a Seg[_ Top];pose proof Row as((Base&Wi&Str&Rep) &_).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&EndB);apply Keep;lia. }
exact(conj(Carry tx 8 ltac:(lia)A)(Carry bs 72 ltac:(lia)B)).
Qed.
End Qajh.
Module Qaji.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE QsA.
Theorem YdcH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->forall k,List.In k Yx7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
intros k InK;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals(Yj s))k);rewrite Exit,<-Entry.
exact(proj1(YqA en fin hp ret Me Ptr Al Limit Body)k InK).
Qed.
End Qaji.
Module Q6t.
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
Import QQ QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import QeO.
Import alignment.
Import Qap QaJ QUw QRI.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:= (Y3C s tx/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/Ydaz initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yj t=Yj s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A&Hi&Fit)|H];[left;exact(conj(Y6S s t tx E A)(conj Hi Fit))|right;exact(YJS phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A&Hi&Fit)|H]M Key Run.
- destruct(YdaL s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(Ydb0 phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End Q6t.
Module Qajj.
Import Qai.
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
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QhI Qan QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QeO.
Import alignment.
Import Qba Qbj Qap Qaz Qx1 Qul QgY QUw QO5 Qgo Q4W QRs Q1v QRI QajZ Qec QajY Qf8.
Local Opaque guestAst Yi evaluate.
Import Qaje QajZ QajY.
Theorem YdcI input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->let buf:=YE bs in Yd5 ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Yet ex bs tx target ->Yj mark=Yj ex ->Ya mark(strlit "addr")target ->evaluate(Yep 8 "addr",mark)=(None,after) ->Ygz after tx buf ->reached(Yh guestFn_ext_code_of)ex(Yoe(Yh guestFn_get_account_optional))after ->evaluate(Yoe(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->Yd5 result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf(Tables&C&Tx&Bx)Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High&Fit)|(A&B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(YdaL mark after bs pl rows n bo arr tx log builder msg fence first target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y6S ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Ydar mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Yov ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycu;[exact Hit|exact Ra]|exact(conj(Yj5 after result _ _ Hit Ca)(Yek after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdaL m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y6S after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y6R m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydar m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Yov after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YdcC input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycu;[exact Final|exact Rf]|exact(conj(Yj5 last result _ _ Final Cf)(Yek last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Ydb0 true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJS true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(Ydaw mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycu ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YDU ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydh mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YzX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycu;[exact Hit|exact Ra]|exact(conj(Yj5 after result _ _ Hit Ca)(Yek after result _ _ Hit(conj(Ydc5 false after tx target Aa)(Ydc6 after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycu after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydb0 false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJS false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y6R m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yj5 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydh m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydaw m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YDU after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydc7 input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycu;[exact Final|exact Rf]|exact(conj(Yj5 last result _ _ Final Cf)(Yek last result _ _ Final Ifin))].
}
Qed.
End Qajj.
Module QdU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcf Qa4 QbI QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QnO Qby QQ ProtectedGlobal.
Import Qam Qfh Qmy QaV Qnw QnV QZ Qaa Qhi QadS QuH Qes Qap Qa7 Qaj Qc9 Qbr QbD Qob Qbv.
Definition Yn8(i:N):=i=24 \/i=32 \/i=40.
Lemma YjP {F}(s t:state 64 F)ev:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") -> (forall i,Yn8 i ->Yl t ev i=Yl s ev i) ->Yad s ev ->Yad t ev.
Proof.
intros Key Cells(fp&Ptr&Low&Len&Fit);exists fp;unfold load_table;unfold Yl in Cells;rewrite Key,!Cells by(unfold Yn8;auto);exact(conj Ptr(conj Low(conj Len Fit))).
Qed.
Lemma Yem {F}(s t:state 64 F)ev:Yx t=Yx s ->Yad s ev ->Yad t ev.
Proof. intro E;apply YjP;[rewrite(f_equal snd E:globals t=globals s)|intros;unfold Yl;rewrite(f_equal fst E:memory t=memory s)];reflexivity. Qed.
Lemma YdcJ {F}(s t:state 64 F)f args p ls rt ev r:Ydz Yd3m f=true ->mapped s ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yad s ev ->Yad t ev.
Proof.
intros Name M Ev Enter Run P.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Yx9 _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[24;32;40] ->Yl t ev i=Yl s ev i).
{ intros i In;assert(Away:forall j,List.In j Yd3l ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply YdI in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YDT p en ev _ _ _(proj1 M)Ev(YA1 _ _ Globals) (Yx9 _ _ Calls)Check Away)as Safe.
exact(Yh0 p en _(proj1 M)Safe(p,en)(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(YbM k 5 f((proj1(forallb_forall _ _))Q f(Ync _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
apply(YjP s t ev);[apply Keys;cbn;auto|intros i I;apply Keep;destruct I as[->|[->| ->]];cbn;auto|exact P].
Qed.
Lemma YdcK {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev Run Flow P;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(Yl s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl s ev 16 sp Ev);[apply(Ycr s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(YGT s t ev sp rv Ev Read Run)as(Gl&_&Rest).
apply(YjP s t ev);[now rewrite Gl| |exact P].
intros i I;unfold Yl;apply Rest;intro Eq;apply YdI in Eq;unfold Yn8 in I;change(dimword 64)with 18446744073709551616 in*;intuition lia.
- exact(Yem s t ev(YR8 s t tag ex(proj1 M)Run)P).
Qed.
Lemma YdcL {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yhs s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev Stack Width Run Flow P.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,Yn8 i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold Yn8 in I;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,Yn8 i ->YdBw ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold Yn8 in I;apply YdI in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YjP s t ev);[| |exact P].
{ refine(YbU _ _(YbM _ 6) (Yh guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yl;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdC1 s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbVC s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QdU.
Module Qajk.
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
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qy0 Qac6 Qaz QD1 Qbh Qaj5 QgY Qaj9 QaJ.
Theorem YdcM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YE bs in let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a High.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXQ s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycu en entry);[reflexivity|exact Re]);pose proof(YdaF entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycu z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(YdaS u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write a High).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Import Qap.
End Qajk.
Module Qajl.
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
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap.
Local Opaque guestAst Yi evaluate.
Import Qap Qk0.
Example ext_keeps_frame_pointer:keeps_key Y1x Yb6g(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
End Qajl.
Module Qajm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qg2 Qa1 Qax QU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition normal_or_return(r:option(result 64)) :=match r with None|Some(panSem.Return _)=>True|_=>False end.
Import QaA.
Theorem YdcN {F}(s t:state 64 F)sp v:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->evaluate(Yh guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp).
Proof.
intros C Ptr E.
unfold Yh in E;cbn[guestFn_rlp_validate_items body]in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite C in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero&y& [= <-] &Body& ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set(start:=entry)in*;set(h:=handler)in*end.
assert(No:forall(a b:state 64 F)v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YaCp _ _ _ _ _ _ a b _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdO _ _ _ _ _ No Body)as(middle&Hand&Tail).
destruct(YaCp _ _ _ _ _ _ start middle _ Hand I)as(vs&body0&ls0&sh&result0&parsed&A&L0&Run&_& ->).
assert(Cp:code parsed=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
assert(NoR:forall(a b:state 64 F)v,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YbP _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdO _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbP _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya start(strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn[extra.OPT_MMAP eval set_locals locals]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_locals code]in Look;rewrite Cp in Look.
destruct(YaCq _ _ _ _ _ _ _ Look Ran)as[G Mem].
pose proof(Yqg _ _ _ Finish)as Final. subst y.
change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qajm.
Module QD5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbq QT Qag Qc6 Qajm QN.
Local Opaque evaluate Yi.
Definition scratch_key:=strlit "scratch_ptr".
Definition Ym8(sp:word 64)(g:fmap mlstring(panSem.v 64)):=FLOOKUP g scratch_key=Some(ValWord sp).
Lemma YXT sp g k v:YaD1 Global k=true ->Ym8 sp g ->Ym8 sp(g|+ (k,v)).
Proof. intros Ok V;apply bool_decide_spec in Ok;unfold Ym8,scratch_key in*;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||tauto. Qed.
Definition YdcO:=List.map strlit["acct_empty";"acct_new";"alloc";"get_code";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_fail";"rlp_item_header";"rlp_item_total_unchecked";"rlp_read_length";"scratch_mark";"sk_make";"trap_with";"trie_lookup";"trie_walk";"ws_account_leaf";"ws_get_code"].
Definition YdcP f:=existsb(fun g=>bool_decide(f=g))YdcO.
Example scratch_pure_closed:forallb(Qag.entry_ok scratch_key YdcP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdcQ f:=bool_decide(f=strlit "rlp_validate_items") ||YdcP f.
Lemma YdcR {F} sp:@YtF(Ym8 sp)F YdcQ.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold YdcQ in Q;apply orb_true_iff in Q as[V|Pure].
- apply bool_decide_spec in V;subst f.
assert(Fn:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdcN(set_locals ls s)t sp v(proj1 M)S E).
- destruct(FLOOKUP Yi f)as[[args[b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold Ym8 in*;rewrite(Yao _ _ scratch_pure_closed(_,set_locals ls s)(proj1 M)(YazV _ _ _ _ _ _ scratch_pure_closed Decl Pure)_ _ E);exact S.
Qed.
Definition YdcS:=List.map strlit["rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_list_to_slices"].
Definition YdcT:=Eval vm_compute in fold_left YrI YdcS YdcQ.
Lemma YdcU {F} sp:@YtF(Ym8 sp)F YdcT.
Proof. exact(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)YdcS YdcQ(YdcR sp)). Qed.
End QD5.
Module Qajn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QiB QT Qlc.
Open Scope N_scope.
Local Opaque evaluate.
Import QEr QAE Qa1 QaQ.
Import asm.
Import lemmas.
Import panLang.
Import QEr QC8 QaMv QtU QaMu Qbo QaQ.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Import QD5 QaMw Qc6 Qbq Qa1.
Lemma YdcV {F}(s t:state 64 F)sp r:mapped s ->Ym8 sp(globals s) ->evaluate(YcOy,s)=(r,t) ->YaX r ->r=None/\Ym8 sp(globals t).
Proof.
intros M Ptr E Flow;pose proof(proj1 M)as C.
unfold YcOy,YagK in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
split;[reflexivity|rewrite C in L;exact(YdcU sp(strlit "rlp_decode_fully")eq_refl vs b ls sh L(dec_clock s)z v M Ptr Body)].
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcP7;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcP4 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
Example decoder_tail_scratch_check:arena_check YdcT account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdcW {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(decoder_body,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Ptr E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&E1& ->).
destruct(returned_decl _ _ _ _ _ _ _ E1)as(y&z&_&E2& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(en:=st)in*end.
change(evaluate(Seq YcOy account_tail,en)=(Some(panSem.Return v),z))in E2.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite fix_clock_evaluate in E2.
destruct(evaluate(YcOy,en))as[[r|]mid]eqn:Call.
- injection E2 as -> <-;destruct(YdcV en mid sp _ M Ptr Call Logic.I)as[Bad _];discriminate Bad.
- destruct(YdcV en mid sp _ M Ptr Call Logic.I)as[_ V].
exact(Yqo _(YXT sp)_(YdcU sp)_ decoder_tail_scratch_check mid z _(YI _ _ _ _ Call M)V E2 Logic.I).
Qed.
End Qajn.
Module QLr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbq QT QC8 Qajn Qc6 QQ QD5 QN.
Local Opaque evaluate Yi.
Definition YdcX f:=bool_decide(f=strlit "decode_account_from_leaf") ||YdcP f.
Lemma YdcY {F} sp:@YtF(Ym8 sp)F YdcX.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold YdcX in Q;apply orb_true_iff in Q as[D|Pure].
- apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdcW(set_locals ls s)t sp v M S E).
- exact(YdcR sp f(proj2(orb_true_iff _ _)(or_intror Pure))vs pc ls sh L s t v M S E).
Qed.
Definition YdcZ:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account"].
Definition Ydca:=Eval vm_compute in fold_left YrI YdcZ YdcX.
Example ext_scratch_check:arena_check Ydca(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydcb {F}(s t:state 64 F)sp v:mapped s ->Ym8 sp(globals s) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->Ym8 sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yp4 YrI(@YtF(Ym8 sp)F) (@YE3(Ym8 sp)(YXT sp)F)YdcZ YdcX(YdcY sp))as Env.
exact(Yqo _(YXT sp)_ Env _ ext_scratch_check s t _ M Sp Run Logic.I).
Qed.
End QLr.
Module Qajo.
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
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap.
Local Opaque guestAst Yi evaluate.
Import Qap QLr QD5 Qct QaG QmC.
Definition Ydcc f:=YdcP f||existsb(fun g=>bool_decide(f=g))(List.map strlit["_rlp_validate_items_body";"decode_account_from_leaf";"ext_code_of";"get_account";"get_account_optional";"get_pre_state_account_optional";"rlp_decode_fully";"rlp_item";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"rlp_validate_items";"scratch_alloc";"scratch_release";"ws_get_account_optional"]).
Definition live_keys:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Example ext_live_keys:forallb(fun k=>forallb(Qag.entry_ok k Ydcc)(functions guestAst) &&keeps_key k Ydcc(Yh guestFn_ext_code_of))live_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydcd {F}(s t:state 64 F)ev rec v:mapped s ->Ya9 s ev rec ->child_arena s rec -> (forall i,i<280 ->Yl t ev i=Yl s ev i) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->Ya9 t ev rec/\child_arena t rec.
Proof.
intros M(Active&Cont& (w&Empty) &base&height&cap&fp&top&B&H&C&Hc&Cf&Bl&Br&Top&Fp&Low&Ord&Bound) (fp' &sp' &Fp' &Sp' &Fit)Fields Run.
assert(G:forall k,List.In k live_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))ext_live_keys k In)as Checks;apply andb_true_iff in Checks as[Closed Check];exact(Yao _ _ Closed(_,s)(proj1 M)Check _ _ Run). }
assert(Pt:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top))by(exact(Ydcb s t top v M Top Run)).
rewrite Top in Sp';injection Sp' as<-.
assert(Ft:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite G;[exact Fp|unfold live_keys;cbn[List.In List.map];tauto]).
rewrite Fp in Fp';injection Fp' as<-.
split;[|exists fp,top;auto].
unfold Ya9,YF;split;[rewrite G;[exact Active|left;reflexivity]|split;[rewrite G;[exact Cont|right;left;reflexivity]|split]].
- exists w;rewrite G;[exact Empty|right;right;left;reflexivity].
- exists base,height,cap,fp,top;rewrite !Fields by lia;repeat split;tauto.
Qed.
End Qajo.
Module Qajp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU.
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
Import QfM Qbg Qak Q7M QP8 Qbf Qaj Qac Qeu QcZ QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qac6 Qaz QjU Qx5 QgY QBp QJy Qb2 Qap QaJ Qaj5 Q4V.
Theorem Ydce {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret floor child account storage:let buf:=YE bs in mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YH child ->YfF s floor child account storage ->Ybi s child msg ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,YfF t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YTt s en bs pl rows n bo arr tx log builder msg fence first G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(YoC s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);destruct(YdBt entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycu en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)(Yi5 en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz&Lz);pose proof(YdaF entry z bs pl rows n bo arr tx log builder msg fence first(Ycu en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(Ycu z u bs pl rows n bo arr tx log builder msg fence first eq_refl Gz0)as Runtime.
pose proof(Yi5 z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YGI u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h&H&Al&Lim&R).
pose proof(YdBk u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qajp.
Module Qajq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qae Qab QU Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qc7 Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat QbE Qbh Qs2 QaD.
Theorem Ydcf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Ymj s t _ name tx(Yo item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybl en hp item).
{ pose proof(YlZ s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Ylk en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YfV _ _)Apart b len Own)Cell).
Qed.
End Qajq.
Module Qajr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeO QaT Qab QU Qau Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qau QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 Qau QjU Qb2 Qap Qbv QaJ Q4V Qat Qpl QcU Qa9 QgR Qaj9 Qajq.
Lemma Y0U {F}(s:state 64 F)hp next r:YaT s hp r ->w2n hp<=w2n next ->YaT s next r.
Proof.
intros((Base&Wi&Str&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(Ymt s s hp next _ _ _(table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma Ydcg {F}(s:state 64 F)hp next child a b:YfF s hp child a b ->w2n hp<=w2n next ->YfF s next child a b.
Proof.
intros(A&B&Wa&Wb&Ra&Rb&Sep)Le.
exact(conj A(conj B(conj Wa(conj Wb(conj(Y0U s hp next a Ra Le)(conj(Y0U s hp next b Rb Le)Sep)))))).
Qed.
Lemma Ydch {F}(s t:state 64 F)child msg(fence first:word 64):YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) -> (forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->Ybi s child msg ->Ybi t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i Small;unfold load_table;f_equal;apply Above;rewrite Yq by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;apply Below;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Ybi in*;rewrite !C,!B by lia;exact Links.
Qed.
Theorem Ydci {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key child:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->YH child ->Ybi s child msg ->Ybi t child msg.
Proof.
intros R Member M Key Run Fr Links;pose proof R as(h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_).
apply(Ydch s t child msg fence first Fr Fence Msg);[| |exact Links].
- exact(YdaS s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run).
- intros a Lo End;exact(Ydcf s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))ltac:(unfold YD;lia)).
Qed.
End Qajr.
Module Qajs.
Import Qaa.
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
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap Qb2.
Local Opaque guestAst Yi evaluate.
Import Qb2 Qbv Qap.
Lemma ordered_region_links {F}(s t:state 64 F)child msg(fence first:word 64):YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first -> (forall a,w2n child<=w2n a ->memory t a=memory s a) -> (forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->Ybi s child msg ->Ybi t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->load_table(memory t)child i=load_table(memory s)child i).
{ intros i Small;unfold load_table;f_equal;apply Above;rewrite Yq by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->load_table(memory t)msg i=load_table(memory s)msg i).
{ intros i Small;unfold load_table;f_equal;apply Below;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Ybi in*;rewrite !C,!B by lia;exact Links.
Qed.
End Qajs.
Module Qajt.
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
Import QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap.
Local Opaque guestAst Yi evaluate.
Import Qbv Qap.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=w2n bs<=w2n(load_table(memory s)msg 152) /\w2n bs<=w2n(load_table(memory s)msg 160).
End Qajt.
Module Qaju.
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
Import QT QN QU QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qbv Qco QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QBp ProtectedGlobal.
Import Qab QMs QaM QKr Qqq Q1Q Qhl QaT Qdr Qat Qau Qae0 QadL Qhg Q6C Qad Qbh Qa9 Qy6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae9 QaeA.
Theorem Ydcj {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:YH ev ->YH root ->mapped s ->let tab:=load_table(memory s)ev 168 in Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YeB s tab ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top&Ptr&Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Zero Tab Val Run.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yo a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply Ybx).
pose proof(YdEZ s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)tab value ret Tables(or_introl eq_refl)Field M Tab Zero Val Run)as(New&Regions&High).
exact High.
Qed.
Theorem Ydck {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=load_table(memory s)ev 168 in Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YdEb s tab ->YdF6 s tab key ->w2n key+20<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Space HighKey Fit Tab K V Run.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yo a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word(Yo a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybx).
rewrite<-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
assert(Sep:YBZ(Yo a)(array_order(table_arrays_at a))(Yde(table_arrays_at a))key(Yaw a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite<-Addr in Rel. destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold load_table in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold YbZq;change(w2n(array_order(table_arrays_at a))+(Yde(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite<-Wa in Fit;pose proof(YdBf s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YD;lia].
apply(proj1(YfV(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcE s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
exact High.
Qed.
Theorem Ydcl {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=load_table(memory s)ev 168 in Ygs s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YyJ s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YGI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yo a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word(Yo a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybx).
rewrite<-Addr in Tab,Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold load_table in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdF0 s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdBf s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YD;lia].
apply(proj1(YfV(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcE s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
exact High.
Qed.
End Qaju.
Module Qajv.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qjf Qc9 Qap Qa2 Qpy Qa7 QJ QaM Qbr.
Import alignment.
Import Qbv Qco QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa9.
Import Qab QMs QaM QKr Qqq Qhl QaT Qat Qbj QaB QCk QaeB Qaju Qad.
Theorem Ydcm {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:YH child ->YH root ->mapped s ->Ygs s child rec root bs pl rows n bo arr tx log builder msg fence first ->YdF8 s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=load_table(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycr s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybx s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygs en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Ype s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:forall addr,w2n Yy<=w2n addr ->memory fin addr=memory en addr).
{ destruct Empty as[Z|[(Space&addr&Addr&High&Fit)|(addr&Addr&Relative)]].
- exact(Ydcj en fin child rec root bs pl rows n bo arr tx log builder msg fence first(Word(n2w 1))rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(Ydck en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(Ydcl en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
intros addr High;rewrite(f_equal(@memory _ _)FrT:memory t=memory fin);exact(Post addr High).
Qed.
End Qajv.
Module Qajw.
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
Import QT.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa9.
Import Qab QMs QaM QKr Qqq Qhl QaT Qat QaeB QbD QdU Qajv Qk0.
Theorem Ydcn {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:YH child ->YH root ->mapped s ->Ygs s child rec root bs pl rows n bo arr tx log builder msg fence first ->YdF8 s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yad s child ->Yad t child.
Proof.
intros Fr Root M Live Key Run;apply(YjP s t child).
- exact(Yb6h(Yh guestFn_warm_address)s t _(proj1 M)ltac:(vm_compute;reflexivity)Run).
- intros j I;unfold Yl;apply(Ydcm s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Key Run).
destruct Fr as(Low&Roof&_);change(scratchStart<=w2n(child+n2w j)%w);change(w2n child+280<=2965299200)in Roof;unfold Yn8 in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qajw.
Module Qajx.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qak.
Import alignment.
Import Qbv QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qat Qa9.
Import Qab Qaj QMs QaM Qqq QKr QCO Q1c QGG Qbj Q34 Qae9 Qa7 Q6n Q0X Qajw QdU QbD.
Lemma Ydco {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s(strlit "code_address")key ->YyJ s(load_table(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root P Live Word Key E Buf;destruct(Ydh s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(YdFF s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(Yem z t ev(f_equal(@Yx _)Frame)).
apply(Ydcn en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(Ype s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run|exact Buf].
Qed.
Theorem Ydcp {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygs u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->YdFX s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YW0,s)=(None,t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E Buf.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Buf.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFZ s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
assert(Bm:Yad mid ev).
{ destruct(Ydh s mid None _ _ C)as(p&ls&rt&rv&z&Enter&Call&Frame&_).
apply(Yem z mid ev(f_equal(@Yx _)Frame)).
exact(YdcJ s z(strlit "charge_gas")_ p ls rt ev _ eq_refl M(proj1(proj1(proj2(proj2 Live))))Enter Call Buf). }
refine(Ydco mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm _ At E Bm).
unfold Ya;now rewrite L.
Qed.
End Qajx.
Module Qs6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu Qak Qac Qfa Qnh QbQ Qbo Qaj Qm7 Qob Qes QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdU QbD Qct.
Definition YjK {F}(s:state 64 F)ev rec:=Ya9 s ev rec/\Yad s ev.
Lemma Yt5 {F}(s t:state 64 F)ev rec:Yx t=Yx s ->YjK s ev rec ->YjK t ev rec.
Proof. intros E(S&B);split;[exact(YiU s t ev rec E S)|exact(Yem s t ev E B)]. Qed.
Theorem Ytd {F}p(s t:state 64 F)ev rec fuel r:Yeo(effect_function YcN fuel)p=true ->mapped s ->YH ev ->YjK s ev rec ->evaluate(p,s)=(r,t) ->YaX r ->YjK t ev rec.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>YjK x ev rec).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Yt5 x y ev rec E)).
refine(YvW p s P Transport _(Yqm p s P Transport YcN _ M fuel)M p Static s r t(reached_root _ _)Live Run Flow).
- intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key Yd96 ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YCc f Check))as K.
exact(YbM key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yhs z ev ->Yad z ev ->P z)by(intros St Buf;split;[unfold Ya9;tauto|exact Buf]).
unfold YcN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(Yd9Q x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(YdcJ x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(Yd9P(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(YdcK(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yem x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YFr x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(Yd9O(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(YdcL(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yem x _ ev eq_refl Gx)).
Qed.
End Qs6.
Module QnQ.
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
Import Qa4 ProtectedGlobal.
Import Qh6 QQ QbQ Qaa QC2 QA9 QgH Qaj Qab Qap.
Local Opaque guestAst Yi evaluate.
Import Qd8 ProtectedGlobal QQ.
Import Parameters.
Import QfP QbD Qbv Qa5A Qd8.
Lemma Ydcq {F}(s t:state 64 F)child rec ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr").
Proof.
intros M Ev Cur Quiet Run.
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals before)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8x s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same;injection Same as Mt Gt;rewrite Gt;split;[exact Cur|reflexivity].
- pose proof(Yd8x s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as G.
assert(Cs:code st=Yi)by exact Hcode.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite G.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite G.
destruct(YNU st u child rec rv Cs V R Hand)as(_&Cu&_).
assert(Key:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr")).
{ refine(YbU _ _(YbM _ 5)YnY _ st u _ Cs Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yx F)Res)as Fin;change(Yx before=Yx u)in Fin;injection Fin as Bm Bg;rewrite Bg;split;[exact Cu|rewrite Key,G;reflexivity]. }
destruct Pre as[R P];destruct(YLE _ _ _ _ R Tail)as(Gl&_);injection End as _ G;now rewrite G,Gl.
Qed.
Lemma Ydcr {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YkC s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yad s child ->Yad t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(Yd8z s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold Yad,load_table in*;rewrite !Fields by auto.
rewrite(Ydcq s t child rec ret M Ev Cur Quiet Run);exact P.
Qed.
End QnQ.
Module QIo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 Qbc QaQ Qap Qaa QZ QaG QeG QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qh6 QZ Qaa Qfx QaV Qfa QgH QbQ QaF Qpu Qay Qao Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QFX.
Import lemmas.
Import Qs6 QdU QfP QbD.
Lemma Ydcs {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(YnY,s)=(Some(panSem.Return rv),t) ->Yad s ev ->Yad t ev.
Proof.
intros M Empty Ev Cur Fr Gap Arg Run Buf.
destruct(exception_table_frame s t ev rec err rv M Empty Ev Cur Fr Gap Arg Run)as(_&Keep).
apply(YjP s t ev);[| |exact Buf].
- refine(YbU _ _(YbM _ 5)YnY _ s t _(proj1 M)Run);vm_compute;reflexivity.
- intros i I;unfold Yl;apply Keep;unfold Yn8 in I;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros j J E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Lemma YQq {F}(s t:state 64 F)ev rec:Yj t=Yj s ->YjK s ev rec ->YjK t ev rec.
Proof. intro E;apply Yt5;exact(f_equal(@Yx F)E). Qed.
Theorem Ydct {F}(s t:state 64 F)ev rec op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjK s ev rec -> (forall z r,evaluate(dispatcher,Ya2 s op)=(r,z) ->Yah r ->YjK z ev rec) ->evaluate(Yz,s)=(None,t) ->YjK t ev rec.
Proof.
intros Fetch M Fr Gap G Transfer Call;set(en:=Ya2 s op)in*.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(YQq z(set_locals(locals s)z)ev rec eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YQq z entry ev rec eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YYP entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(YQq u t ev rec End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(Ydcs entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz).
Qed.
Theorem Ydcu {F}(s t:state 64 F)ev rec op fuel:Yyl YcN fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YjK s ev rec ->evaluate(Yz,s)=(None,t) ->YjK t ev rec.
Proof.
intros Check Fetch M Fr Gap L Call;apply(Ydct s t ev rec op Fetch M Fr Gap L);[|exact Call].
intros z r Run Flow;unfold Yyl in Check;destruct(Ygr op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(Yl2 _ _ _ Path(Ya2 s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(Ytd leaf(Ya2 s op)z ev rec fuel r Check M Fr(YQq s(Ya2 s op)ev rec eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QIo.
Module QJA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qfx Qap FrameIterationWork Qfa.
Import Parameters.
Import Qbp QIo Qs6 QVB Qam.
Definition YIh {F}(s:state 64 F):=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\YjK s ev rec.
Definition Ydcv {F}(s:state 64 F)(op:word 8):=Yyl YcN 3(w2w op)=true \/(Yd9M(w2w op)=true/\eval s(Ybc(strlit "ev")16)=Some(ValWord(n2w 0))).
Lemma Ydcw {F}(s t:state 64 F):Yj t=Yj s ->YIh s ->YIh t.
Proof. intros Eq(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|exact(YQq s t ev rec Eq Stack)]]. Qed.
Lemma Ydcx {F}(s t:state 64 F)(op:word 8):Ydcv s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YIh s ->evaluate(Yz,s)=(None,t) ->YIh t.
Proof.
intros Check Fetch M(ev&rec&Fr&Gap&Stack)Run;exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Check as[Static|(Pop&Empty)].
- exact(Ydcu s t ev rec(w2w op)3 Static Fetch M Fr Gap Stack Run).
- apply(Ydct s t ev rec(w2w op)Fetch M Fr Gap Stack);[|exact Run].
intros z r Body Flow;pose proof(proj2(Yd9N(Ya2 s(w2w op))z _ r Pop eq_refl(proj1 M)Empty Body))as Eq.
exact(YQq s z ev rec Eq Stack).
Qed.
End QJA.
Module Qajy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QdT QZ Qaa QbQ.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QdT QmZ QkO QaO Qbe.
Import asm.
Import lemmas.
Import QadD Q95 Qa1 Qbg Qc9 Qbr QIo Qs6 QdU.
Lemma Ydcy {F}(s t:state 64 F)ev rec a e dst r:YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) -> (forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->YjK s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->YjK t ev rec.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YMV a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yl in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YjP s t ev);[now rewrite Gl| |exact G].
intros off I;unfold Yl;apply Keep;right;unfold Yn8 in I;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ydcz {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YjK s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YjK t ev rec.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yl s ev k=panSem.Word v ->eval s(Ybc(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(Yfl s ev k v Ev);[apply(Ycr s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ybc(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ybc(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ybc(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdBH(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdBJ s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdBI base sp i);set(pb:=YdBI base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdBH(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdBJ s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcSb _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcSb _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(Yc4 _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(Yc4 _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdBK base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdBK base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(Ydcy s6 u ev rec _ _ pa None Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (YQq s s6 ev rec eq_refl Live)WriteA)as Lu.
destruct(Ybr _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Ydcy u z ev rec _ _ pb None Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(YQq z);[reflexivity|exact Lz]|discriminate End].
Qed.
End Qajy.
Module Q3B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap QZ QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qam QZ QaV Qbo Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa7 QmZ QkO Qbe.
Import asm.
Import lemmas.
Import Qmx QL0 QaY Qc9 Qbr.
Import asm.
Import lemmas.
Import QadX QIo Qs6 Qajy QUv.
Lemma Ydd0 {F}(s t:state 64 F)ev rec item sp r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yl s ev 16=panSem.Word sp ->w2n item<w2n sp ->YjK s ev rec ->evaluate(swap_call,s)=(r,t) ->YaX r ->YjK t ev rec.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YQq u(set_locals(locals s)u)ev rec eq_refl);exact(Ydcz en u ev rec(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(YQq s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBJ(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Ydd1 {F}(s t:state 64 F)ev rec item r:mapped s ->YH ev ->Ya s(strlit "item")item ->YjK s ev rec ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->YjK t ev rec.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ytd _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Ytd _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yil _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybc(strlit "ev")16)=Some(ValWord sp))by(apply(Yfl x ev _ _ V);[apply(Ycr x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybc(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YQq x(empty_locals x)ev rec eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ydd0 x u ev rec item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(Ydd0 x u ev rec item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Ytd swap_end u t ev rec 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Ydd2 {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YjK s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YjK t ev rec.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdBO b Range)as L.
unfold QUv.routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdBQ(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdBQ;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdBS b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdBT b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Ydd1 en u ev rec _ result M Fr A Live Body G)as Lu.
exact(Yt5 u t ev rec End Lu).
Qed.
End Q3B.
Module Qajz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbc QaQ Qap Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qad.
Import QZ Qaa QaV QbQ Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNU QNX QNm Qbe QPk Qa7 QpL.
Import QdU Qs6.
Theorem Ydd3 {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YjK s ev rec ->evaluate(YSY,s)=(r,t) ->Yah r ->YjK t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;pose proof Live as((V&C&B&Stack) &G).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBD s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBF s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\Yeh x u(w2n hp)(w2n nbytes) /\evaluate(YUk,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdBE x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdBG x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yl u ev i=Yl s ev i).
{ intros i I;unfold Yl;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:YjK u ev rec).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(YjP s u ev);[now rewrite Gl|intros i I;apply Upper;unfold Yn8 in I;intuition lia|exact G]. }
pose proof(Ytd YUk u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
exact(Yt5 z t ev rec(eq_trans End Last)Lz).
Qed.
End Qajz.
Module Q3I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa4 Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal Qad.
Import QaV Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QNm Qbe Qa7 QaY Q1t Q20 Q28 QL0 Qajz QIo Qs6.
Lemma Ydd4 {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YjK s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->YjK t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;rewrite(YbVo s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YSY,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ytd(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Ytd(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yil s u _ _ E);exact Arg).
assert(Hu:FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite(YbU(strlit "heap_ptr")_(YbM _ 4) (push_charge nbytes)eq_refl s u None(proj1 M)E);exact Hp. }
exact(Ydd3 u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr A Size Hu Hi Lu Run Good).
Qed.
Theorem Ydd5 {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YjK s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YjK t ev rec.
Proof.
intros Range O M Fr Hp Hi Live Run Good;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbuI b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybub b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Ydd4 en u ev rec hp _ result M Fr A Size Hp Hi(YQq s en ev rec eq_refl Live)Body G)as Lu.
exact(Yt5 u t ev rec End Lu).
Qed.
End Q3I.
Module QZe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp Qad.
Definition Ydd6 {F}(s:state 64 F):=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy.
End QZe.
Module Qak0.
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
Import QT.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qax Qer.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qhl QaT Qat Qad Qa9 Qby Qbg QaB Qr7 Qbe Qap QaeF QZe.
Lemma Ydd7 {F}(s t:state 64 F)name src rest ret:mapped s ->Ydd6 s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists u last,mapped u/\(forall addr,w2n Yy<=w2n addr ->memory u addr=memory s addr) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M(hp&Ptr&Ceiling)Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaG(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(YI _ _ _ _ Copy Mb)|split;[|split;[exact Keys|split;[exact Tail|now rewrite Exit]]]].
intros addr Above;rewrite(Kept addr);[exact(f_equal(fun m=>m addr)Mem)|right].
change(w2n stop<=scratchStart)in Limit;change(scratchStart<=w2n addr)in Above;lia.
Qed.
End Qak0.
Module Qak1.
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
Import QT.
Open Scope N_scope.
Import QQ Qap Qa2 Qpy Qa7 QJ QaM Qaj Qax Qer.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QMs QaM Qhl QaT Qat Qad Qa9 Qby Qr7 Qbe Qap Qbf QKr QDc QZe Qak0.
Theorem Ydd8 {F}(s t:state 64 F)(P:state 64 F->Prop)ret: (forall x y, (forall a,w2n Yy<=w2n a ->memory y a=memory x a) -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y) ->mapped s ->evaluate(YjG,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\Ydd6 z) ->P t.
Proof.
intros Frame M Run Code.
assert(Same:forall x y:state 64 F,Yx y=Yx x ->P x ->P y)by(intros x y Eq;apply Frame;[intros;now rewrite(f_equal fst Eq:memory y=memory x)|intros;now rewrite(f_equal snd Eq:globals y=globals x)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdFM,s)=(Some(panSem.Return ret),t))in Run.
pose proof(YaoZ _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz&Hz).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdFN,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Bg:P gate)by exact(Same z gate Ec Bz).
assert(Hg:Ydd6 gate)by(destruct Hz as(h&Hp&Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YQv YdFO,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YQv,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Same gate after(YdJ _(Yb3 12)YQv(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(YdJ _(Yb3 12)YQv(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:Ydd6 after)by(destruct Hg as(h&Hp&Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(Ydd7 after fin(strlit "da")YdFQ YdFP ret(YI _ _ _ _ Guard Mg)Ha Decision)as(u&out&Mu&High&Keys&Q&Eq).
assert(Bu:P u)by(exact(Frame after u High Keys(Same gate after Data Bg))).
apply(Same out fin(f_equal(@Yx _)Eq)).
exact(Same u out(YdJ _(Yb3 12)YdFP(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End Qak1.
Module Qak2.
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
Import QT.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QJ QaM.
Import alignment.
Import Qaa QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab QMs QaM Qhl QaT Qat Qa9 Qby Qr7 Qbe Qap QKr QDc QZe QbD QdU Qak1.
Theorem Ydd9 {F}(s t:state 64 F)ev ret:mapped s ->YH ev ->evaluate(YjG,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Yad z ev/\Ydd6 z) ->Yad t ev.
Proof.
intros M Fr Run Code;apply(Ydd8 s t(fun u=>Yad u ev)ret);[|exact M|exact Run|exact Code].
intros x y High Keys;apply(YjP x y ev).
- apply Keys;discriminate.
- intros i I;unfold Yl;apply High;destruct Fr as(Low&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold Yn8 in I;change(scratchStart<=w2n(ev+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qak2.
Module QDV.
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
Import Qaj QaX Qae.
Import SourceSemantics.
Import QaT QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaj QhI QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qap Qf8 QajJ QcU.
Lemma YC6 {F}(s t:state 64 F)bs tx addr:Yet s bs tx addr ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yet t bs tx addr.
Proof.
intros[High|(A&B)]Eq Dom Byte;[now left|right].
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as G.
assert(Carry:forall base off,(exists hp item,Yn s hp/\Yan s base off(Yo item) /\YaT s hp item/\Yaw item=20/\Ydal hp item addr) ->exists hp item,Yn t hp/\Yan t base off(Yo item) /\YaT t hp item/\Yaw item=20/\Ydal hp item addr).
{ intros base off(h&item&P& (D&Cell) &R&Sz&Pos);exists h,item;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yl in*;now rewrite Mem]|exact(conj(Yh6 s t _ _ Mem Dom Byte R)(conj Sz Pos))]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Definition YddA {F}(s:state 64 F)bs tx ret:=exists flag addr fee,ret=panSem.RStruct[ValWord(n2w flag);ValWord addr;ValWord(n2w fee)] /\Yet s bs tx addr.
Lemma YddB {F}(s t:state 64 F)bs tx ret:YddA s bs tx ret ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YddA t bs tx ret.
Proof. intros(flag&addr&fee&Val&Key)E D B;exists flag,addr,fee;exact(conj Val(YC6 s t _ _ _ Key E D B)). Qed.
End QDV.
Module Qak3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM QP8 QbX.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQJ Qnb Qbe QaYg QT0 QD1 QaJ Qhl Qat Qbh Qa9 QcU Qaj4 Qul Qx1 QUw QajL QajJ QRI QRs Qgo QlN Qfu.
Lemma YddC {F}(s t:state 64 F)base off hp stop: (exists h item,Yn s h/\Yan s base off(Yo item) /\YaT s h item/\Yaw item=20) ->Yn s hp ->Yn t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->w2n base+off+8<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->exists item,Yan t base off(Yo item) /\YaT t stop item/\Yaw item=20/\Ydal stop item hp.
Proof.
intros(h&item&H& (D&Cell) &R&Width)Ptr Next Al End Room Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof R as((Base&W&Str&Rep) &_);pose proof Rep as(_&_&_&_&Roof&_).
exists item;split;[split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|].
split;[apply(YrR t hp stop item ltac:(lia));apply(Yfc s t _ _ R Dom Byte)|].
- intros b len a Seg[L E];destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&Cap);apply Keep;lia.
- split;[exact Width|right;split;[exact Roof|split;[exact Al|now rewrite Width]]].
Qed.
Lemma YddD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Y3C s tx ->YcB s bs ->Yn s hp ->Yn t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydaz true t tx hp/\Y1z t bs hp.
Proof.
intros(h&old&fresh&warm&H&A&Lim&BsLo&TxLo&Fence&Msg&Hi&_)Acc Block Ptr Next Al End Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YddC s t tx 8 hp stop Acc Ptr Next Al End ltac:(lia)Dom Byte Keep)as(i&S&R&W&P).
destruct(YddC s t bs 72 hp stop Block Ptr Next Al End ltac:(lia)Dom Byte Keep)as(j&Sj&Rj&Wj&Pj).
split;[exists stop,i;auto 8|exists stop,j;auto 8].
Qed.
End Qak3.
Module Qak4.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qap Qa2 Qpy Qa7 QJ QaM Qax Qer.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QMs QaM QKr Qhl QaT Qat QaJ Qad Qbh Qa9 Qby Qbg QaB Qr7 Qbe Qeu Qbj Qap.
Definition copy_twenty name(src:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:mapped s ->Ya s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->locals t=locals s/\globals t=globals s/\Yeh s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Ydh s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YYC en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YOW en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yj t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(Yj t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import QaeF Qak3 Qf8 Qaz Q8X QajY Qbh.
Theorem YddE {F}(s t:state 64 F)name src rest bs pl rows n bo arr tx log builder msg fence first ret:Yd5 s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp u last,Yn s hp/\Ya u name hp/\Yd5 u bs pl rows n bo arr tx log builder msg fence first/\Yet u bs tx hp/\ reached(alloc_copy_twenty name src rest)s rest u/\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros(Tables&Cache&Acc&Block)M Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Ceiling&BsFit&TxFit&Fence&Msg&First&Rest).
unfold Yn in Ptr.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaG(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
destruct(YddD s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Acc Block Ptr S Al ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)ltac:(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)))as(Au&Bu).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a)by(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)).
assert(Ru:Yak u bs pl rows n bo arr tx log builder msg fence first).
{ apply(YXQ s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr S);[apply aligned_align| | | |exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[lia|exact Limit].
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity. }
pose proof(YdaN s u hp stop tx(YE bs)Cache Ptr S ltac:(lia)ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)Old)as Cu.
exists hp,u,last;split;[exact Ptr|split;[unfold Ya;rewrite Names;exact K|split;[exact(conj Ru(conj Cu(conj(Ydc5 true u tx hp Au)(Ydc6 u bs hp Bu))))|split;[right;exact(conj Au Bu)|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]].
Qed.
End Qak4.
